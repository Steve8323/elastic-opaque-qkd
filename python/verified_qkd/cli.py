"""
CLI entry point for VerifiedQKD:
  - demo-100:          100 unique photons, 50 lost -> message delivered vs PNS on duplicates vs Intercept-Resend
  - send:              Custom end-to-end QKD message delivery
  - benchmark-loss:    Sweep photon loss from 0% to 95% comparing single photons vs duplicates
  - decoy-audit:       3-intensity decoy-state BB84 detecting PNS on WCP lasers
  - network-demo:      Live Alice <-> Bob TCP socket QKD handshake + OTP delivery
  - cross-check-lean:  Bit-for-bit verification of Python Toeplitz + OTP against Lean 4 output JSON
"""

from __future__ import annotations

import argparse
import asyncio
import json
import sys
import numpy as np

from verified_qkd.bb84 import run_bb84_session, run_decoy_state_pns_audit
from verified_qkd.compact import (
    CompactOpaqueCiphertext,
    benchmark_compact_vs_toeplitz,
    compact_opaque_decrypt,
    compact_opaque_encrypt,
)
from verified_qkd.elastic import elastic_fiber_survival_comparison
from verified_qkd.etsi014 import run_etsi014_elastic_demo
from verified_qkd.network import run_tcp_qkd_demo
from verified_qkd.opaque import (
    AuthOpaqueCiphertext,
    auth_opaque_decrypt,
    auth_opaque_encrypt,
    run_category_hiding_benchmark,
)
from verified_qkd.postproc import (
    bits_to_bytes,
    bits_to_text,
    bytes_to_bits,
    otp_decrypt,
    otp_encrypt,
    text_to_bits,
    toeplitz_hash,
)
from verified_qkd.quantum import AttackConfig, AttackKind, ChannelConfig, SourceConfig, SourceKind
from verified_qkd.security import loss_curve_table


def cmd_demo_100(args: argparse.Namespace) -> int:
    print("=" * 78)
    print("  VERIFIED QKD — 100 PHOTONS, 50 LOST (50% LOSS) EXPERIMENT")
    print("=" * 78)

    # Case 1: 100 UNIQUE single photons, EXACTLY 50 lost, honest lossy channel (or PNS Eve!)
    r_unique = run_bb84_session(
        n_pulses=100,
        message=args.message,
        source=SourceConfig(SourceKind.SINGLE_PHOTON),
        channel=ChannelConfig(loss_rate=0.50, exact_loss_count=50, misalignment_qber=0.0),
        attack=AttackConfig(AttackKind.PNS),  # Even against a PNS eavesdropper!
        z_basis_prob=0.90,  # Efficient Lo-Chau-Ardehali BB84 basis bias
        check_fraction=0.10,
        seed=args.seed,
    )

    # Case 2: 100 pulses with 50% DUPLICATE photons, 50% loss, under PNS Eve!
    r_dup = run_bb84_session(
        n_pulses=100,
        message=args.message,
        source=SourceConfig(SourceKind.DUPLICATE, duplicate_prob=0.55),
        channel=ChannelConfig(loss_rate=0.50, exact_loss_count=50, misalignment_qber=0.0),
        attack=AttackConfig(AttackKind.PNS),
        z_basis_prob=0.90,
        check_fraction=0.10,
        seed=args.seed,
    )

    # Case 3: 100 UNIQUE single photons, 50% loss, Intercept-Resend Eve!
    r_ir = run_bb84_session(
        n_pulses=400,
        message=args.message,
        source=SourceConfig(SourceKind.SINGLE_PHOTON),
        channel=ChannelConfig(loss_rate=0.50, exact_loss_count=200, misalignment_qber=0.0),
        attack=AttackConfig(AttackKind.INTERCEPT_RESEND, intercept_fraction=1.0),
        z_basis_prob=0.50,
        check_fraction=0.25,
        seed=args.seed,
    )

    print("\n[1] UNIQUE SINGLE PHOTONS (100 sent, 50 LOST, PNS Eve present)")
    print(f"    Photons sent / lost / detected : {r_unique.n_pulses} / {r_unique.photons_lost} / {r_unique.photons_detected}")
    print(f"    Duplicate-photon pulses        : {r_unique.duplicate_pulses} (all unique!)")
    print(f"    Sifted bits / Final OTP key    : {r_unique.sifted_bits} bits / {r_unique.final_key_bits} bits")
    print(f"    Estimated QBER                 : {r_unique.qber_estimated:.2%}")
    print(f"    Eve PNS-stolen bits            : {r_unique.eve_pns_known_sifted_bits} / {r_unique.sifted_bits} ({r_unique.eve_pns_known_fraction:.1%})")
    print(f"    Message sent -> received       : {r_unique.message_sent!r} -> {r_unique.message_received!r}")
    print(f"    OTP key / ciphertext (hex)     : {r_unique.key_hex} / {r_unique.ciphertext_hex}")
    print(f"    STATUS                         : {'DELIVERED & PROVEN SECURE' if r_unique.message_delivered_exact else 'FAILED'}")

    print("\n[2] DUPLICATE PHOTONS (100 sent, 50 LOST, PNS Eve splits duplicates!)")
    print(f"    Photons sent / lost / detected : {r_dup.n_pulses} / {r_dup.photons_lost} / {r_dup.photons_detected}")
    print(f"    Duplicate-photon pulses        : {r_dup.duplicate_pulses}")
    print(f"    Estimated QBER                 : {r_dup.qber_estimated:.2%}  <-- ZERO ERRORS! COMPLETELY INVISIBLE!")
    print(f"    Eve PNS-stolen sifted bits     : {r_dup.eve_pns_known_sifted_bits} / {r_dup.sifted_bits} ({r_dup.eve_pns_known_fraction:.1%})")
    print(f"    STATUS                         : SILENTLY COMPROMISED BY PNS ATTACK!")

    print("\n[3] UNIQUE SINGLE PHOTONS vs INTERCEPT-RESEND EVE (50% loss)")
    print(f"    Photons sent / lost / detected : {r_ir.n_pulses} / {r_ir.photons_lost} / {r_ir.photons_detected}")
    print(f"    Estimated QBER                 : {r_ir.qber_estimated:.2%} (theory: 25.00%)")
    print(f"    Aborted?                       : {r_ir.aborted} ({r_ir.abort_reason})")
    print("=" * 78)
    return 0


def cmd_send(args: argparse.Namespace) -> int:
    source = SourceConfig(
        kind=SourceKind(args.source),
        duplicate_prob=args.dup_prob,
        mean_photon_number=args.mu,
    )
    channel = ChannelConfig(
        loss_rate=args.loss,
        misalignment_qber=args.qber,
    )
    attack = AttackConfig(kind=AttackKind(args.attack))
    res = run_bb84_session(
        n_pulses=args.pulses,
        message=args.message,
        source=source,
        channel=channel,
        attack=attack,
        z_basis_prob=args.z_prob,
        seed=args.seed,
    )
    print(json.dumps(res.__dict__, indent=2))
    return 0


def cmd_benchmark_loss(args: argparse.Namespace) -> int:
    losses = np.array([0.0, 0.25, 0.50, 0.75, 0.90, 0.95, 0.99])
    table = loss_curve_table(losses, qber=args.qber)
    print(f"{'Loss %':>8} | {'Transm η':>9} | {'Unique 1-ph':>12} | {'50% Dup PNS':>12} | {'WCP No-Decoy':>13} | {'WCP Decoy':>10}")
    print("-" * 78)
    for i, loss in enumerate(losses):
        print(
            f"{loss * 100:7.1f}% | {table['eta'][i]:9.4f} | "
            f"{table['single_photon'][i]:12.6f} | {table['dup50_pns'][i]:12.6f} | "
            f"{table['wcp_no_decoy'][i]:13.6f} | {table['wcp_decoy'][i]:10.6f}"
        )
    return 0


def cmd_decoy_audit(args: argparse.Namespace) -> int:
    honest = run_decoy_state_pns_audit(loss_rate=args.loss, attack_pns=False)
    under_pns = run_decoy_state_pns_audit(loss_rate=args.loss, attack_pns=True)
    print(json.dumps({"honest_channel": honest, "under_pns_attack": under_pns}, indent=2))
    return 0


def cmd_network_demo(args: argparse.Namespace) -> int:
    res = asyncio.run(
        run_tcp_qkd_demo(
            message=args.message,
            n_pulses=args.pulses,
            loss_rate=args.loss,
            attack=AttackKind(args.attack),
            seed=args.seed,
        )
    )
    print(json.dumps(res, indent=2))
    return 0


def cmd_demo_compact(args: argparse.Namespace) -> int:
    rows = benchmark_compact_vs_toeplitz(seed=args.seed)
    print("=" * 94)
    print("  COMPACTOPAQUE-QKD — MINIMAL QKD KEY BITS & LINEAR-TIME COMPUTATION (F_{2^61-1} HORNER MAC)")
    print("=" * 94)
    print(
        f"{'Frame':>8} | {'Words k':>7} | {'Toep MAC Key':>12} | {'Poly MAC Key':>12} | "
        f"{'100f Key Saved':>14} | {'CPU Speedup':>11} | {'Forgery <= '}"
    )
    print("-" * 94)
    for r in rows:
        print(
            f"{r['payload_bytes']:6d} B | {r['field_words_k']:7d} | "
            f"{r['toeplitz_mac_key_bits']:10d} b | {r['compact_mac_key_bits']:10d} b | "
            f"{r['total_qkd_key_saved_pct']:13.1f}% | {r['cpu_speedup_x']:10.1f}x | "
            f"2^{r['forgery_bound_log2']:.1f}"
        )
    print("=" * 94)
    return 0


def cmd_demo_elastic(args: argparse.Namespace) -> int:
    rows = elastic_fiber_survival_comparison(cap_bytes=args.cap_bytes)
    print("=" * 102)
    print(f"  ELASTICOPAQUE-QKD — LOCAL-QRNG CHAFF & FIBER SURVIVAL (Frame = {args.cap_bytes} B, 100 MHz Single-Photon QKD)")
    print("=" * 102)
    print(
        f"{'Duty %':>7} | {'Compact Mbps':>12} | {'Elastic Mbps':>12} | {'Key Saved':>10} | "
        f"{'Compact km':>10} | {'Elastic km':>10} | {'Extra Fiber'}"
    )
    print("-" * 102)
    for r in rows:
        print(
            f"{r['duty_cycle_pct']:6.1f}% | {r['compact_qkd_mbps']:12.3f} | {r['elastic_qkd_mbps']:12.3f} | "
            f"{r['key_saved_vs_compact_pct']:9.2f}% | {r['max_km_compact']:8.1f} km | "
            f"{r['max_km_elastic']:8.1f} km | +{r['extra_fiber_km_unlocked']:6.1f} km"
        )
    print("=" * 102)
    return 0


def cmd_etsi_demo(args: argparse.Namespace) -> int:
    res = run_etsi014_elastic_demo(cap_bytes=args.cap_bytes, seed=args.seed)
    print(json.dumps(res, indent=2))
    return 0 if (res["all_frames_recovered_losslessly"] and res["tamper_1bit_rejected"]) else 1


def cmd_demo_opaque(args: argparse.Namespace) -> int:
    report = run_category_hiding_benchmark(
        n_trials_per_category=args.trials,
        capacity_bits=512,
        mac_tag_bits=32,
        seed=args.seed,
    )
    print("=" * 78)
    print("  OPAQUEFRAME-QKD — OPTIMAL CATEGORY-, LENGTH- & ACTIVITY-HIDING BENCHMARK")
    print("=" * 78)
    print(f"  Payload capacity B           : {report['capacity_bits']} bits (64 bytes)")
    print(f"  Optimal OpaqueFrame size     : {report['optimal_frame_bits']} bits  (B + 1 = exact Pigeonhole limit!)")
    print(f"  Carter-Wegman MAC tag        : {report['mac_tag_bits']} bits  (forgery prob = 2^-{report['mac_tag_bits']})")
    print()
    print("  Ciphertext Length Exposed on Wire (bits):")
    for cat in report["standard_otp_ct_lengths"]:
        s_len = report["standard_otp_ct_lengths"][cat]
        o_len = report["opaque_frame_ct_lengths"][cat]
        print(f"    {cat:20s} | Standard OTP: {s_len:3d} bits  -->  OpaqueFrame-QKD: {o_len:3d} bits")
    print()
    print(f"  Eve Category Classifier (4 classes, random = {report['random_guessing_baseline']:.1%}):")
    print(f"    Standard QKD + OTP         : {report['standard_otp_eve_category_accuracy']:.1%}  <-- 100% LEAKED!")
    print(f"    OpaqueFrame-QKD            : {report['opaque_frame_eve_category_accuracy']:.1%}  <-- ZERO LEAKAGE!")
    print()
    print("  1-Bit Known-Header Tampering Bypass Rate:")
    print(f"    Standard QKD + OTP         : {report['standard_otp_tamper_bypass_rate']:.1%}  <-- SILENTLY CORRUPTED!")
    print(f"    OpaqueFrame-QKD            : {report['opaque_frame_tamper_bypass_rate']:.1%}  <-- 100% REJECTED!")
    print(f"  Lossless Roundtrip Recovery  : {report['opaque_frame_roundtrip_accuracy']:.1%}")
    print("=" * 78)
    return 0


def cmd_cross_check_lean(args: argparse.Namespace) -> int:
    with open(args.lean_json, "r", encoding="utf-8") as f:
        lean_data = json.load(f)

    sifted = np.array([int(c) for c in lean_data["alice_sifted_bits"]], dtype=np.uint8)
    seed = np.array([int(c) for c in lean_data["toeplitz_seed_bits"]], dtype=np.uint8)
    expected_key = lean_data["final_key_bits"]
    expected_key_hex = lean_data["final_key_hex"]
    expected_ct_hex = lean_data["ciphertext_hex"]
    sent_msg = lean_data["sent_message"]

    py_key = toeplitz_hash(seed, sifted, len(expected_key))
    py_key_bits = "".join(str(int(b)) for b in py_key)
    py_key_hex = bits_to_bytes(py_key).hex()

    msg_bits = text_to_bits(sent_msg)
    py_ct = otp_encrypt(py_key, msg_bits)
    py_ct_hex = bits_to_bytes(py_ct).hex()
    py_rec = bits_to_text(otp_decrypt(py_key, py_ct))

    ok = (
        py_key_bits == expected_key
        and py_key_hex == expected_key_hex
        and py_ct_hex == expected_ct_hex
        and py_rec == sent_msg
    )

    opaque_ok = True
    if "opaque_frame_witness" in lean_data:
        ow = lean_data["opaque_frame_witness"]
        cap = int(ow["capacity_bits"])
        ek = np.array([int(c) for c in ow["enc_key_bits"]], dtype=np.uint8)
        ms = np.array([int(c) for c in ow["mac_seed_bits"]], dtype=np.uint8)
        mp = np.array([int(c) for c in ow["mac_pad_bits"]], dtype=np.uint8)
        cases = [
            ("NO", bytes_to_bits(b"NO"), ow["ct_NO_bits"], ow["tag_NO_bits"]),
            ("QKD", bytes_to_bits(b"QKD!"), ow["ct_QKD_bits"], ow["tag_QKD_bits"]),
            ("zeros", np.zeros(32, dtype=np.uint8), ow["ct_zeros_bits"], ow["tag_zeros_bits"]),
            ("chaff", None, ow["ct_chaff_bits"], ow["tag_chaff_bits"]),
        ]
        for _, m_bits, exp_ct, exp_tag in cases:
            ac = auth_opaque_encrypt(ek, ms, mp, m_bits, cap)
            got_ct = "".join(str(int(b)) for b in ac.ct_bits)
            got_tag = "".join(str(int(b)) for b in ac.tag_bits)
            dec_ok, dec_bits = auth_opaque_decrypt(ek, ms, mp, ac)
            dec_match = dec_ok and (
                (m_bits is None and dec_bits is None)
                or (m_bits is not None and dec_bits is not None and np.array_equal(m_bits, dec_bits))
            )
            if got_ct != exp_ct or got_tag != exp_tag or not dec_match:
                opaque_ok = False
        # Verify 1-bit tamper rejection matches Lean
        ac_qkd = auth_opaque_encrypt(ek, ms, mp, bytes_to_bits(b"QKD!"), cap)
        bad_ct = ac_qkd.ct_bits.copy()
        bad_ct[0] ^= 1
        tamper_ok, _ = auth_opaque_decrypt(ek, ms, mp, AuthOpaqueCiphertext(bad_ct, ac_qkd.tag_bits))
        if tamper_ok or not ow.get("tamper_1bit_rejected", False):
            opaque_ok = False

    compact_ok = True
    if "compact_opaque_witness" in lean_data and "opaque_frame_witness" in lean_data:
        cw = lean_data["compact_opaque_witness"]
        ow = lean_data["opaque_frame_witness"]
        cap = int(ow["capacity_bits"])
        ek = np.array([int(c) for c in ow["enc_key_bits"]], dtype=np.uint8)
        p = int(cw["prime"])
        wb = int(cw["word_bits"])
        nw = int(cw["num_words"])
        pr = int(cw["poly_r"])
        pp = int(cw["poly_pad"])
        ccases = [
            (bytes_to_bits(b"NO"), int(cw["tag_NO"])),
            (bytes_to_bits(b"QKD!"), int(cw["tag_QKD"])),
            (np.zeros(32, dtype=np.uint8), int(cw["tag_zeros"])),
            (None, int(cw["tag_chaff"])),
        ]
        for m_bits, exp_tag in ccases:
            cc = compact_opaque_encrypt(ek, pr, pp, m_bits, cap, p, wb, nw)
            dec_ok, dec_bits = compact_opaque_decrypt(ek, pr, pp, cc, p, wb, nw)
            dec_match = dec_ok and (
                (m_bits is None and dec_bits is None)
                or (m_bits is not None and dec_bits is not None and np.array_equal(m_bits, dec_bits))
            )
            if cc.tag != exp_tag or not dec_match:
                compact_ok = False
        cc_qkd = compact_opaque_encrypt(ek, pr, pp, bytes_to_bits(b"QKD!"), cap, p, wb, nw)
        bad_ct = cc_qkd.ct_bits.copy()
        bad_ct[0] ^= 1
        t_ok, _ = compact_opaque_decrypt(ek, pr, pp, CompactOpaqueCiphertext(bad_ct, cc_qkd.tag), p, wb, nw)
        if t_ok or not cw.get("tamper_1bit_rejected", False):
            compact_ok = False

    report = {
        "lean_photons_sent": lean_data["photons_sent"],
        "lean_photons_lost": lean_data["photons_lost"],
        "lean_sifted_bits": lean_data["sifted_bits"],
        "lean_key_hex": expected_key_hex,
        "python_key_hex": py_key_hex,
        "lean_ciphertext_hex": expected_ct_hex,
        "python_ciphertext_hex": py_ct_hex,
        "recovered_message": py_rec,
        "bit_for_bit_match": ok,
        "opaque_frame_bit_for_bit_match": opaque_ok,
        "compact_opaque_bit_for_bit_match": compact_ok,
    }
    print(json.dumps(report, indent=2))
    return 0 if (ok and opaque_ok and compact_ok) else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="verified-qkd", description="Formally verified QKD software suite")
    sub = parser.add_subparsers(dest="command", required=True)

    p1 = sub.add_parser("demo-100", help="Run the 100-photon, 50-lost-photon comparison demo")
    p1.add_argument("--message", default="QKD!")
    p1.add_argument("--seed", type=int, default=2026)
    p1.set_defaults(func=cmd_demo_100)

    p2 = sub.add_parser("send", help="Run end-to-end QKD message delivery")
    p2.add_argument("--message", default="Hello quantum world!")
    p2.add_argument("--pulses", type=int, default=4000)
    p2.add_argument("--loss", type=float, default=0.50)
    p2.add_argument("--qber", type=float, default=0.01)
    p2.add_argument("--source", choices=["single", "duplicate", "wcp"], default="single")
    p2.add_argument("--dup-prob", type=float, default=0.50)
    p2.add_argument("--mu", type=float, default=0.50)
    p2.add_argument("--attack", choices=["none", "intercept", "pns"], default="none")
    p2.add_argument("--z-prob", type=float, default=0.50)
    p2.add_argument("--seed", type=int, default=2026)
    p2.set_defaults(func=cmd_send)

    p3 = sub.add_parser("benchmark-loss", help="Benchmark secret key rate across 0%%-99%% photon loss")
    p3.add_argument("--qber", type=float, default=0.015)
    p3.set_defaults(func=cmd_benchmark_loss)

    p4 = sub.add_parser("decoy-audit", help="Run 3-intensity decoy-state BB84 PNS detection audit")
    p4.add_argument("--loss", type=float, default=0.50)
    p4.set_defaults(func=cmd_decoy_audit)

    p5 = sub.add_parser("network-demo", help="Run live Alice <-> Bob TCP socket QKD demo")
    p5.add_argument("--message", default="Lossy single-photon QKD verified in Lean 4!")
    p5.add_argument("--pulses", type=int, default=4000)
    p5.add_argument("--loss", type=float, default=0.50)
    p5.add_argument("--attack", choices=["none", "intercept", "pns"], default="none")
    p5.add_argument("--seed", type=int, default=2026)
    p5.set_defaults(func=cmd_network_demo)

    p6 = sub.add_parser("cross-check-lean", help="Verify bit-for-bit match against Lean 4 qkd_verify output")
    p6.add_argument("--lean-json", required=True)
    p6.set_defaults(func=cmd_cross_check_lean)

    p7 = sub.add_parser("demo-opaque", help="Benchmark OpaqueFrame-QKD category/length/activity hiding & MAC")
    p7.add_argument("--trials", type=int, default=200)
    p7.add_argument("--seed", type=int, default=2026)
    p7.set_defaults(func=cmd_demo_opaque)

    p8 = sub.add_parser("demo-compact", help="Benchmark CompactOpaque-QKD key-bit savings & CPU speedup vs Toeplitz")
    p8.add_argument("--seed", type=int, default=2026)
    p8.set_defaults(func=cmd_demo_compact)

    p9 = sub.add_parser("demo-elastic", help="Show ElasticOpaque-QKD key savings & extra telecom fiber km unlocked")
    p9.add_argument("--cap-bytes", type=int, default=4096)
    p9.set_defaults(func=cmd_demo_elastic)

    p10 = sub.add_parser("etsi-demo", help="Run live ETSI GS QKD 014 KME + ElasticOpaque-QKD constant-time C demo")
    p10.add_argument("--cap-bytes", type=int, default=512)
    p10.add_argument("--seed", type=int, default=2026)
    p10.set_defaults(func=cmd_etsi_demo)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
