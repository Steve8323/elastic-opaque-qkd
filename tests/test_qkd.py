"""
Comprehensive test suite for VerifiedQKD Python stack:
  - Exact BB84 Born rule probabilities & mutually unbiased bases
  - 100 unique photons, 50 lost -> exact message delivery with 0 Eve knowledge
  - Duplicate photons under 50% loss -> PNS steals 100% at 0.0% QBER
  - Intercept-Resend Eve -> ~25% QBER and automatic protocol abort
  - Brassard–Salvail Cascade error reconciliation at 1%-6% QBER
  - Toeplitz matrix 2-universal hashing linearity & exact empirical collision probability (2^-m)
  - Carter–Wegman polynomial MAC authenticity & tamper rejection
  - One-Time Pad correctness & uniformity
  - Decoy-state BB84 PNS detection via Y_1 yield anomaly
  - GLLP & finite-key rate curves across 0%-99% loss
  - Live Alice <-> Bob TCP asyncio socket QKD transmission
"""

from __future__ import annotations

import asyncio
import numpy as np
import pytest

from verified_qkd.bb84 import run_bb84_session, run_decoy_state_pns_audit
from verified_qkd.compact import (
    CompactOpaqueCiphertext,
    MERSENNE_61,
    benchmark_compact_vs_toeplitz,
    compact_opaque_decrypt,
    compact_opaque_encrypt,
    horner_poly_hash,
    horner_poly_mac,
)
from verified_qkd.network import run_tcp_qkd_demo
from verified_qkd.opaque import (
    AuthOpaqueCiphertext,
    SAMPLE_CATEGORIES,
    auth_opaque_decrypt,
    auth_opaque_encrypt,
    cw_toeplitz_mac,
    decode_opaque_frame,
    decrypt_opaque_stream,
    encode_opaque_frame,
    encrypt_opaque_stream,
    run_category_hiding_benchmark,
)
from verified_qkd.postproc import (
    bits_to_text,
    carter_wegman_mac,
    cascade_reconcile,
    otp_decrypt,
    otp_encrypt,
    text_to_bits,
    toeplitz_hash,
    verify_carter_wegman_mac,
)
from verified_qkd.quantum import (
    AttackConfig,
    AttackKind,
    Basis,
    ChannelConfig,
    SourceConfig,
    SourceKind,
    born_probability,
)
from verified_qkd.security import (
    decoy_state_bb84_rate,
    finite_key_secret_length,
    gllp_key_rate,
    pns_tagged_fraction,
    shor_preskill_per_sifted,
)


def test_born_rule_mub_exact():
    for b in (Basis.Z, Basis.X):
        for x in (0, 1):
            assert born_probability(b, x, b, x) == pytest.approx(1.0, abs=1e-12)
            assert born_probability(b, x, b, 1 - x) == pytest.approx(0.0, abs=1e-12)
    for x in (0, 1):
        for y in (0, 1):
            assert born_probability(Basis.Z, x, Basis.X, y) == pytest.approx(0.5, abs=1e-12)
            assert born_probability(Basis.X, x, Basis.Z, y) == pytest.approx(0.5, abs=1e-12)


def test_100_unique_photons_50_lost_delivers_message_securely():
    res = run_bb84_session(
        n_pulses=100,
        message="QKD!",
        source=SourceConfig(SourceKind.SINGLE_PHOTON),
        channel=ChannelConfig(loss_rate=0.50, exact_loss_count=50, misalignment_qber=0.0),
        attack=AttackConfig(AttackKind.PNS),  # Even with PNS Eve active!
        z_basis_prob=0.90,
        check_fraction=0.10,
        seed=2026,
    )
    assert res.n_pulses == 100
    assert res.photons_lost == 50
    assert res.photons_detected == 50
    assert res.unique_single_photons is True
    assert res.duplicate_pulses == 0
    assert res.aborted is False
    assert res.eve_pns_known_sifted_bits == 0
    assert res.eve_compromised_silently is False
    assert res.message_delivered_exact is True
    assert res.message_received == "QKD!"


def test_duplicate_photons_broken_silently_by_pns_under_50pct_loss():
    res = run_bb84_session(
        n_pulses=200,
        message="SECRET!",
        source=SourceConfig(SourceKind.DUPLICATE, duplicate_prob=0.60),
        channel=ChannelConfig(loss_rate=0.50, exact_loss_count=100, misalignment_qber=0.0),
        attack=AttackConfig(AttackKind.PNS),
        z_basis_prob=0.90,
        check_fraction=0.15,
        seed=1234,
    )
    assert res.photons_lost == 100
    assert res.photons_detected == 100
    assert res.qber_estimated == pytest.approx(0.0, abs=1e-12)
    assert res.aborted is False
    assert res.eve_pns_known_fraction == pytest.approx(1.0, abs=1e-12)
    assert res.eve_compromised_silently is True


def test_intercept_resend_triggers_25pct_qber_and_aborts():
    res = run_bb84_session(
        n_pulses=2000,
        message="TOP SECRET",
        source=SourceConfig(SourceKind.SINGLE_PHOTON),
        channel=ChannelConfig(loss_rate=0.50, misalignment_qber=0.0),
        attack=AttackConfig(AttackKind.INTERCEPT_RESEND, intercept_fraction=1.0),
        z_basis_prob=0.50,
        check_fraction=0.25,
        seed=99,
    )
    assert res.aborted is True
    assert 0.18 <= res.qber_true_sifted <= 0.32
    assert res.message_delivered_exact is False


def test_loss_tolerance_at_90pct_loss():
    res = run_bb84_session(
        n_pulses=16_000,
        message="90% of photons lost, message still gets through!",
        source=SourceConfig(SourceKind.SINGLE_PHOTON),
        channel=ChannelConfig(loss_rate=0.90, misalignment_qber=0.01),
        attack=AttackConfig(AttackKind.NONE),
        z_basis_prob=0.50,
        check_fraction=0.15,
        seed=555,
    )
    assert res.photons_lost > 14_000
    assert res.aborted is False
    assert res.cascade_residual_errors == 0
    assert res.message_delivered_exact is True
    assert res.message_received == "90% of photons lost, message still gets through!"


def test_cascade_reconciles_noisy_key_completely():
    rng = np.random.default_rng(7)
    n = 4000
    alice = rng.integers(0, 2, size=n, dtype=np.uint8)
    flips = rng.random(n) < 0.03
    bob = np.where(flips, alice ^ 1, alice).astype(np.uint8)

    cas = cascade_reconcile(alice, bob, qber_est=0.03, n_passes=4, seed=42)
    assert cas.residual_errors == 0
    assert np.array_equal(alice, cas.bob_reconciled)
    assert cas.leak_ec_bits > 0
    assert cas.efficiency_f < 1.35


def test_toeplitz_linearity_and_exact_2_universality():
    rng = np.random.default_rng(123)
    # 1. Linearity check (both small direct path and large FFT path)
    for n, m in [(45, 32), (1024, 512)]:
        seed = rng.integers(0, 2, size=n + m - 1, dtype=np.uint8)
        x = rng.integers(0, 2, size=n, dtype=np.uint8)
        y = rng.integers(0, 2, size=n, dtype=np.uint8)
        hx = toeplitz_hash(seed, x, m)
        hy = toeplitz_hash(seed, y, m)
        hxy = toeplitz_hash(seed, x ^ y, m)
        assert np.array_equal(hxy, hx ^ hy)

    # 2. Exact exhaustive 2-universality check over ALL 2^(n+m-1) seeds for small (n=5, m=4)
    n, m = 5, 4
    x = np.array([1, 0, 1, 1, 0], dtype=np.uint8)
    y = np.array([1, 1, 0, 1, 0], dtype=np.uint8)
    seed_len = n + m - 1  # 8 -> 256 total seeds
    collisions = 0
    for mask in range(1 << seed_len):
        s = np.array([(mask >> b) & 1 for b in range(seed_len)], dtype=np.uint8)
        if np.array_equal(toeplitz_hash(s, x, m), toeplitz_hash(s, y, m)):
            collisions += 1
    # Proven theorem: exact collision count is 2^(n-1) = 16 out of 256 (= 1 / 2^4)
    assert collisions == (1 << (n - 1))


def test_carter_wegman_mac_rejects_tampering():
    msg = b'{"step":"sift","indices":[1,3,5,7]}'
    a, b = 987654321012345, 123456789098765
    tag = carter_wegman_mac(msg, a, b)
    assert verify_carter_wegman_mac(msg, tag, a, b) is True
    tampered = b'{"step":"sift","indices":[1,3,5,8]}'
    assert verify_carter_wegman_mac(tampered, tag, a, b) is False
    assert verify_carter_wegman_mac(msg, tag ^ 1, a, b) is False


def test_otp_roundtrip():
    msg = "Quantum Key Distribution!"
    bits = text_to_bits(msg)
    rng = np.random.default_rng(1)
    key = rng.integers(0, 2, size=len(bits), dtype=np.uint8)
    ct = otp_encrypt(key, bits)
    assert not np.array_equal(ct, bits)
    pt = otp_decrypt(key, ct)
    assert bits_to_text(pt) == msg


def test_gllp_and_decoy_state_security_bounds():
    # Unique single photons stay strictly positive even at 99% loss (eta = 0.01)
    assert gllp_key_rate(eta=0.50, delta=0.0, qber=0.01) > 0.20
    assert gllp_key_rate(eta=0.01, delta=0.0, qber=0.01) > 0.0
    # 50% duplicates under 50% loss -> delta = 1.0 -> GLLP collapses to 0!
    delta = pns_tagged_fraction(p_multi=0.50, eta=0.50)
    assert delta == pytest.approx(1.0)
    assert gllp_key_rate(eta=0.50, delta=delta, qber=0.0) == 0.0
    # Shor-Preskill threshold at f_EC = 1.0 is ~11%
    assert shor_preskill_per_sifted(0.10, f_ec=1.0) > 0.0
    assert shor_preskill_per_sifted(0.12, f_ec=1.0) == 0.0
    # Decoy state BB84 stays positive at 90% loss and catches PNS!
    assert decoy_state_bb84_rate(eta=0.10) > 0.0
    honest = run_decoy_state_pns_audit(loss_rate=0.50, attack_pns=False)
    pns = run_decoy_state_pns_audit(loss_rate=0.50, attack_pns=True)
    assert honest["pns_alarm_triggered"] is False
    assert pns["pns_alarm_triggered"] is True
    # Finite-key bound positive for realistic block size (9615 composable secret bits)
    assert finite_key_secret_length(n_key=20_000, n_check=4_000, qber_est=0.015, leak_ec_bits=2800) > 9_000


def test_live_tcp_qkd_demo():
    res = asyncio.run(
        run_tcp_qkd_demo(
            message="TCP QKD 50% loss verified!",
            n_pulses=4000,
            loss_rate=0.50,
            misalignment_qber=0.01,
            attack=AttackKind.NONE,
            seed=2026,
        )
    )
    assert res["exact_delivery"] is True
    assert res["bob"]["recovered_message"] == "TCP QKD 50% loss verified!"
    assert res["alice"]["photons_lost"] > 1800

    # And TCP demo aborts under Intercept-Resend Eve!
    res_eve = asyncio.run(
        run_tcp_qkd_demo(
            message="Should abort!",
            n_pulses=2000,
            loss_rate=0.50,
            misalignment_qber=0.0,
            attack=AttackKind.INTERCEPT_RESEND,
            seed=2026,
        )
    )
    assert res_eve["exact_delivery"] is False
    assert res_eve["alice"]["aborted"] is True


def test_opaque_frame_exact_bijection_and_optimality():
    # Exhaustive check for B = 5 (64 total 6-bit frames: 63 real messages + 1 chaff frame!)
    B = 5
    seen_frames: set[tuple[int, ...]] = set()
    # Chaff frame -> all zeros
    chaff = encode_opaque_frame(None, B)
    assert len(chaff) == B + 1
    assert decode_opaque_frame(chaff) is None
    seen_frames.add(tuple(int(x) for x in chaff))
    # Every binary message of length 0..B
    for length in range(B + 1):
        for mask in range(1 << length):
            m = np.array([(mask >> b) & 1 for b in range(length)], dtype=np.uint8)
            frame = encode_opaque_frame(m, B)
            assert len(frame) == B + 1
            dec = decode_opaque_frame(frame)
            assert dec is not None and np.array_equal(dec, m)
            seen_frames.add(tuple(int(x) for x in frame))
    # Exact bijection: ALL 2^(B+1) = 64 frames covered with ZERO waste!
    assert len(seen_frames) == (1 << (B + 1))


def test_cw_toeplitz_mac_exact_unforgeability():
    # Exhaustive verification of exact 2^(-t) forgery probability for B = 3 (4-bit ct), t = 3
    B, t = 3, 3
    ct = np.array([1, 0, 1, 1], dtype=np.uint8)
    ct_forged = np.array([0, 0, 1, 1], dtype=np.uint8)  # 1-bit header flip!
    tag = np.array([1, 1, 0], dtype=np.uint8)
    tag_forged = np.array([0, 1, 1], dtype=np.uint8)

    seed_len = B + t  # 6 -> 64 seeds
    accepted = 0
    for mask in range(1 << seed_len):
        s = np.array([(mask >> b) & 1 for b in range(seed_len)], dtype=np.uint8)
        # Unique mac_pad consistent with observed (ct, tag)
        from verified_qkd.postproc import toeplitz_hash
        mac_pad = (tag ^ toeplitz_hash(s, ct, t)).astype(np.uint8)
        if np.array_equal(cw_toeplitz_mac(s, mac_pad, ct_forged), tag_forged):
            accepted += 1
    # Proven theorem: exact count is 2^B = 8 out of 2^(B+t) = 64 (= 1 / 2^3)
    assert accepted == (1 << B)


def test_opaque_stream_multi_frame_and_category_benchmark():
    rng = np.random.default_rng(99)
    n_frames, cap, tag_bits = 4, 128, 32
    per_frame_key = (cap + 1) + (cap + tag_bits) + tag_bits
    key_pool = rng.integers(0, 2, size=n_frames * per_frame_key, dtype=np.uint8)

    # Every category (MP4 video header, PNG header, "NO", and Idle Chaff) consumes
    # the EXACT SAME QKD key budget and emits the EXACT SAME wire shape!
    for name, raw in SAMPLE_CATEGORIES.items():
        pkt, used = encrypt_opaque_stream(raw, n_frames, cap, tag_bits, key_pool)
        assert used == n_frames * per_frame_key
        assert len(pkt.frames) == n_frames
        assert all(len(f.ct_bits) == cap + 1 and len(f.tag_bits) == tag_bits for f in pkt.frames)
        ok, rec = decrypt_opaque_stream(pkt, key_pool)
        assert ok is True
        assert rec == raw

        # Flip 1 bit in frame 0 -> MUST be rejected!
        bad_ct = pkt.frames[0].ct_bits.copy()
        bad_ct[0] ^= 1
        pkt.frames[0] = AuthOpaqueCiphertext(bad_ct, pkt.frames[0].tag_bits)
        ok_bad, _ = decrypt_opaque_stream(pkt, key_pool)
        assert ok_bad is False

    bench = run_category_hiding_benchmark(n_trials_per_category=100, capacity_bits=512, mac_tag_bits=32, seed=42)
    assert bench["standard_otp_eve_category_accuracy"] == pytest.approx(1.0)
    assert 0.15 <= bench["opaque_frame_eve_category_accuracy"] <= 0.35
    assert bench["standard_otp_tamper_bypass_rate"] == pytest.approx(1.0)
    assert bench["opaque_frame_tamper_bypass_rate"] == pytest.approx(0.0)
    assert bench["opaque_frame_roundtrip_accuracy"] == pytest.approx(1.0)


def test_compact_opaque_poly_mac_exact_root_bound_and_speedup():
    # Exhaustive check over prime F_257 for k = 4 words: forgery count MUST be <= k = 4!
    p = 257
    chunks = [42, 13, 200, 7]
    chunks_forged = [43, 13, 200, 7]  # 1-bit flip in word 0
    tag, tag_forged = 111, 222
    accepted = 0
    for r in range(p):
        pad = (tag - horner_poly_hash(chunks, r, p)) % p
        if horner_poly_mac(chunks_forged, r, pad, p) == tag_forged:
            accepted += 1
    assert accepted <= len(chunks)

    # Full CompactOpaque roundtrip + 1-bit tamper rejection over Mersenne prime 2^61 - 1
    rng = np.random.default_rng(77)
    B = 512
    enc_key = rng.integers(0, 2, size=B + 1, dtype=np.uint8)
    poly_r = int(rng.integers(1, MERSENNE_61))
    poly_pad = int(rng.integers(0, MERSENNE_61))
    for raw in SAMPLE_CATEGORIES.values():
        m_bits = None if raw is None else np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="big")
        cc = compact_opaque_encrypt(enc_key, poly_r, poly_pad, m_bits, B)
        ok, dec = compact_opaque_decrypt(enc_key, poly_r, poly_pad, cc)
        assert ok is True
        if m_bits is None:
            assert dec is None
        else:
            assert dec is not None and np.array_equal(dec, m_bits)
        # Flip 1 bit -> rejected!
        bad = cc.ct_bits.copy()
        bad[0] ^= 1
        ok_bad, _ = compact_opaque_decrypt(enc_key, poly_r, poly_pad, CompactOpaqueCiphertext(bad, cc.tag))
        assert ok_bad is False

    # Benchmark confirms ~47-50% QKD key savings & massive CPU speedup
    rows = benchmark_compact_vs_toeplitz([64, 4096], n_timing_iters=15, seed=2026)
    assert rows[0]["total_qkd_key_saved_pct"] > 45.0
    assert rows[1]["mac_key_reduction_x"] > 500.0
    assert rows[1]["cpu_speedup_x"] > 2.0


def test_leftover_hash_lemma_bound_exact():
    """Exact exhaustive check of Lean 4 `leftover_hash_lemma_toeplitz`: Δ² ≤ (1/4)·2^m·collProb(P)."""
    n, m = 5, 2
    # Construct a heavily biased distribution P on {0,1}^5 (32 strings)
    weights = np.array([1 + (x % 7 == 0) * 9 + (x < 8) * 3 for x in range(1 << n)], dtype=np.float64)
    probs = weights / weights.sum()
    coll_prob = float(np.sum(probs ** 2))

    seed_len = n + m - 1  # 6 -> 64 seeds
    n_seeds = 1 << seed_len
    n_outs = 1 << m
    ideal = 1.0 / (n_seeds * n_outs)

    xs = [np.array([(x >> b) & 1 for b in range(n)], dtype=np.uint8) for x in range(1 << n)]
    tv_sum = 0.0
    for smask in range(n_seeds):
        s = np.array([(smask >> b) & 1 for b in range(seed_len)], dtype=np.uint8)
        out_probs = np.zeros(n_outs, dtype=np.float64)
        for x_idx, xv in enumerate(xs):
            y = toeplitz_hash(s, xv, m)
            y_idx = sum(int(y[b]) << b for b in range(m))
            out_probs[y_idx] += probs[x_idx] / n_seeds
        tv_sum += float(np.sum(np.abs(out_probs - ideal)))
    tv_dist = 0.5 * tv_sum
    lhl_rhs = 0.25 * (1 << m) * coll_prob
    assert tv_dist ** 2 <= lhl_rhs + 1e-15


def test_rational_chernoff_qber_bound_exact():
    """Exact check of Lean 4 `chernoff_qber_lower_tail`: Pr[Bin(m,p) ≤ k] ≤ ((1-p)+p·μ)^m / μ^k."""
    import math
    m, k = 20, 1
    p = 0.25
    mu = 1.0 / 3.0
    exact_prob = sum(math.comb(m, j) * (p ** j) * ((1.0 - p) ** (m - j)) for j in range(k + 1))
    chernoff_rhs = (((1.0 - p) + p * mu) ** m) / (mu ** k)
    assert exact_prob <= chernoff_rhs + 1e-15
    # Verify our concrete Lean 4 certificate parameters (p=11%, m=200, k=4 -> < 1e-5; m=500, k=10 -> < 1e-12)
    p11, mu5 = 0.11, 0.20
    assert (((1.0 - p11) + p11 * mu5) ** 200) / (mu5 ** 4) < 1e-5
    assert (((1.0 - p11) + p11 * mu5) ** 500) / (mu5 ** 10) < 1e-12


def test_multi_frame_reusable_r_poly_mac_union_bound():
    """Exhaustive check of Lean 4 `multi_frame_poly_mac_count_le`: across N frames of k words, ≤ N·k bad keys r."""
    p = 257
    k = 3
    attempts = [
        ([11, 22, 33], [12, 22, 33], 50, 99),
        ([100, 200, 5], [100, 201, 5], 17, 88),
        ([7, 7, 7], [7, 7, 8], 250, 3),
        ([255, 0, 128], [254, 0, 128], 1, 2),
    ]
    any_accepted = 0
    for r in range(p):
        forged_any = False
        for chunks, chunks_forged, tag, tag_forged in attempts:
            pad = (tag - horner_poly_hash(chunks, r, p)) % p
            if horner_poly_mac(chunks_forged, r, pad, p) == tag_forged:
                forged_any = True
                break
        if forged_any:
            any_accepted += 1
    assert any_accepted <= len(attempts) * k


def test_elastic_opaque_c_and_python_bit_for_bit_match():
    """Verify Constant-Time C ElasticOpaque matches Python bit-for-bit across all modes & chaff."""
    from verified_qkd.elastic import ElasticCiphertext, ElasticQKDCEngine, elastic_decrypt_py, elastic_encrypt_py

    eng = ElasticQKDCEngine()
    rng = np.random.default_rng(2026)
    cap = 512
    k_hdr = bytes(rng.integers(0, 256, size=2, dtype=np.uint8))
    k_body = bytes(rng.integers(0, 256, size=cap, dtype=np.uint8))
    qrng = bytes(rng.integers(0, 256, size=cap + 2, dtype=np.uint8))
    poly_r = 1152921504606846977
    poly_pad = 987654321012345

    samples = [
        None,  # 1-bit-key CHAFF!
        b"",   # 0-byte real message
        b"NO",
        b"\x00\x00\x00\x00\x00\x00\x00\x00",  # all zeros
        bytes([i % 256 for i in range(cap)]),  # full capacity
    ]
    for msg in samples:
        ct_py = elastic_encrypt_py(msg, cap, k_hdr, k_body, qrng, poly_r, poly_pad)
        ct_c = eng.encrypt_ct(msg, cap, k_hdr, k_body, qrng, poly_r, poly_pad)
        assert ct_c.wire_bytes == ct_py.wire_bytes
        assert ct_c.tag == ct_py.tag
        assert ct_c.qkd_enc_bits_consumed == ct_py.qkd_enc_bits_consumed
        assert len(ct_c.wire_bytes) == cap + 2
        if msg is None:
            assert ct_c.qkd_enc_bits_consumed == 1  # ONLY 1 shared QKD enc bit!
        else:
            assert ct_c.qkd_enc_bits_consumed == 16 + 8 * len(msg)

        ok_py, dec_py, cons_py = elastic_decrypt_py(ct_c, cap, k_hdr, k_body, poly_r, poly_pad)
        ok_c, dec_c, cons_c = eng.decrypt_ct(ct_c, cap, k_hdr, k_body, poly_r, poly_pad)
        assert ok_py and ok_c
        assert dec_py == msg and dec_c == msg
        assert cons_py == cons_c == ct_c.qkd_enc_bits_consumed

        # 1-bit tamper on header & body rejected by BOTH C and Python!
        for pos in [0, 1, 2, cap + 1]:
            bad = bytearray(ct_c.wire_bytes)
            bad[pos] ^= 0x01
            bad_ct = ElasticCiphertext(bytes(bad), ct_c.tag, ct_c.qkd_enc_bits_consumed)
            assert elastic_decrypt_py(bad_ct, cap, k_hdr, k_body, poly_r, poly_pad)[0] is False
            assert eng.decrypt_ct(bad_ct, cap, k_hdr, k_body, poly_r, poly_pad)[0] is False


def test_fast_mersenne_4way_horner_matches_reference():
    """Verify C 4-way ILP zero-division Mersenne Horner matches exact polynomial MAC for all lengths."""
    from verified_qkd.elastic import ElasticQKDCEngine, horner_mac_bytes56_py

    eng = ElasticQKDCEngine()
    rng = np.random.default_rng(1337)
    r = 171798691840000123
    pad = 42424242424242

    # Test word-level across k = 0..100
    all_words = [int(rng.integers(0, (1 << 60))) for _ in range(100)]
    for k in range(101):
        sub = all_words[:k]
        got = eng.horner4_mac_words(sub, r, pad)
        exp = horner_poly_mac(sub, r, pad, MERSENNE_61) if k > 0 else pad % MERSENNE_61
        assert got == exp

    # Test byte56-level across all remainder alignments (0..100 bytes + 4098 bytes)
    buf = bytes(rng.integers(0, 256, size=4098, dtype=np.uint8))
    for n in list(range(101)) + [514, 4098]:
        assert eng.horner4_mac_bytes56(buf[:n], r, pad) == horner_mac_bytes56_py(buf[:n], r, pad)


def test_elastic_kraft_fiber_survival_separation():
    """Verify ElasticOpaque unlocks +50 to +135 km extra zero-leakage fiber distance on bursty links."""
    from verified_qkd.elastic import elastic_fiber_survival_comparison

    rows = elastic_fiber_survival_comparison(cap_bytes=4096)
    by_duty = {r["duty_cycle_pct"]: r for r in rows}
    # At 10% bursty duty cycle: ~90% key saved, +49+ km extra fiber!
    assert by_duty[10.0]["key_saved_vs_compact_pct"] > 89.0
    assert by_duty[10.0]["extra_fiber_km_unlocked"] > 45.0
    # At 0% idle chaff: >99.7% key saved, >130 km extra fiber!
    assert by_duty[0.0]["key_saved_vs_compact_pct"] > 99.7
    assert by_duty[0.0]["extra_fiber_km_unlocked"] > 130.0


def test_live_etsi_qkd_014_elastic_session():
    """Live localhost ETSI GS QKD 014 KME REST servers + 50%-loss BB84 + Hardened M127 AAD C ElasticOpaque."""
    from verified_qkd.etsi014 import BitKeyCursor, run_etsi014_elastic_demo

    res = run_etsi014_elastic_demo(n_pulses=160_000, loss_rate=0.50, cap_bytes=512, seed=2026)
    assert res["slot_capacity_bytes"] == 512
    assert res["single_use_zeroization_enforced"] is True
    assert res["all_frames_recovered_losslessly"] is True
    assert res["alice_bob_key_pointers_synced"] is True
    assert res["mac_pads_decoupled_by_epoch_seq"] is True
    assert res["actual_enc_bit_cursor_consumed"] == 4383
    assert res["elastic_qkd_bits_consumed"] == 4383 + 127 + 10 * 127
    assert res["tamper_1bit_rejected"] is True
    assert res["replay_attack_rejected"] is True
    assert res["cross_epoch_splice_rejected"] is True
    assert res["drop_cache_retransmit_recovered"] is True
    assert res["hard_blackout_epoch_resync_ok"] is True
    assert res["qkd_key_saved_vs_compact_pct"] > 70.0

    # Verify BitKeyCursor strict bit-disjointness when chaff precedes real frames (LSB bit 0 = flag)
    cur = BitKeyCursor(bytes([0b10110101, 0b01001110, 0xAA, 0x55, 0xF0]))
    b0 = cur.peek_bytes(1)[0]
    assert (b0 & 1) == 1  # bit 0 of byte 0
    cur.advance_bits(1)
    b1 = cur.peek_bytes(1)[0]
    assert (b1 & 1) == 0  # bit 1 of byte 0 (bit 0 never reused!)
    cur.advance_bits(1)
    b2 = cur.peek_bytes(1)[0]
    assert (b2 & 1) == 1  # bit 2 of byte 0


def test_elastic_v2_m127_aad_c_vs_python_and_64kb_superframe():
    """Verify Hardened ElasticOpaque v2 (Certified M127 AAD + 64KB superframe) C <-> Python exact match
    plus replay, reorder, cross-epoch splice, and local-QRNG tail tamper rejection."""
    from verified_qkd.elastic import (
        MERSENNE_127,
        ElasticCiphertextV2,
        ElasticQKDCEngine,
        elastic_v2_decrypt_py,
        elastic_v2_encrypt_py,
    )

    eng = ElasticQKDCEngine()
    rng = np.random.default_rng(202612)
    poly_r127 = (int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % (MERSENNE_127 - 1)) + 1
    poly_pad127 = int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % MERSENNE_127

    for cap in [512, 4096, 65536]:
        k_hdr = bytes(rng.integers(0, 256, size=3, dtype=np.uint8))
        k_body = bytes(rng.integers(0, 256, size=cap, dtype=np.uint8))
        qrng = bytes(rng.integers(0, 256, size=cap + 3, dtype=np.uint8))

        samples = [
            None,  # 1-bit enc + 127-bit M127 MAC = 128 bits EVEN ON 64 KB SUPERFRAME!
            b"",
            b"OK",
            bytes([i % 256 for i in range(min(cap, 123))]),
            bytes([(i * 37) % 256 for i in range(cap)]),
        ]
        for idx, msg in enumerate(samples):
            ep, sq = 17, 500 + idx
            ct_c = eng.encrypt_v2_ct(msg, ep, sq, cap, k_hdr, k_body, qrng, poly_r127, poly_pad127)
            if cap <= 4096 or msg is None:
                ct_py = elastic_v2_encrypt_py(msg, ep, sq, cap, k_hdr, k_body, qrng, poly_r127, poly_pad127)
                assert ct_c.wire_bytes == ct_py.wire_bytes
                assert ct_c.tag127 == ct_py.tag127
                assert ct_c.qkd_enc_bits_consumed == ct_py.qkd_enc_bits_consumed
            assert len(ct_c.wire_bytes) == cap + 3
            assert ct_c.qkd_enc_bits_consumed == (1 if msg is None else 24 + 8 * len(msg))

            ok, dec, cons = eng.decrypt_v2_ct(ct_c, ep, sq, cap, k_hdr, k_body, poly_r127, poly_pad127)
            assert ok is True and dec == msg and cons == ct_c.qkd_enc_bits_consumed

            # Replay / Reorder attack (wrong seq) -> REJECTED!
            assert eng.decrypt_v2_ct(ct_c, ep, sq + 1, cap, k_hdr, k_body, poly_r127, poly_pad127)[0] is False
            # Cross-epoch splice attack (wrong epoch) -> REJECTED!
            assert eng.decrypt_v2_ct(ct_c, ep + 1, sq, cap, k_hdr, k_body, poly_r127, poly_pad127)[0] is False
            # 1-bit tamper on local-QRNG tail byte -> REJECTED!
            bad = bytearray(ct_c.wire_bytes)
            bad[-1] ^= 0x80
            bad_ct = ElasticCiphertextV2(ep, sq, bytes(bad), ct_c.tag127, ct_c.qkd_enc_bits_consumed)
            assert eng.decrypt_v2_ct(bad_ct, ep, sq, cap, k_hdr, k_body, poly_r127, poly_pad127)[0] is False
            if cap <= 4096:
                assert elastic_v2_decrypt_py(bad_ct, ep, sq, cap, k_hdr, k_body, poly_r127, poly_pad127)[0] is False


def test_horner8_m61_and_horner4_m127_randomized_differential():
    """250+ randomized differential checks verifying 8-way M61 & 4-way M127 AAD C engines match
    exact arbitrary-precision Python reference bit-for-bit across all alignments."""
    from verified_qkd.elastic import (
        MERSENNE_127,
        ElasticQKDCEngine,
        horner_m127_aad_mac_py,
        horner_mac_bytes56_py,
    )

    eng = ElasticQKDCEngine()
    rng = np.random.default_rng(9999)
    r61 = int(rng.integers(1, MERSENNE_61))
    pad61 = int(rng.integers(0, MERSENNE_61))
    r127 = (int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % (MERSENNE_127 - 1)) + 1
    pad127 = int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % MERSENNE_127

    buf = bytes(rng.integers(0, 256, size=2048, dtype=np.uint8))
    lengths = list(range(0, 150)) + [255, 256, 513, 515, 1024, 1500, 2048]
    for idx, n in enumerate(lengths):
        chunk = buf[:n]
        assert eng.horner8_mac_bytes56(chunk, r61, pad61) == horner_mac_bytes56_py(chunk, r61, pad61)
        assert eng.horner4_m127_mac_aad_bytes120(idx, idx * 13 + 7, chunk, r127, pad127) == horner_m127_aad_mac_py(
            idx, idx * 13 + 7, chunk, r127, pad127
        )


def test_superframe_m127_fiber_and_super_rate_burst_reservoir():
    """Verify 64KB SuperframeElasticOpaque-M127 (4,112x idle reduction, +180 km extra fiber at
    115-bit IT authentication) AND Physical Separation #2 (Super-Link-Rate Bursting at 65 km!)."""
    from verified_qkd.elastic import (
        simulate_super_rate_burst_reservoir,
        superframe_m127_fiber_survival_comparison,
    )

    rows = superframe_m127_fiber_survival_comparison()
    by_duty = {r["duty_cycle_pct"]: r for r in rows}
    # At 0% idle: 4,112x less shared QKD key than CompactOpaque-M127, +180+ km extra fiber!
    assert by_duty[0.0]["superframe_reduction_vs_compact_x"] > 4100.0
    assert by_duty[0.0]["extra_fiber_km_superframe"] > 180.0
    # At 1% duty cycle: +95+ km extra fiber even with 127-bit certified IT MAC!
    assert by_duty[1.0]["extra_fiber_km_superframe"] > 95.0

    # Physical Separation #2: At 65 km fiber, QKD rate (~2.0 Mbps) < Peak wire rate (16.4 Mbps)
    burst = simulate_super_rate_burst_reservoir(fiber_km=65.0, idle_seconds=10.0, burst_seconds=1.0)
    assert burst["physical_qkd_rate_mbps"] < burst["peak_wire_rate_mbps"]
    assert burst["compact_can_charge_reservoir"] is False
    assert burst["elastic_super_rate_burst_survived"] is True
    assert burst["elastic_reserve_remaining_mbit"] > 0.0


def test_arm64_constant_time_disassembly_zero_secret_branches():
    """Static binary audit: verify compiled ARM64 machine code of v2 CT encrypt/decrypt has
    ZERO secret-dependent conditional branch instructions (only the 4 public cap_bytes
    loop-bound branches; constant-time csetm/ccmp/cset dataflow instructions are allowed)."""
    import platform
    import re
    import subprocess
    from pathlib import Path

    if platform.system() != "Darwin" or platform.machine() != "arm64":
        pytest.skip("ARM64 macOS otool disassembly audit only runs on Apple Silicon")

    dylib = Path(__file__).resolve().parents[1] / "c_engine" / "libelastic_qkd.dylib"
    out = subprocess.check_output(["otool", "-tv", str(dylib)], text=True)
    for sym in ["_qkd_elastic_v2_encrypt_ct:", "_qkd_elastic_v2_decrypt_ct:"]:
        start = out.index(sym)
        end = out.find("\n_", start + 1)
        block = out[start : end if end != -1 else None]
        branches = [l for l in block.splitlines() if re.search(r"\t(b\.|cbz|cbnz|tbz|tbnz)\b", l)]
        # Strictly <= 4 conditional branches (public cap_bytes loop entry/back-edge) — ZERO secret branches!
        assert len(branches) <= 4, f"Unexpected branches in {sym}: {branches}"



