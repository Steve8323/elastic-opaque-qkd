#!/usr/bin/env python3
"""
Reproducible Benchmark: Multi-Hop Anonymous ElasticMesh-QKD v3 over Live Asyncio TCP Sockets,
Real Mutual-TLS ETSI GS QKD 014 KMEs, Physics-Calibrated Lim et al. (PRA 2014) Decoy-State
Optical Links, and Lean-Verified Constant-Time C11 Kernel (`libverified_qkd_v3.dylib`).

SCIENTIFIC INTEGRITY NOTICE:
    Optical fiber link key-generation rates are computed using the physics-calibrated
    Lim et al. (PRA 2014) finite-size 3-intensity decoy-state BB84 model (`optical_trace.py`),
    NOT measured from physical optical lasers/SPDs. All mTLS X.509 handshakes, ETSI-014 REST
    calls, TCP socket framing, and Lean-generated C11 cryptographic kernel executions are live.
"""

from __future__ import annotations

import argparse
import asyncio
import json
import secrets
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "python") not in sys.path:
    sys.path.insert(0, str(ROOT / "python"))

from verified_qkd.mesh import (
    MeshMessageRequest,
    VerifiedV3CEngine,
    default_metro_5node_topology,
    run_live_mesh_session,
)
from verified_qkd.optical_trace import METRO_SNSPD_1GHZ, lim2014_decoy_bb84_rate


def bench_v3_c_hop_kernel(cap_bytes: int = 4096, iters: int = 5000) -> dict:
    """Measure direct C11 `libverified_qkd_v3.dylib` per-hop encrypt & decrypt throughput."""
    engine = VerifiedV3CEngine()
    k_hdr = secrets.token_bytes(4)
    k_body = secrets.token_bytes(cap_bytes)
    qrng = secrets.token_bytes(4 + cap_bytes)
    msg = secrets.token_bytes(cap_bytes)
    r127 = int.from_bytes(secrets.token_bytes(16), "little") & ((1 << 127) - 1)
    pad127 = int.from_bytes(secrets.token_bytes(16), "little") & ((1 << 127) - 1)
    if r127 == (1 << 127) - 1:
        r127 = 12345
    if pad127 == (1 << 127) - 1:
        pad127 = 67890

    # Warmup
    cell_real = engine.mesh_hop_encrypt_ct(msg, 5, 4, 0, 1, 0, 0, cap_bytes, k_hdr, k_body, qrng, r127, pad127)
    cell_chaff = engine.mesh_hop_encrypt_ct(None, 0, 0, 0, 1, 0, 1, cap_bytes, k_hdr, k_body, qrng, r127, pad127)

    t0 = time.perf_counter()
    for i in range(iters):
        engine.mesh_hop_encrypt_ct(msg, 5, 4, 0, 1, 0, i, cap_bytes, k_hdr, k_body, qrng, r127, pad127)
    t_real_enc = time.perf_counter() - t0

    t0 = time.perf_counter()
    for i in range(iters):
        engine.mesh_hop_encrypt_ct(None, 0, 0, 0, 1, 0, i, cap_bytes, k_hdr, k_body, qrng, r127, pad127)
    t_chaff_enc = time.perf_counter() - t0

    t0 = time.perf_counter()
    for _ in range(iters):
        ok, _, _, _, _ = engine.mesh_hop_decrypt_ct(cell_real, 0, 1, 0, 0, cap_bytes, k_hdr, k_body, r127, pad127)
        assert ok
    t_real_dec = time.perf_counter() - t0

    t0 = time.perf_counter()
    for _ in range(iters):
        ok, _, _, _, _ = engine.mesh_hop_decrypt_ct(cell_chaff, 0, 1, 0, 1, cap_bytes, k_hdr, k_body, r127, pad127)
        assert ok
    t_chaff_dec = time.perf_counter() - t0

    wire_bits = (4 + cap_bytes) * 8
    return {
        "lib_path": str(engine.lib_path),
        "cap_bytes": cap_bytes,
        "iters": iters,
        "real_encrypt_us_per_hop": round((t_real_enc / iters) * 1e6, 2),
        "chaff_encrypt_us_per_hop": round((t_chaff_enc / iters) * 1e6, 2),
        "real_decrypt_us_per_hop": round((t_real_dec / iters) * 1e6, 2),
        "chaff_decrypt_us_per_hop": round((t_chaff_dec / iters) * 1e6, 2),
        "real_encrypt_mbps_via_ctypes": round((iters * wire_bits) / t_real_enc / 1e6, 1),
        "chaff_encrypt_mbps_via_ctypes": round((iters * wire_bits) / t_chaff_enc / 1e6, 1),
        "real_decrypt_mbps_via_ctypes": round((iters * wire_bits) / t_real_dec / 1e6, 1),
        "chaff_decrypt_mbps_via_ctypes": round((iters * wire_bits) / t_chaff_dec / 1e6, 1),
    }


async def run_metro_benchmark(n_epochs: int = 40, cap_bytes: int = 4096, epoch_duration_s: float = 0.05) -> dict:
    """
    Run the 5-node heterogeneous metro QKD mesh benchmark (20, 50, 85, 110, 140 km SMF-28):
      - Cadence: 20 epochs/sec (epoch_duration_s = 0.05 s)
      - Cell capacity: 4096 B (32,768 bits payload -> 32,927 bits/epoch deterministic!)
      - Bursty multi-hop workload:
          * 4-hop full-mesh transfer (1 -> 5: 20+50+85+110 km): 1046 B command bundle (22 B tag + 1024 B body)
          * 3-hop bottleneck-crossing transfer (4 -> 2: 110+140+20 km): 128 B telemetry alert
          * 2-hop metro transfers (1 -> 3, 2 -> 4, 3 -> 5): 256 B, 64 B, 512 B payloads
          * 1-hop bottleneck transfer (5 -> 1: 140 km): 32 B heartbeat command
    """
    topo = default_metro_5node_topology(preset=METRO_SNSPD_1GHZ)
    workload = [
        MeshMessageRequest(src=1, dst=5, payload=b"CORE-TO-REGIONAL-4HOP:" + bytes(range(256)) * 4, inject_epoch=0),
        MeshMessageRequest(src=4, dst=2, payload=b"BOTTLENECK-3HOP-ALERT:" + b"X" * 106, inject_epoch=4),
        MeshMessageRequest(src=1, dst=3, payload=b"METRO-HOSPITAL-SYNC:" + b"H" * 236, inject_epoch=8),
        MeshMessageRequest(src=2, dst=4, payload=b"GOV-RELAY-CMD:" + b"G" * 50, inject_epoch=12),
        MeshMessageRequest(src=3, dst=5, payload=b"REGIONAL-BACKUP:" + b"B" * 496, inject_epoch=16),
        MeshMessageRequest(src=5, dst=1, payload=b"HEARTBEAT-140KM-OK:0000000000001", inject_epoch=22),
    ]
    res = await run_live_mesh_session(
        topology=topo,
        messages=workload,
        n_epochs=n_epochs,
        cap_bytes=cap_bytes,
        epoch_duration_s=epoch_duration_s,
        initial_reservoir_seconds=0.25,
        use_c_engine=True,
        require_c_engine=True,
    )
    # Strip raw DeliveredMeshMessage dataclass instances for clean JSON serialization
    delivered_summary = [
        {
            "dst": d.dst,
            "payload_len": len(d.payload),
            "delivered_epoch": d.delivered_epoch,
            "hops_traversed": d.hops_traversed,
        }
        for d in res["delivered"]
    ]
    res["delivered"] = delivered_summary
    return res


def main() -> int:
    parser = argparse.ArgumentParser(description="VerifiedQKD v3 Multi-Hop Mesh & HIL Benchmark")
    parser.add_argument("--epochs", type=int, default=40, help="Number of synchronous opaque mesh epochs")
    parser.add_argument("--cap-bytes", type=int, default=4096, help="Wire cell body capacity in bytes")
    parser.add_argument("--epoch-s", type=float, default=0.05, help="Simulated physical epoch cadence (seconds)")
    parser.add_argument("--kernel-iters", type=int, default=4000, help="Direct C11 ctypes kernel benchmark iterations")
    parser.add_argument("--json-out", type=str, default="", help="Optional path to save JSON benchmark report")
    args = parser.parse_args()

    print("=" * 84)
    print("VerifiedQKD v3 — Multi-Hop Anonymous ElasticMesh-QKD & mTLS ETSI-014 HIL Benchmark")
    print("NOTE: Optical fiber rates are physics-calibrated Lim et al. (PRA 2014) simulations;")
    print("      mTLS X.509 KMEs, TCP sockets, and Lean-generated C11 kernel are LIVE.")
    print("=" * 84)

    # 1. Optical Lim et al. (2014) table
    print("\n[1] Physics-Calibrated Lim et al. (PRA 2014) Finite-Size 3-Intensity Decoy BB84 (SNSPD 1.25 GHz, eps_sec=1e-10):")
    optical_rows = []
    for km in [20.0, 50.0, 85.0, 110.0, 140.0]:
        r = lim2014_decoy_bb84_rate(km, METRO_SNSPD_1GHZ)
        optical_rows.append(
            {
                "fiber_km": km,
                "loss_db": r.channel_loss_db,
                "qber_z": round(r.qber_z, 5),
                "phi_z_upper": round(r.phi_z_upper, 5),
                "rate_kbps": round(r.key_rate_bps / 1e3, 2),
                "finite_key_bits": r.finite_key_bits,
            }
        )
        print(
            f"    {km:5.1f} km | {r.channel_loss_db:4.1f} dB | QBER_Z={r.qber_z:.4f} | "
            f"phi_Z^U={r.phi_z_upper:.4f} | R_QKD={r.key_rate_bps/1e3:9.2f} kbps"
        )

    # 2. Direct Lean-generated C11 hop kernel benchmark
    print(f"\n[2] Direct Lean-Verified C11 Kernel (`libverified_qkd_v3.dylib`, {args.cap_bytes} B cell, ctypes overhead included):")
    kernel_bench = bench_v3_c_hop_kernel(cap_bytes=args.cap_bytes, iters=args.kernel_iters)
    print(
        f"    Real  hop encrypt: {kernel_bench['real_encrypt_us_per_hop']:6.2f} us/hop ({kernel_bench['real_encrypt_mbps_via_ctypes']:7.1f} Mbps) | "
        f"decrypt: {kernel_bench['real_decrypt_us_per_hop']:6.2f} us/hop ({kernel_bench['real_decrypt_mbps_via_ctypes']:7.1f} Mbps)"
    )
    print(
        f"    Chaff hop encrypt: {kernel_bench['chaff_encrypt_us_per_hop']:6.2f} us/hop ({kernel_bench['chaff_encrypt_mbps_via_ctypes']:7.1f} Mbps) | "
        f"decrypt: {kernel_bench['chaff_decrypt_us_per_hop']:6.2f} us/hop ({kernel_bench['chaff_decrypt_mbps_via_ctypes']:7.1f} Mbps)"
    )

    # 3. Live 5-node TCP + mTLS ETSI-014 metro mesh session
    print(f"\n[3] Live 5-Node Metro QKD Mesh ({args.epochs} epochs @ {1.0/args.epoch_s:.0f} Hz, {args.cap_bytes} B cells):")
    mesh_res = asyncio.run(
        run_metro_benchmark(n_epochs=args.epochs, cap_bytes=args.cap_bytes, epoch_duration_s=args.epoch_s)
    )
    print(f"    Backend             : {mesh_res['backend']}")
    print(f"    Wall-clock runtime  : {mesh_res['wall_clock_seconds']} s")
    print(f"    Multi-hop delivery  : {mesh_res['messages_delivered']} / {mesh_res['messages_sent']} lossless (constant wire cell = {mesh_res['constant_wire_frame_bytes']} B)")
    print(f"    Total QKD key burned: ElasticMesh = {mesh_res['total_elastic_qkd_bits']:,} bits vs Deterministic = {mesh_res['total_deterministic_qkd_bits']:,} bits")
    print(f"    Mesh key reduction  : {mesh_res['mesh_key_reduction_x']}x ({mesh_res['mesh_key_savings_pct']}% saved!)")
    print(f"    Starvation epochs   : ElasticMesh = {mesh_res['total_elastic_starvation_epochs']} vs Deterministic = {mesh_res['total_deterministic_starvation_epochs']}")
    print()
    print(f"    {'Edge':<6} {'Span':>7} {'R_QKD':>11} {'Real/Chaff':>11} {'Elastic b':>11} {'Determ b':>11} {'Saved':>8} {'El.Starv':>9} {'Det.Starv':>10}")
    print("    " + "-" * 90)
    for e in mesh_res["edges"]:
        rc = f"{e['real_cells_sent']}/{e['chaff_cells_sent']}"
        print(
            f"    E{e['edge_id']}({e['src']}->{e['dst']}) {e['fiber_km']:5.0f}km "
            f"{e['lim_qkd_rate_kbps']:8.2f}kb/s {rc:>11} "
            f"{e['elastic_qkd_bits']:11,} {e['deterministic_qkd_bits']:11,} "
            f"{e['key_savings_pct']:7.2f}% {e['elastic_starvation_epochs']:9d} {e['deterministic_starvation_epochs']:10d}"
        )

    full_report = {
        "optical_lim2014_model": optical_rows,
        "c11_v3_kernel_bench": kernel_bench,
        "live_5node_metro_mesh": mesh_res,
    }
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(full_report, indent=2))
        print(f"\nSaved JSON report to {args.json_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
