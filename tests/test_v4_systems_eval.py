"""
Comprehensive Systems Baselines & Realistic Workload Evaluation Test Suite for VerifiedQKD v4.

Verifies:
  1. Live execution of compiled C11 + OpenSSL 3 benchmark binary `./c_engine/bench_baselines`
     (exit 0, valid JSON, all cryptographic self-checks & PQ-hybrid 0-extra-QKD-bit check pass,
     Lean-emitted M127 MAC beats OpenSSL Poly1305 and is competitive with hardware AES-256-GMAC,
     Lean-emitted mesh hop AEAD beats OpenSSL ChaCha20-Poly1305, PQ-hybrid achieves multi-Gbps).
  2. Existence, schema integrity, and scientific invariants of `twitter/v4_paper_eval.json`
     across all required sections:
       - `metadata` (explicit separation of live vs physics-calibrated simulation components)
       - `baselines`
       - `multi_app_trace` (Experiment A: 100% lossless bit-exact delivery across 4 traffic classes,
         0 elastic starvation vs >0 deterministic starvation, latency percentiles & uptime %)
       - `duty_cycle_sweep` (Experiment B: 5%/15%/30%/50% sweep + 140 km bottleneck overload stress
         triggering graceful elastic-chaff backpressure with 100% lossless delivery and 0 elastic starvation)
       - `hop_scaling_and_latency` (Experiment C: 1, 2, 4, 6, 8 hop chains 100% lossless +
         exact 4-component 4 KB latency breakdown including amortized 16 KB mTLS slab)
       - `lim_presets` (Experiment D: all 3 Lim et al. PRA 2014 presets across 20..140 km
         matching live `lim2014_decoy_bb84_rate` computation)
       - `arm64_disasm_table` (Experiment E: exact 12 ARM64 symbols in `libverified_qkd_v3.dylib`,
         0 branches/0 divs in all 8 generated kernels, <=4 public-loop branches/0 divs in all 4 wrappers)
"""

from __future__ import annotations

import json
import platform
import subprocess
from pathlib import Path

import pytest

from verified_qkd.optical_trace import PRESETS, lim2014_decoy_bb84_rate

REPO_ROOT = Path(__file__).resolve().parents[1]
BENCH_BASELINES_BIN = REPO_ROOT / "c_engine" / "bench_baselines"
EVAL_JSON_PATH = REPO_ROOT / "twitter" / "v4_paper_eval.json"
V3_DYLIB = REPO_ROOT / "c_engine" / "libverified_qkd_v3.dylib"


@pytest.fixture(scope="module")
def eval_report() -> dict:
    assert EVAL_JSON_PATH.exists(), (
        f"Missing {EVAL_JSON_PATH}. Run `PYTHONPATH=python python3 scripts/bench_paper_eval.py` first."
    )
    return json.loads(EVAL_JSON_PATH.read_text(encoding="utf-8"))


def test_bench_baselines_binary_live_execution():
    """Executing `./c_engine/bench_baselines` live exits 0, verifies all primitives, and hits expected perf."""
    assert BENCH_BASELINES_BIN.exists(), f"Missing compiled binary {BENCH_BASELINES_BIN}"
    proc = subprocess.run(
        [str(BENCH_BASELINES_BIN)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert proc.returncode == 0, f"bench_baselines failed (rc={proc.returncode}): {proc.stderr}"

    data = json.loads(proc.stdout)
    assert data["all_primitives_verified"] is True
    assert "OpenSSL 3" in data["openssl_version"]

    rt4k = data["c11_4kb_roundtrip_latency_us"]
    assert rt4k["samples"] >= 100
    assert 0.1 < rt4k["median_us"] < 50.0
    assert rt4k["mean_us"] > 0.0
    assert rt4k["sink_guard"] == 0

    rows = data["results"]
    assert [r["payload_bytes"] for r in rows] == [64, 512, 4096, 16384, 65536]

    for r in rows:
        assert r["all_checks_passed"] is True
        assert r["pq_hybrid_extra_qkd_bits_chaff"] == 0
        assert r["sink_guard"] == 0
        # All throughput numbers must be strictly positive
        for key in (
            "lean_v3_m127_mesh_aad_mac_gbps",
            "handwritten_v2_m127_aad_mac_gbps",
            "openssl_poly1305_mac_gbps",
            "openssl_aes256_gmac_gbps",
            "lean_v3_mesh_hop_encrypt_auth_gbps",
            "lean_v3_mesh_hop_roundtrip_gbps",
            "handwritten_v2_elastic_encrypt_auth_gbps",
            "openssl_aes256_gcm_encrypt_auth_gbps",
            "openssl_chacha20_poly1305_encrypt_auth_gbps",
            "openssl_chacha20_stream_gbps",
            "pq_hybrid_encrypt_auth_gbps",
            "pq_hybrid_roundtrip_gbps",
        ):
            assert r[key] > 0.0, f"Non-positive {key} at {r['payload_bytes']} B"

    row4k = next(r for r in rows if r["payload_bytes"] == 4096)
    # On Apple Silicon, Lean-emitted M127 MAC is competitive with / beats OpenSSL Poly1305 & AES-GMAC
    assert row4k["lean_v3_m127_mesh_aad_mac_gbps"] >= 0.85 * row4k["openssl_poly1305_mac_gbps"]
    assert row4k["lean_v3_m127_mesh_aad_mac_gbps"] >= 0.75 * row4k["openssl_aes256_gmac_gbps"]
    # Lean-emitted v3 mesh hop encrypt+auth outperforms OpenSSL ChaCha20-Poly1305 at 4 KB
    assert row4k["lean_v3_mesh_hop_encrypt_auth_gbps"] > row4k["openssl_chacha20_poly1305_encrypt_auth_gbps"]
    # PQ-Hybrid dual-fallback overlay achieves multi-Gbps at 4 KB while burning 0 extra QKD bits
    assert row4k["pq_hybrid_encrypt_auth_gbps"] > 5.0


def test_eval_json_has_all_required_sections_and_honest_metadata(eval_report: dict):
    required_top = {
        "metadata",
        "baselines",
        "multi_app_trace",
        "duty_cycle_sweep",
        "hop_scaling_and_latency",
        "lim_presets",
        "arm64_disasm_table",
    }
    assert required_top.issubset(eval_report.keys())

    meta = eval_report["metadata"]
    assert meta["schema_version"] == "v4.0"
    assert len(meta["live_measured_components"]) >= 4
    assert len(meta["physics_calibrated_simulation_components"]) >= 1
    assert any("Lim et al." in s for s in meta["physics_calibrated_simulation_components"])
    assert eval_report["baselines"]["all_primitives_verified"] is True


def test_experiment_a_multi_app_trace_lossless_and_zero_elastic_starvation(eval_report: dict):
    ma = eval_report["multi_app_trace"]
    assert ma["is_simulated_optical_model"] is True
    assert ma["nodes"] == 5 and ma["directed_edges"] == 5
    assert ma["n_epochs"] == 120
    assert ma["cap_bytes"] == 4096
    assert ma["epoch_duration_s"] == pytest.approx(0.05)
    assert ma["all_wire_frames_constant_size"] is True

    # 100% lossless bit-exact delivery across all 4 application classes
    assert ma["messages_sent"] >= 60
    assert ma["messages_delivered"] == ma["messages_sent"]
    assert ma["delivery_ratio_pct"] == 100.0
    assert ma["all_payloads_bit_exact"] is True
    assert ma["total_auth_failures_rejected"] == 0

    # Zero elastic starvation vs heavy deterministic starvation
    assert ma["total_elastic_starvation_epochs"] == 0
    assert ma["total_deterministic_starvation_epochs"] > 100
    assert ma["elastic_key_buffer_uptime_pct"] == 100.0
    assert ma["deterministic_key_buffer_uptime_pct"] < 80.0
    assert ma["mesh_key_reduction_x"] > 10.0
    assert ma["mesh_key_savings_pct"] > 90.0

    # Latency percentiles present and sane
    for field in ("e2e_latency_epochs", "e2e_latency_ms", "queuing_delay_epochs", "queuing_delay_ms"):
        dist = ma[field]
        assert dist["n"] == ma["messages_delivered"]
        assert dist["min"] <= dist["p50"] <= dist["p95"] <= dist["p99"] <= dist["max"]

    # All 4 realistic traffic classes delivered 100%
    classes = ma["per_app_class"]
    assert set(classes.keys()) == {"voip", "scada", "tls_rpc", "dash_video"}
    assert classes["voip"]["payload_bytes_min"] == 160
    assert classes["scada"]["payload_bytes_min"] == 64
    assert classes["scada"]["crosses_140km_e5_count"] == classes["scada"]["messages_sent"]
    assert classes["tls_rpc"]["hops_min"] >= 3
    assert classes["dash_video"]["payload_bytes_max"] == 4096
    for cname, rec in classes.items():
        assert rec["messages_sent"] > 0, f"Empty class {cname}"
        assert rec["messages_delivered"] == rec["messages_sent"]
        assert rec["delivery_ratio_pct"] == 100.0

    assert len(ma["edges"]) == 5
    e5 = next(e for e in ma["edges"] if e["edge_id"] == 5)
    assert e5["fiber_km"] == 140.0
    assert e5["elastic_starvation_epochs"] == 0
    assert e5["deterministic_starvation_epochs"] > 100


def test_experiment_b_duty_cycle_sweep_and_140km_overload_stress(eval_report: dict):
    dc = eval_report["duty_cycle_sweep"]
    sweep = dc["sweep"]
    assert [row["target_duty_cycle_pct"] for row in sweep] == [5, 15, 30, 50]

    # Key reduction monotonically decreases as active duty cycle rises; 0 elastic starvation throughout
    prev_red = float("inf")
    for row in sweep:
        assert row["achieved_duty_cycle_pct"] == pytest.approx(row["target_duty_cycle_pct"], abs=1.0)
        assert row["messages_delivered"] == row["messages_sent"]
        assert row["delivery_ratio_pct"] == 100.0
        assert row["all_payloads_bit_exact"] is True
        assert row["total_elastic_starvation_epochs"] == 0
        assert row["total_deterministic_starvation_epochs"] > 0
        assert row["elastic_key_buffer_uptime_pct"] == 100.0
        assert row["mesh_key_reduction_x"] < prev_red
        assert row["mesh_key_reduction_x"] > 10.0
        prev_red = row["mesh_key_reduction_x"]

    # 140 km bottleneck overload stress test: graceful elastic-chaff backpressure + 100% lossless delivery
    ovl = dc["bottleneck_140km_overload_stress"]
    assert ovl["e5_overload_factor_x"] > 3.0
    assert ovl["e5_reservoir_backpressure_events"] > 0
    assert ovl["messages_delivered"] == ovl["messages_sent"]
    assert ovl["delivery_ratio_pct"] == 100.0
    assert ovl["all_payloads_bit_exact"] is True
    assert ovl["e5_elastic_starvation_epochs"] == 0
    assert ovl["total_elastic_starvation_epochs"] == 0
    assert ovl["e5_deterministic_starvation_epochs"] > 40
    assert ovl["mesh_key_savings_pct"] > 95.0


def test_experiment_c_hop_scaling_1_to_8_and_latency_breakdown(eval_report: dict):
    hc = eval_report["hop_scaling_and_latency"]
    rows = hc["hop_scaling"]
    assert [r["hops"] for r in rows] == [1, 2, 4, 6, 8]

    for r in rows:
        assert r["nodes"] == r["hops"] + 1
        assert r["directed_edges"] == r["hops"]
        assert r["messages_sent"] > 0
        assert r["messages_delivered"] == r["messages_sent"]
        assert r["delivery_ratio_pct"] == 100.0
        assert r["all_payloads_bit_exact"] is True
        assert r["max_hops_traversed"] == r["hops"]
        assert r["mean_e2e_epochs"] == pytest.approx(float(r["hops"]), abs=0.01)
        assert r["total_elastic_starvation_epochs"] == 0
        assert r["all_wire_frames_constant_size"] is True
        assert r["wall_clock_seconds"] > 0.0

    # Verify all 4 latency breakdown components are present, positive, and ordered sensibly
    lb = hc["latency_breakdown_4kb_us"]
    c1 = lb["component_1_direct_c11_v3_roundtrip"]
    c2 = lb["component_2_python_ctypes_ffi_roundtrip"]
    c3 = lb["component_3_live_asyncio_tcp_4kb_cell"]
    c4 = lb["component_4_live_mtls_etsi014_ecdsa_p256"]

    assert 0.1 < c1["median_us"] < 20.0
    assert c2["median_us"] > c1["median_us"]
    assert c3["persistent_connection_us"]["p50"] > 0.0
    assert c3["per_epoch_new_connection_us"]["p50"] > c2["median_us"]
    assert c4["unamortized_4kb_enc_plus_dec_us"]["p50"] > c3["per_epoch_new_connection_us"]["p50"]
    assert c4["amortized_16kb_slab_per_4kb_real_slot_us"]["median_us"] < c4["unamortized_4kb_enc_plus_dec_us"]["p50"]
    assert c4["amortized_16kb_slab_per_128b_chaff_slot_us"]["median_us"] < 20.0


def test_experiment_d_all_three_lim_presets_match_live_physics_model(eval_report: dict):
    lp = eval_report["lim_presets"]
    assert lp["is_simulated_physics_model"] is True
    assert lp["distances_km"] == [20.0, 50.0, 85.0, 110.0, 140.0]
    assert set(lp["presets"].keys()) == {"metro_snspd_1p25ghz", "metro_ingaas_1ghz", "clavis_lab_100mhz"}

    for pname, pdata in lp["presets"].items():
        preset_obj = PRESETS[pname]
        params = pdata["parameters"]
        assert params["name"] == preset_obj.name
        assert params["rep_rate_hz"] == preset_obj.rep_rate_hz
        assert params["eps_sec"] == preset_obj.eps_sec
        assert params["eps_cor"] == preset_obj.eps_cor

        sweep = pdata["distance_sweep"]
        assert len(sweep) == 5
        for row in sweep:
            live = lim2014_decoy_bb84_rate(row["fiber_km"], preset=preset_obj)
            assert row["rate_kbps"] == pytest.approx(round(live.key_rate_bps / 1e3, 2), abs=0.01)
            assert row["finite_key_bits"] == live.finite_key_bits
            assert row["is_simulated_physics_model"] is True


def test_experiment_e_arm64_disassembly_table_matches_live_dylib(eval_report: dict):
    tbl = eval_report["arm64_disasm_table"]
    assert tbl["total_symbols_audited"] == 12
    assert tbl["generated_kernels_count"] == 8
    assert tbl["ct_framing_wrappers_count"] == 4
    assert tbl["total_generated_kernel_branches"] == 0
    assert tbl["total_indirect_branches"] == 0
    assert tbl["total_divisions"] == 0
    assert tbl["all_passed"] is True

    expected_kernels = {
        "_qkd_v3_ct_cond_sub_m127",
        "_qkd_v3_m127_add",
        "_qkd_v3_m127_mul",
        "_qkd_v3_m127_fma",
        "_qkd_v3_m61_fma",
        "_qkd_v3_mesh_header_mask_ct",
        "_qkd_v3_mesh_header_unmask_ct",
        "_qkd_v3_elastic_byte_select_ct",
    }
    expected_wrappers = {
        "_qkd_v3_elastic_encrypt_ct",
        "_qkd_v3_elastic_decrypt_ct",
        "_qkd_v3_mesh_hop_encrypt_ct",
        "_qkd_v3_mesh_hop_decrypt_ct",
    }

    syms = tbl["symbols"]
    assert len(syms) == 12
    found_kernels = {s["symbol"] for s in syms if s["category"] == "generated_kernel"}
    found_wrappers = {s["symbol"] for s in syms if s["category"] == "ct_framing_wrapper"}
    assert found_kernels == expected_kernels
    assert found_wrappers == expected_wrappers

    for s in syms:
        assert s["instruction_count"] > 0
        assert s["indirect_branch_count"] == 0
        assert s["division_count"] == 0
        assert s["passed"] is True
        if s["category"] == "generated_kernel":
            assert s["conditional_branch_count"] == 0
        else:
            assert s["conditional_branch_count"] <= 4

    if platform.system() == "Darwin" and platform.machine() == "arm64":
        assert V3_DYLIB.exists()
        for h in tbl.get("outlined_helpers", []):
            assert h["passed"] is True
            assert h["conditional_branch_count"] <= 4
            assert h["indirect_branch_count"] == 0
            assert h["division_count"] == 0
