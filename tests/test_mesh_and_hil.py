"""
Comprehensive Test Suite for VerifiedQKD v3:
  - Physics-calibrated Lim et al. (PRA 2014) 3-intensity decoy-state optical trace
  - Production mTLS ETSI GS QKD 014 v1.1.1 & ETSI GS QKD 004 QoS Hardware-in-the-Loop (HIL)
  - Bit-for-bit verification of Lean-generated C11 kernel (`c_engine/libverified_qkd_v3.dylib`)
  - Live 5-node asyncio TCP + mTLS ElasticMesh-QKD delivery, active-attack rejection, & bottleneck survival
"""

from __future__ import annotations

import asyncio
import secrets
import ssl
import struct
import urllib.error
from pathlib import Path

import pytest

from verified_qkd.etsi_hil import (
    ETSI004QoS,
    ETSI004SessionManager,
    ETSIBadRequestError,
    ETSIForbiddenError,
    ETSIKeyExhaustedError,
    HILKeyStore,
    MTLSETSIKMEClient,
    MTLSETSIKMEServer,
    build_hil_argparser,
    generate_ephemeral_mtls_pki,
)
from verified_qkd.mesh import (
    MAX_MESH_CAP_BYTES,
    MeshHopCell,
    MeshMessageRequest,
    VerifiedV3CEngine,
    decode_mesh_header32,
    default_metro_5node_topology,
    encode_mesh_header32,
    horner_m127_mesh_aad_py,
    mesh_hop_decrypt_py,
    mesh_hop_encrypt_py,
    run_live_mesh_session,
)
from verified_qkd.optical_trace import (
    CLAVIS_LAB_100MHZ,
    METRO_INGAAS_1GHZ,
    METRO_SNSPD_1GHZ,
    DecoyHardwarePreset,
    KeyReservoirState,
    lim2014_decoy_bb84_rate,
    sweep_distance_curve,
)


# =============================================================================
# 1. Physics-Calibrated Lim et al. (PRA 2014) Decoy-State Optical Model Tests
# =============================================================================


def test_lim2014_monotonic_distance_and_cutoff() -> None:
    distances = [0.0, 20.0, 50.0, 85.0, 110.0, 140.0, 180.0]
    results = sweep_distance_curve(distances, preset=METRO_SNSPD_1GHZ)

    for r in results:
        assert r.is_simulated_physics_model is True
        assert 0.0 <= r.qber_z <= 0.5
        assert 0.0 <= r.phi_z_upper <= 0.5
        assert r.key_rate_bps >= 0.0

    # Strict monotonic decrease while positive
    for earlier, later in zip(results[:-1], results[1:]):
        assert earlier.key_rate_bps >= later.key_rate_bps

    # 140 km SNSPD metro span must produce usable finite-size key (> 10 kbps), 180 km hits dark-count cutoff
    r140 = results[5]
    r180 = results[6]
    assert r140.key_rate_bps > 10_000.0
    assert r140.finite_key_bits > 0
    assert r180.key_rate_bps == 0.0


def test_lim2014_presets_and_validation() -> None:
    r_snspd = lim2014_decoy_bb84_rate(50.0, METRO_SNSPD_1GHZ)
    r_ingaas = lim2014_decoy_bb84_rate(50.0, METRO_INGAAS_1GHZ)
    r_lab = lim2014_decoy_bb84_rate(20.0, CLAVIS_LAB_100MHZ)
    assert r_snspd.key_rate_bps > r_ingaas.key_rate_bps > 0.0
    assert r_lab.key_rate_bps > 0.0

    bad_preset = DecoyHardwarePreset(
        name="bad",
        description="invalid decoy ordering",
        rep_rate_hz=1e9,
        fiber_db_per_km=0.2,
        internal_loss_db=2.0,
        detector_eff=0.5,
        dark_count_prob=1e-7,
        e_mis=0.01,
        mu1=0.10,
        mu2=0.12,
        mu3=0.01,
    )
    with pytest.raises(ValueError):
        lim2014_decoy_bb84_rate(20.0, bad_preset)


def test_key_reservoir_mint_overflow_and_starvation() -> None:
    res = KeyReservoirState(edge_id=5, key_rate_bps=25_000.0, capacity_bits=10_000.0, available_bits=8_000.0)
    res.tick_mint(0.2)  # +5,000 bits -> hits 10,000 cap, 3,000 overflow zeroized
    assert res.available_bits == pytest.approx(10_000.0)
    assert res.total_overflow_zeroized_bits == pytest.approx(3_000.0)
    assert res.try_consume(6_000) is True
    assert res.try_consume(6_000) is False
    assert res.starvation_epochs == 1


# =============================================================================
# 2. Mutual-TLS ETSI GS QKD 014 v1.1.1 & ETSI GS QKD 004 HIL Tests
# =============================================================================


def test_mtls_etsi014_auth_rogue_rejection_acl_503_and_zeroization(tmp_path: Path) -> None:
    pki = generate_ephemeral_mtls_pki(tmp_path / "pki", ["SAE-ALICE", "SAE-BOB", "SAE-INTRUDER"])
    a_store = HILKeyStore("KME-ALICE", "KME-BOB", "SAE-ALICE", "SAE-BOB", key_size_bits=256)
    b_store = HILKeyStore("KME-BOB", "KME-ALICE", "SAE-BOB", "SAE-ALICE", key_size_bits=256)
    a_store.ingest_bytes(secrets.token_bytes(64))  # exactly 2 x 256-bit keys

    a_srv = MTLSETSIKMEServer(a_store, pki.ca_cert, pki.server_cert, pki.server_key, peer_store=b_store)
    b_srv = MTLSETSIKMEServer(b_store, pki.ca_cert, pki.server_cert, pki.server_key)
    a_srv.start()
    b_srv.start()

    try:
        alice = MTLSETSIKMEClient(a_srv.base_url, pki.ca_cert, *pki.client_certs["SAE-ALICE"])
        bob = MTLSETSIKMEClient(b_srv.base_url, pki.ca_cert, *pki.client_certs["SAE-BOB"])

        # 1. Valid mTLS status succeeds
        st = alice.get_status("SAE-BOB")
        assert st["stored_key_count"] == 2
        assert st["source_KME_ID"] == "KME-ALICE"

        # 2. Untrusted rogue client cert MUST be rejected at TLS handshake
        rogue = MTLSETSIKMEClient(a_srv.base_url, pki.ca_cert, pki.rogue_cert, pki.rogue_key)
        with pytest.raises((ssl.SSLError, urllib.error.URLError, OSError)):
            rogue.get_status("SAE-BOB")

        # 3. Server stays completely healthy after rogue rejection (and logs rejection)!
        assert alice.get_status("SAE-BOB")["stored_key_count"] == 2
        assert a_srv.tls_handshake_rejections >= 1

        # 4. Trusted CA cert with wrong SAE CN -> HTTP 403 Forbidden
        intruder = MTLSETSIKMEClient(a_srv.base_url, pki.ca_cert, *pki.client_certs["SAE-INTRUDER"])
        with pytest.raises(ETSIForbiddenError) as exc_403:
            intruder.get_status("SAE-BOB")
        assert exc_403.value.status_code == 403

        # 5. Wrong slave SAE ID path -> HTTP 403 Forbidden
        with pytest.raises(ETSIForbiddenError):
            alice.get_status("SAE-UNKNOWN")

        # 6. Invalid key size (not multiple of 8) -> HTTP 400 Bad Request
        with pytest.raises(ETSIBadRequestError) as exc_400:
            alice.get_enc_keys("SAE-BOB", number=1, size=255)
        assert exc_400.value.status_code == 400

        # 7. Fetch key #1 + paired dec_keys + verify strict single-use zeroization
        kid1, k1_a = alice.get_enc_keys("SAE-BOB", number=1, size=256)[0]
        _, k1_b = bob.get_dec_keys("SAE-ALICE", [kid1])[0]
        assert k1_a == k1_b and len(k1_a) == 32

        with pytest.raises(ETSIBadRequestError):
            bob.get_dec_keys("SAE-ALICE", [kid1])  # already zeroized!

        # 8. Drain remaining key #2, then trigger strict HTTP 503 exhaustion & backpressure
        alice.get_enc_keys("SAE-BOB", number=1, size=256)
        with pytest.raises(ETSIKeyExhaustedError) as exc_503:
            alice.get_enc_keys("SAE-BOB", number=1, size=256)
        assert exc_503.value.status_code == 503

        ok_bp, keys_bp = alice.try_get_enc_keys_with_backpressure("SAE-BOB", number=1, size=256)
        assert ok_bp is False and keys_bp is None
        assert alice.backpressure_503_events >= 2
    finally:
        a_srv.stop()
        b_srv.stop()


def test_etsi004_qos_lifecycle_over_mtls(tmp_path: Path) -> None:
    pki = generate_ephemeral_mtls_pki(tmp_path / "pki004", ["SAE-A", "SAE-B"])
    a_store = HILKeyStore("KME-A", "KME-B", "SAE-A", "SAE-B", key_size_bits=256)
    b_store = HILKeyStore("KME-B", "KME-A", "SAE-B", "SAE-A", key_size_bits=256)
    a_store.ingest_bytes(secrets.token_bytes(32))  # 1 chunk of 32 bytes

    a_srv = MTLSETSIKMEServer(a_store, pki.ca_cert, pki.server_cert, pki.server_key, peer_store=b_store)
    b_srv = MTLSETSIKMEServer(b_store, pki.ca_cert, pki.server_cert, pki.server_key)
    a_srv.start()
    b_srv.start()

    try:
        a_cli = MTLSETSIKMEClient(a_srv.base_url, pki.ca_cert, *pki.client_certs["SAE-A"])
        b_cli = MTLSETSIKMEClient(b_srv.base_url, pki.ca_cert, *pki.client_certs["SAE-B"])
        mgr_a = ETSI004SessionManager(a_cli)
        mgr_b = ETSI004SessionManager(b_cli)

        qos = ETSI004QoS(key_chunk_size_bytes=32, max_bps=100_000, min_bps=1_000)
        ksid = mgr_a.open_connect("SAE-A", "SAE-B", qos=qos, role="master")
        mgr_b.open_connect("SAE-A", "SAE-B", qos=qos, ksid=ksid, role="slave")

        c_a = mgr_a.get_key(ksid)
        assert c_a.status == "OK" and len(c_a.key_bytes) == 32
        c_b = mgr_b.get_key(ksid, key_id=c_a.key_id)
        assert c_b.status == "OK" and c_b.key_bytes == c_a.key_bytes

        # Next get_key hits 503 -> clean elastic backpressure status
        c_bp = mgr_a.get_key(ksid, allow_backpressure=True)
        assert c_bp.status == "BACKPRESSURE_503" and c_bp.key_bytes == b""

        mgr_a.close(ksid)
        mgr_b.close(ksid)
        with pytest.raises(KeyError):
            mgr_a.get_key(ksid)
    finally:
        a_srv.stop()
        b_srv.stop()


def test_hil_cli_argparser_external_hardware_mode() -> None:
    parser = build_hil_argparser()
    args = parser.parse_args(
        [
            "--kme-url",
            "https://kme.lab.example:8443",
            "--ca-cert",
            "/etc/qkd/ca.pem",
            "--client-cert",
            "/etc/qkd/sae.pem",
            "--client-key",
            "/etc/qkd/sae.key",
            "--slave-sae-id",
            "SAE-BOB",
            "--fetch-bits",
            "256",
        ]
    )
    assert args.kme_url == "https://kme.lab.example:8443"
    assert args.slave_sae_id == "SAE-BOB"
    assert args.fetch_bits == 256


# =============================================================================
# 3. Lean-Generated C11 v3 Kernel ABI & Active-Attack Unit Verification
# =============================================================================


def test_mesh_header32_roundtrip() -> None:
    cases = [
        (0, 0, 0, 0),
        (1, 0, 1, 0),
        (1, 5, 4, 1024),
        (1, 127, 15, MAX_MESH_CAP_BYTES),
        (1, 42, 7, 65536),
    ]
    for is_real, nh, ttl, mlen in cases:
        hdr = encode_mesh_header32(is_real, nh, ttl, mlen)
        assert 0 <= hdr < (1 << 32)
        assert decode_mesh_header32(hdr) == (is_real, nh, ttl, mlen)


def test_v3_c_dylib_bit_exact_vs_python_and_active_rejections() -> None:
    engine = VerifiedV3CEngine()
    cap_bytes = 512
    k_hdr = secrets.token_bytes(4)
    k_body = secrets.token_bytes(cap_bytes)
    qrng = secrets.token_bytes(4 + cap_bytes)
    r127 = (int.from_bytes(secrets.token_bytes(16), "little") & ((1 << 127) - 1)) % ((1 << 127) - 1)
    pad127 = (int.from_bytes(secrets.token_bytes(16), "little") & ((1 << 127) - 1)) % ((1 << 127) - 1)

    # 1. M127 Mesh-AAD MAC exact match across diverse byte lengths (0..100 + 516)
    for blen in [0, 1, 14, 15, 16, 59, 60, 61, 120, 516]:
        data = secrets.token_bytes(blen)
        c_tag = engine.horner4_m127_mesh_aad_bytes120(17, 5, 3, 999, data, r127, pad127)
        py_tag = horner_m127_mesh_aad_py(17, 5, 3, 999, data, r127, pad127)
        assert c_tag == py_tag

    # 2. Chaff + Real messages (including 0-byte, trailing zeros, and full cap_bytes)
    test_payloads = [
        (None, 0, 0),
        (b"", 0, 1),
        (b"\x00\x00\x00\x00", 5, 3),
        (b"VerifiedQKD-v3-MultiHop!", 127, 15),
        (secrets.token_bytes(cap_bytes), 3, 2),
    ]
    for idx, (msg, nh, ttl) in enumerate(test_payloads):
        c_cell = engine.mesh_hop_encrypt_ct(msg, nh, ttl, 7, 4, 2, idx, cap_bytes, k_hdr, k_body, qrng, r127, pad127)
        p_cell = mesh_hop_encrypt_py(msg, nh, ttl, 7, 4, 2, idx, cap_bytes, k_hdr, k_body, qrng, r127, pad127)

        assert c_cell.wire_bytes == p_cell.wire_bytes
        assert c_cell.tag127 == p_cell.tag127
        assert c_cell.qkd_enc_bits_consumed == p_cell.qkd_enc_bits_consumed
        assert len(c_cell.wire_bytes) == 4 + cap_bytes

        if msg is None:
            assert c_cell.qkd_enc_bits_consumed == 1
        else:
            assert c_cell.qkd_enc_bits_consumed == 32 + 8 * len(msg)

        # Honest decrypt matches identically
        ok_c, m_c, nh_c, ttl_c, cons_c = engine.mesh_hop_decrypt_ct(
            c_cell, 7, 4, 2, idx, cap_bytes, k_hdr, k_body, r127, pad127
        )
        ok_p, m_p, nh_p, ttl_p, cons_p = mesh_hop_decrypt_py(
            p_cell, 7, 4, 2, idx, cap_bytes, k_hdr, k_body, r127, pad127
        )
        assert (ok_c, m_c, nh_c, ttl_c, cons_c) == (ok_p, m_p, nh_p, ttl_p, cons_p)
        assert ok_c is True and m_c == msg and cons_c == c_cell.qkd_enc_bits_consumed

    # 3. Active attacks directly against `libverified_qkd_v3.dylib`
    valid_cell = engine.mesh_hop_encrypt_ct(
        b"TOP-SECRET-HOP", 5, 4, 10, 2, 1, 42, cap_bytes, k_hdr, k_body, qrng, r127, pad127
    )
    # Cross-edge swap (edge_id 2 -> 3)
    assert engine.mesh_hop_decrypt_ct(valid_cell, 10, 3, 1, 42, cap_bytes, k_hdr, k_body, r127, pad127)[0] is False
    # Cross-hop phase swap (hop_idx 1 -> 2)
    assert engine.mesh_hop_decrypt_ct(valid_cell, 10, 2, 2, 42, cap_bytes, k_hdr, k_body, r127, pad127)[0] is False
    # Replay (slot_seq 42 -> 43)
    assert engine.mesh_hop_decrypt_ct(valid_cell, 10, 2, 1, 43, cap_bytes, k_hdr, k_body, r127, pad127)[0] is False
    # Cross-epoch splice (epoch_id 10 -> 11)
    assert engine.mesh_hop_decrypt_ct(valid_cell, 11, 2, 1, 42, cap_bytes, k_hdr, k_body, r127, pad127)[0] is False
    # 1-bit wire tamper
    tampered_wire = bytes([valid_cell.wire_bytes[0] ^ 0x01]) + valid_cell.wire_bytes[1:]
    tampered_cell = MeshHopCell(10, 2, 1, 42, tampered_wire, valid_cell.tag127, 0)
    ok_t, m_t, nh_t, ttl_t, cons_t = engine.mesh_hop_decrypt_ct(
        tampered_cell, 10, 2, 1, 42, cap_bytes, k_hdr, k_body, r127, pad127
    )
    assert (ok_t, m_t, nh_t, ttl_t, cons_t) == (False, None, 0, 0, 0)


# =============================================================================
# 4. Live 5-Node Asyncio TCP + mTLS ElasticMesh-QKD End-to-End Tests
# =============================================================================


def test_live_5node_tcp_mesh_delivery_and_bottleneck_survival_with_v3_dylib() -> None:
    msgs = [
        MeshMessageRequest(src=1, dst=5, payload=b"4HOP-METRO-BUNDLE:" + bytes(range(128)), inject_epoch=0),
        MeshMessageRequest(src=4, dst=2, payload=b"3HOP-140KM-BOTTLENECK-CMD", inject_epoch=2),
        MeshMessageRequest(src=2, dst=4, payload=b"2HOP-HOSPITAL-GOV", inject_epoch=5),
        MeshMessageRequest(src=5, dst=1, payload=b"1HOP-140KM-PING", inject_epoch=9),
    ]
    res = asyncio.run(
        run_live_mesh_session(
            topology=default_metro_5node_topology(),
            messages=msgs,
            n_epochs=24,
            cap_bytes=4096,
            epoch_duration_s=0.05,  # 20 Hz -> deterministic demands 658 kbps, starving 110 km & 140 km!
            use_c_engine=True,
            require_c_engine=True,
        )
    )

    assert "libverified_qkd_v3" in res["backend"]
    assert res["all_wire_frames_constant_size"] is True
    assert res["constant_wire_frame_bytes"] == 4 + 4096 + 16
    assert res["messages_delivered"] == len(msgs)
    assert res["total_auth_failures_rejected"] == 0

    delivered_by_dst_payload = {(d.dst, d.payload): d.hops_traversed for d in res["delivered"]}
    assert delivered_by_dst_payload[(5, msgs[0].payload)] == 4
    assert delivered_by_dst_payload[(2, msgs[1].payload)] == 3
    assert delivered_by_dst_payload[(4, msgs[2].payload)] == 2
    assert delivered_by_dst_payload[(1, msgs[3].payload)] == 1

    # Bottleneck survival separation: ElasticMesh survives with ZERO starvation, Deterministic starves!
    assert res["total_elastic_starvation_epochs"] == 0
    assert res["total_deterministic_starvation_epochs"] > 0
    assert res["mesh_key_savings_pct"] > 95.0


def test_live_tcp_mesh_active_attacks_rejected() -> None:
    """Inject live cross-edge cell swap, replay, and 1-bit flip directly onto TCP wire frames!"""
    captured: dict[tuple[int, int], bytes] = {}

    def fault_hook(epoch_id: int, edge_id: int, slot_seq: int, raw_tcp: bytes) -> bytes:
        captured[(epoch_id, edge_id)] = raw_tcp
        # Attack 1 (Epoch 1, Edge 1): 1-bit wire flip in encrypted header
        if epoch_id == 1 and edge_id == 1:
            hdr_len = raw_tcp[:4]
            payload = bytearray(raw_tcp[4:])
            payload[16] ^= 0x01  # flip LSB of wire header
            return hdr_len + bytes(payload)
        # Attack 2 (Epoch 2, Edge 2): Cross-edge cell swap (inject Edge 1's Epoch 0 cell onto Edge 2!)
        if epoch_id == 2 and edge_id == 2:
            return captured[(0, 1)]
        # Attack 3 (Epoch 3, Edge 3): Replay Edge 3's Epoch 0 cell into Epoch 3!
        if epoch_id == 3 and edge_id == 3:
            return captured[(0, 3)]
        return raw_tcp

    res = asyncio.run(
        run_live_mesh_session(
            topology=default_metro_5node_topology(),
            messages=[],
            n_epochs=5,
            cap_bytes=256,
            epoch_duration_s=0.05,
            use_c_engine=True,
            require_c_engine=True,
            wire_fault_hook=fault_hook,
        )
    )
    edges = {e["edge_id"]: e for e in res["edges"]}
    assert edges[1]["auth_failures_rejected"] >= 1
    assert edges[2]["auth_failures_rejected"] >= 1
    assert edges[3]["auth_failures_rejected"] >= 1
    assert res["total_auth_failures_rejected"] >= 3


def test_c1_heavy_real_traffic_gt_16kb_never_zero_pads_or_leaks_cleartext() -> None:
    """Adversarial regression test for C1: >16 KB real traffic on one edge dynamically refills
    via live mTLS ETSI-014 and NEVER leaks cleartext or zero-pads BitKeyCursor."""
    from verified_qkd.etsi014 import BitKeyCursor

    # 1. BitKeyCursor MUST raise on exhaustion (never zero-pad OTP keys!)
    cur = BitKeyCursor(b"\xAA" * 8)
    cur.advance_bits(32)
    with pytest.raises(RuntimeError, match="zero-padding OTP keys is forbidden"):
        cur.peek_bytes(8)

    # 2. Send 6 x 4096 B (= 24 KB > 16 KB) messages on Edge 1 containing a recognizable secret marker
    secret_marker = b"SECRET_PLAINTEXT_LEAK_CHECK_1234"
    secret_payload = secret_marker * 128  # 4096 B
    leaked_on_wire = False

    def spy_hook(epoch_id: int, edge_id: int, slot_seq: int, raw_tcp: bytes) -> bytes:
        nonlocal leaked_on_wire
        if secret_marker in raw_tcp:
            leaked_on_wire = True
        return raw_tcp

    msgs = [MeshMessageRequest(src=1, dst=2, payload=secret_payload, inject_epoch=i) for i in range(6)]
    res = asyncio.run(
        run_live_mesh_session(
            topology=default_metro_5node_topology(),
            messages=msgs,
            n_epochs=8,
            cap_bytes=4096,
            epoch_duration_s=0.05,
            use_c_engine=True,
            require_c_engine=True,
            wire_fault_hook=spy_hook,
        )
    )
    assert not leaked_on_wire, "Cleartext marker leaked onto TCP wire!"
    assert res["messages_delivered"] == 6
    assert all(d.payload == secret_payload for d in res["delivered"])


def test_c3_and_m5_hil_duplicate_key_id_atomicity_and_bool_rejection() -> None:
    """Adversarial regression tests for C3 (duplicate key_ID must not destroy valid key) & M5 (bool trap)."""
    a_store = HILKeyStore("KME-A", "KME-B", "SAE-A", "SAE-B")
    b_store = HILKeyStore("KME-B", "KME-A", "SAE-B", "SAE-A")
    a_store.ingest_bytes(b"\x5A" * 256)

    # Bool trap: Python bool is subclass of int; MUST reject with HTTP 400!
    with pytest.raises(ETSIBadRequestError):
        a_store.pop_enc_keys(True, 256, peer_store=b_store)  # type: ignore[arg-type]
    with pytest.raises(ETSIBadRequestError):
        a_store.pop_enc_keys(1, True, peer_store=b_store)  # type: ignore[arg-type]

    # Duplicate key_ID in pop_dec_keys MUST reject atomically WITHOUT destroying the valid key!
    kid = a_store.pop_enc_keys(1, 256, peer_store=b_store)[0]["key_ID"]
    with pytest.raises(ETSIBadRequestError, match="Duplicate key_ID"):
        b_store.pop_dec_keys([kid, kid])
    # Key MUST still exist and succeed on a clean single pop!
    got = b_store.pop_dec_keys([kid])
    assert len(got) == 1 and got[0]["key_ID"] == kid


def test_m4_reservoir_backpressure_does_not_double_count_starvation() -> None:
    """Adversarial regression test for M4: graceful chaff fallback under real-message backpressure
    MUST NOT spuriously increment starvation_epochs when 128b chaff succeeds."""
    res = KeyReservoirState(edge_id=5, key_rate_bps=1000.0, capacity_bits=10_000.0, available_bits=500.0)
    assert res.can_consume(1000) is False
    assert res.starvation_epochs == 0  # Non-mutating check!
    assert res.try_consume(128) is True
    assert res.starvation_epochs == 0  # Chaff succeeded -> ZERO starvation!
