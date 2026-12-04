"""
ETSI GS QKD 014 v1.1.1 Compliant Key Management Entity (KME) Server & Client.

Bridges our formally verified BB84 + Cascade + Toeplitz PA key generation directly to
real-world QKD network applications via the industry-standard ETSI QKD-014 REST API:
  - GET  /api/v1/keys/{slave_sae_id}/status
  - POST /api/v1/keys/{slave_sae_id}/enc_keys   (pops fresh QKD keys with UUIDs)
  - POST /api/v1/keys/{master_sae_id}/dec_keys  (retrieves & zeroizes matching keys by key_ID)

Zero external dependencies (Python stdlib http.server + urllib.request).
Enforces strict single-use key zeroization (no QKD OTP key can ever be issued twice!).
"""

from __future__ import annotations

import base64
import json
import secrets
import threading
import urllib.request
import uuid
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Optional

import numpy as np

from verified_qkd.bb84 import run_bb84_session
from verified_qkd.elastic import (
    MERSENNE_127,
    ElasticCiphertextV2,
    ElasticQKDCEngine,
    elastic_v2_decrypt_py,
    elastic_v2_encrypt_py,
)
from verified_qkd.quantum import AttackConfig, AttackKind, ChannelConfig, SourceConfig, SourceKind


@dataclass
class QKDKeyStore:
    """Thread-safe synchronized QKD key buffer with strict single-use OTP zeroization."""

    kme_id: str
    peer_kme_id: str
    local_sae_id: str
    peer_sae_id: str
    key_size_bits: int = 256
    _available_bits: bytearray = field(default_factory=bytearray)
    _issued_for_dec: dict[str, bytes] = field(default_factory=dict)
    _lock: threading.Lock = field(default_factory=threading.Lock)

    def ingest_qkd_bytes(self, raw_bytes: bytes) -> int:
        with self._lock:
            self._available_bits.extend(raw_bytes)
            return len(self._available_bits) * 8

    def ingest_qkd_bits(self, bits: np.ndarray) -> int:
        packed = np.packbits(np.asarray(bits, dtype=np.uint8) & 1, bitorder="big").tobytes()
        return self.ingest_qkd_bytes(packed)

    def stored_key_count(self) -> int:
        with self._lock:
            return (len(self._available_bits) * 8) // self.key_size_bits

    def status_dict(self) -> dict:
        return {
            "source_KME_ID": self.kme_id,
            "target_KME_ID": self.peer_kme_id,
            "master_SAE_ID": self.local_sae_id,
            "slave_SAE_ID": self.peer_sae_id,
            "key_size": self.key_size_bits,
            "stored_key_count": self.stored_key_count(),
            "max_key_count": 100000,
            "max_key_per_request": 128,
            "max_key_size": 16384 * 8,
            "min_key_size": 64,
        }

    def pop_enc_keys(
        self,
        number: int,
        size_bits: int,
        peer_store: Optional["QKDKeyStore"] = None,
    ) -> list[dict]:
        if size_bits % 8 != 0 or size_bits < 64:
            raise ValueError("size must be a multiple of 8 and >= 64 bits")
        n_bytes = size_bits // 8
        total_bytes = number * n_bytes
        with self._lock:
            if len(self._available_bits) < total_bytes:
                raise RuntimeError(
                    f"Insufficient QKD key pool: need {total_bytes}B, have {len(self._available_bits)}B"
                )
            keys_out: list[dict] = []
            for _ in range(number):
                raw = bytes(self._available_bits[:n_bytes])
                del self._available_bits[:n_bytes]
                kid = str(uuid.uuid4())
                if peer_store is not None:
                    peer_store.register_dec_key(kid, raw)
                keys_out.append({"key_ID": kid, "key": base64.b64encode(raw).decode("ascii")})
            return keys_out

    def register_dec_key(self, key_id: str, raw_key: bytes) -> None:
        with self._lock:
            self._issued_for_dec[key_id] = raw_key

    def pop_dec_keys(self, key_ids: list[str]) -> list[dict]:
        with self._lock:
            out: list[dict] = []
            for kid in key_ids:
                if kid not in self._issued_for_dec:
                    raise KeyError(f"Key ID not found or already consumed/zeroized: {kid}")
                raw = self._issued_for_dec.pop(kid)  # Strict single-use zeroization!
                out.append({"key_ID": kid, "key": base64.b64encode(raw).decode("ascii")})
            return out


class ETSIKMEServer:
    """Live HTTP/JSON ETSI GS QKD 014 KME server."""

    def __init__(self, store: QKDKeyStore, peer_store: Optional[QKDKeyStore] = None, host: str = "127.0.0.1", port: int = 0):
        self.store = store
        self.peer_store = peer_store
        store_ref = store
        peer_ref = peer_store

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, format: str, *args) -> None:
                pass  # quiet in library/test usage

            def _send_json(self, code: int, payload: dict) -> None:
                body = json.dumps(payload).encode("utf-8")
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def do_GET(self) -> None:
                parts = self.path.split("?")[0].strip("/").split("/")
                # /api/v1/keys/{sae_id}/status
                if len(parts) == 5 and parts[:3] == ["api", "v1", "keys"] and parts[4] == "status":
                    self._send_json(200, store_ref.status_dict())
                else:
                    self._send_json(404, {"message": f"Unknown ETSI QKD 014 endpoint: {self.path}"})

            def do_POST(self) -> None:
                parts = self.path.split("?")[0].strip("/").split("/")
                length = int(self.headers.get("Content-Length", "0"))
                raw_body = self.rfile.read(length) if length > 0 else b"{}"
                data = json.loads(raw_body.decode("utf-8"))
                try:
                    if len(parts) == 5 and parts[:3] == ["api", "v1", "keys"] and parts[4] == "enc_keys":
                        number = int(data.get("number", 1))
                        size = int(data.get("size", store_ref.key_size_bits))
                        keys = store_ref.pop_enc_keys(number, size, peer_store=peer_ref)
                        self._send_json(200, {"keys": keys})
                    elif len(parts) == 5 and parts[:3] == ["api", "v1", "keys"] and parts[4] == "dec_keys":
                        req_ids = [item["key_ID"] for item in data.get("key_IDs", [])]
                        keys = store_ref.pop_dec_keys(req_ids)
                        self._send_json(200, {"keys": keys})
                    else:
                        self._send_json(404, {"message": f"Unknown ETSI QKD 014 endpoint: {self.path}"})
                except KeyError as e:
                    self._send_json(404, {"message": str(e)})
                except Exception as e:
                    self._send_json(400, {"message": str(e)})

        self._httpd = ThreadingHTTPServer((host, port), Handler)
        self.host, self.port = self._httpd.server_address
        self._thread = threading.Thread(target=self._httpd.serve_forever, daemon=True)

    @property
    def base_url(self) -> str:
        return f"http://{self.host}:{self.port}"

    def start(self) -> None:
        self._thread.start()

    def stop(self) -> None:
        self._httpd.shutdown()
        self._httpd.server_close()


class ETSIKMEClient:
    """Minimal ETSI GS QKD 014 REST client."""

    def __init__(self, base_url: str) -> None:
        self.base_url = base_url.rstrip("/")

    def get_status(self, slave_sae_id: str) -> dict:
        with urllib.request.urlopen(f"{self.base_url}/api/v1/keys/{slave_sae_id}/status", timeout=5) as resp:
            return json.loads(resp.read().decode("utf-8"))

    def get_enc_keys(self, slave_sae_id: str, number: int = 1, size: int = 256) -> list[tuple[str, bytes]]:
        req_body = json.dumps({"number": number, "size": size}).encode("utf-8")
        req = urllib.request.Request(
            f"{self.base_url}/api/v1/keys/{slave_sae_id}/enc_keys",
            data=req_body,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=5) as resp:
            items = json.loads(resp.read().decode("utf-8"))["keys"]
            return [(it["key_ID"], base64.b64decode(it["key"])) for it in items]

    def get_dec_keys(self, master_sae_id: str, key_ids: list[str]) -> list[tuple[str, bytes]]:
        req_body = json.dumps({"key_IDs": [{"key_ID": kid} for kid in key_ids]}).encode("utf-8")
        req = urllib.request.Request(
            f"{self.base_url}/api/v1/keys/{master_sae_id}/dec_keys",
            data=req_body,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=5) as resp:
            items = json.loads(resp.read().decode("utf-8"))["keys"]
            return [(it["key_ID"], base64.b64decode(it["key"])) for it in items]


def run_etsi014_elastic_demo(
    n_pulses: int = 200_000,
    loss_rate: float = 0.50,
    cap_bytes: int = 512,
    use_c_engine: bool = True,
    seed: int = 2026,
) -> dict:
    """
    Full end-to-end live ETSI GS QKD 014 + ElasticOpaque-QKD demo:
      1. Runs 50%-loss unique-single-photon BB84 + Cascade + Toeplitz PA to mint fresh QKD keys.
      2. Loads keys into paired live ETSI QKD-014 HTTP KME servers (Alice KME + Bob KME).
      3. Fetches session Poly-MAC key + per-slot keys strictly via ETSI QKD-014 REST calls.
      4. Sends a 10-frame bursty stream (MP4, PNG, "NO", 7x 1-bit-key CHAFF) over ElasticOpaque-QKD.
      5. Verifies 100% lossless recovery, 1-bit tamper rejection, single-use zeroization, and key savings!
    """
    qkd = run_bb84_session(
        n_pulses=n_pulses,
        message=None,
        source=SourceConfig(SourceKind.SINGLE_PHOTON),
        channel=ChannelConfig(loss_rate=loss_rate, misalignment_qber=0.01),
        attack=AttackConfig(AttackKind.NONE),
        z_basis_prob=0.50,
        check_fraction=0.10,
        seed=seed,
    )
    assert not qkd.aborted and qkd.final_key_bits >= 16_384, "Need >=16kb QKD key"

    alice_store = QKDKeyStore("KME-ALICE-01", "KME-BOB-01", "SAE-ALICE", "SAE-BOB", key_size_bits=256)
    bob_store = QKDKeyStore("KME-BOB-01", "KME-ALICE-01", "SAE-BOB", "SAE-ALICE", key_size_bits=256)
    alice_store.ingest_qkd_bytes(bytes.fromhex(qkd.key_hex))

    alice_srv = ETSIKMEServer(alice_store, peer_store=bob_store)
    bob_srv = ETSIKMEServer(bob_store)
    alice_srv.start()
    bob_srv.start()

    try:
        alice_cli = ETSIKMEClient(alice_srv.base_url)
        bob_cli = ETSIKMEClient(bob_srv.base_url)

        status_before = alice_cli.get_status("SAE-BOB")

        # Fetch 1 reusable session key (128b -> 127b Mersenne-127 r) via ETSI 014!
        (r_kid, r_bytes) = alice_cli.get_enc_keys("SAE-BOB", number=1, size=128)[0]
        (_, r_bytes_bob) = bob_cli.get_dec_keys("SAE-ALICE", [r_kid])[0]
        assert r_bytes == r_bytes_bob
        poly_r127 = (int.from_bytes(r_bytes, "little") % (MERSENNE_127 - 1)) + 1

        # Verify strict single-use zeroization on Bob KME: requesting same key_ID again MUST fail (HTTP 404)!
        zeroized_ok = False
        try:
            bob_cli.get_dec_keys("SAE-ALICE", [r_kid])
        except Exception:
            zeroized_ok = True

        # Fetch TWO independent ETSI QKD-014 epoch slabs (Epoch 0 + Epoch 1 for hard-blackout resync!)
        (ep0_kid, alice_ep0) = alice_cli.get_enc_keys("SAE-BOB", number=1, size=16384)[0]
        (_, bob_ep0) = bob_cli.get_dec_keys("SAE-ALICE", [ep0_kid])[0]
        assert alice_ep0 == bob_ep0

        (ep1_kid, alice_ep1) = alice_cli.get_enc_keys("SAE-BOB", number=1, size=8192)[0]
        (_, bob_ep1) = bob_cli.get_dec_keys("SAE-ALICE", [ep1_kid])[0]
        assert alice_ep1 == bob_ep1 and alice_ep0[:32] != alice_ep1[:32]

        engine = None
        if use_c_engine:
            try:
                engine = ElasticQKDCEngine()
            except FileNotFoundError:
                engine = None

        # Bursty 10-slot traffic stream in Epoch 0 (512 B wire capacity = 4096 bits):
        #   Slot 0: 512 B MP4 video chunk
        #   Slot 1: 24 B PNG header (simulated network drop + exact cached retransmit!)
        #   Slot 2: 2 B "NO" command
        #   Slots 3..9: 7x 1-bit-key CHAFF frames!
        frames_in: list[Optional[bytes]] = [
            b"\x00\x00\x00\x18ftypisom" + bytes([i % 256 for i in range(cap_bytes - 12)]),
            b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR\x00\x00\x07\x80\x00\x00\x04\x38",
            b"NO",
            None, None, None, None, None, None, None,
        ]

        a_ptr = 0
        b_ptr = 0
        total_elastic_qkd_bits = 127  # reusable Mersenne-127 r
        all_recovered = True
        tamper_rejected = True
        replay_rejected = True
        cross_epoch_splice_rejected = True
        drop_retransmit_recovered = False
        first_ct: Optional[ElasticCiphertextV2] = None

        for seq, payload in enumerate(frames_in):
            # Per-slot 16-byte MAC pad slice (127 bits used) + 3-byte header key + body key slice
            pad_slice = alice_ep0[a_ptr : a_ptr + 16]
            poly_pad127 = int.from_bytes(pad_slice, "little") % MERSENNE_127
            a_ptr += 16
            b_ptr += 16

            k_hdr_a = alice_ep0[a_ptr : a_ptr + 3]
            k_body_a = alice_ep0[a_ptr + 3 : a_ptr + 3 + cap_bytes]
            if len(k_body_a) < cap_bytes:
                k_body_a = k_body_a + b"\x00" * (cap_bytes - len(k_body_a))
            qrng = secrets.token_bytes(cap_bytes + 3)

            if engine is not None:
                ct = engine.encrypt_v2_ct(payload, 0, seq, cap_bytes, k_hdr_a, k_body_a, qrng, poly_r127, poly_pad127)
            else:
                ct = elastic_v2_encrypt_py(payload, 0, seq, cap_bytes, k_hdr_a, k_body_a, qrng, poly_r127, poly_pad127)

            a_ptr += (ct.qkd_enc_bits_consumed + 7) // 8
            total_elastic_qkd_bits += ct.qkd_enc_bits_consumed + 127

            k_hdr_b = bob_ep0[b_ptr : b_ptr + 3]
            k_body_b = bob_ep0[b_ptr + 3 : b_ptr + 3 + cap_bytes]
            if len(k_body_b) < cap_bytes:
                k_body_b = k_body_b + b"\x00" * (cap_bytes - len(k_body_b))

            # Active Attack Test A: Replay slot 0's ciphertext into slot 1 -> MUST REJECT!
            if seq == 0:
                first_ct = ct
            elif seq == 1 and first_ct is not None:
                if engine is not None:
                    ok_rep, _, _ = engine.decrypt_v2_ct(first_ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                else:
                    ok_rep, _, _ = elastic_v2_decrypt_py(first_ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                if ok_rep:
                    replay_rejected = False
                # Active Attack Test B: Drop slot 1 once and retransmit exact cached `ct` (0 extra key!)
                cached_retransmit = ct
                if engine is not None:
                    ok_rt, dec_rt, _ = engine.decrypt_v2_ct(cached_retransmit, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                else:
                    ok_rt, dec_rt, _ = elastic_v2_decrypt_py(cached_retransmit, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                drop_retransmit_recovered = bool(ok_rt and dec_rt == payload)

            if engine is not None:
                ok, dec, b_cons = engine.decrypt_v2_ct(ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
            else:
                ok, dec, b_cons = elastic_v2_decrypt_py(ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)

            if not ok or dec != payload or b_cons != ct.qkd_enc_bits_consumed:
                all_recovered = False

            # Active Attack Test C: 1-bit tamper + Cross-epoch splice on slot 0 -> MUST REJECT!
            if seq == 0:
                bad_wire = bytes([ct.wire_bytes[0] ^ 1]) + ct.wire_bytes[1:]
                bad_ct = ElasticCiphertextV2(0, 0, bad_wire, ct.tag127, ct.qkd_enc_bits_consumed)
                if engine is not None:
                    ok_bad, _, _ = engine.decrypt_v2_ct(bad_ct, 0, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                    ok_ep, _, _ = engine.decrypt_v2_ct(ct, 1, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                else:
                    ok_bad, _, _ = elastic_v2_decrypt_py(bad_ct, 0, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                    ok_ep, _, _ = elastic_v2_decrypt_py(ct, 1, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127)
                if ok_bad:
                    tamper_rejected = False
                if ok_ep:
                    cross_epoch_splice_rejected = False

            b_ptr += (b_cons + 7) // 8

        assert a_ptr == b_ptr, "Alice and Bob QKD key pointers desynchronized!"

        # Active Attack Test D: Hard blackout -> Clean ETSI QKD-014 Epoch 1 resynchronization!
        ep1_pad = int.from_bytes(alice_ep1[:16], "little") % MERSENNE_127
        ep1_hdr = alice_ep1[16:19]
        ep1_body = alice_ep1[19 : 19 + cap_bytes]
        if len(ep1_body) < cap_bytes:
            ep1_body = ep1_body + b"\x00" * (cap_bytes - len(ep1_body))
        ep1_msg = b"EPOCH-1-RESYNC-OK!"
        ep1_qrng = secrets.token_bytes(cap_bytes + 3)
        if engine is not None:
            ct_ep1 = engine.encrypt_v2_ct(ep1_msg, 1, 0, cap_bytes, ep1_hdr, ep1_body, ep1_qrng, poly_r127, ep1_pad)
            ok_ep1, dec_ep1, _ = engine.decrypt_v2_ct(ct_ep1, 1, 0, cap_bytes, bob_ep1[16:19], bob_ep1[19 : 19 + cap_bytes], poly_r127, ep1_pad)
        else:
            ct_ep1 = elastic_v2_encrypt_py(ep1_msg, 1, 0, cap_bytes, ep1_hdr, ep1_body, ep1_qrng, poly_r127, ep1_pad)
            ok_ep1, dec_ep1, _ = elastic_v2_decrypt_py(ct_ep1, 1, 0, cap_bytes, bob_ep1[16:19], bob_ep1[19 : 19 + cap_bytes], poly_r127, ep1_pad)
        epoch_resync_ok = bool(ok_ep1 and dec_ep1 == ep1_msg)

        status_after = alice_cli.get_status("SAE-BOB")

        compact_equiv_bits = 127 + len(frames_in) * (cap_bytes * 8 + 1 + 127)
        savings_pct = 100.0 * (compact_equiv_bits - total_elastic_qkd_bits) / compact_equiv_bits

        return {
            "etsi_standard": "ETSI GS QKD 014 v1.1.1",
            "protocol_version": "ElasticOpaque-QKD v2 (Certified M127 AAD)",
            "backend": "Constant-Time C Engine (4-way Mersenne-127 AAD)" if engine is not None else "Python Reference",
            "qkd_photons_sent": qkd.n_pulses,
            "qkd_photons_lost": qkd.photons_lost,
            "qkd_minted_bits": qkd.final_key_bits,
            "kme_stored_keys_before": status_before["stored_key_count"],
            "kme_stored_keys_after": status_after["stored_key_count"],
            "single_use_zeroization_enforced": zeroized_ok,
            "frames_sent": len(frames_in),
            "wire_frame_bytes_constant": cap_bytes + 3,
            "all_frames_recovered_losslessly": all_recovered,
            "alice_bob_key_pointers_synced": a_ptr == b_ptr,
            "tamper_1bit_rejected": tamper_rejected,
            "replay_attack_rejected": replay_rejected,
            "cross_epoch_splice_rejected": cross_epoch_splice_rejected,
            "drop_cache_retransmit_recovered": drop_retransmit_recovered,
            "hard_blackout_epoch_resync_ok": epoch_resync_ok,
            "elastic_qkd_bits_consumed": total_elastic_qkd_bits,
            "compact_qkd_bits_equivalent": compact_equiv_bits,
            "qkd_key_saved_vs_compact_pct": round(savings_pct, 2),
        }
    finally:
        alice_srv.stop()
        bob_srv.stop()
