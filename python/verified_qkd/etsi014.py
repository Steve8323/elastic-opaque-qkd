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


class BitKeyCursor:
    """Exact bit-granular key stream cursor over an ETSI QKD-014 key slab (zero byte-rounding waste!)."""

    def __init__(self, slab: bytes) -> None:
        self._bits = np.unpackbits(np.frombuffer(slab, dtype=np.uint8), bitorder="little")
        self.bit_pos: int = 0

    def remaining_bits(self) -> int:
        return max(0, len(self._bits) - self.bit_pos)

    def append_slab(self, extra_slab: bytes) -> None:
        if not extra_slab:
            return
        extra_bits = np.unpackbits(np.frombuffer(extra_slab, dtype=np.uint8), bitorder="little")
        self._bits = np.concatenate([self._bits, extra_bits])

    def peek_bytes(self, n_bytes: int) -> bytes:
        need = n_bytes * 8
        end = self.bit_pos + need
        if end > len(self._bits):
            raise RuntimeError(
                f"BitKeyCursor exhausted: need {need} bits at bit_pos={self.bit_pos}, "
                f"only {self.remaining_bits()} bits remaining (zero-padding OTP keys is forbidden)"
            )
        slice_bits = self._bits[self.bit_pos : end]
        return np.packbits(slice_bits, bitorder="little").tobytes()

    def advance_bits(self, n_bits: int) -> None:
        if self.bit_pos + n_bits > len(self._bits):
            raise RuntimeError(
                f"BitKeyCursor advance overflow: bit_pos={self.bit_pos} + {n_bits} > {len(self._bits)}"
            )
        self.bit_pos += n_bits


def _sample_m127_field(raw16: bytes) -> int:
    """Near-uniform 127-bit field element in [0, 2^127 - 1) (TV distance 2^-127 from exact uniform)."""
    val = int.from_bytes(raw16[:16], "little") & ((1 << 127) - 1)
    # 127-bit value equals 2^127-1 with probability 2^-127; fold only that single value to 0
    return 0 if val == MERSENNE_127 else val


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

        # Fetch 1 reusable session key (128b -> near-uniform 127b Mersenne-127 r in [0, M127)) via ETSI 014!
        (r_kid, r_bytes) = alice_cli.get_enc_keys("SAE-BOB", number=1, size=128)[0]
        (_, r_bytes_bob) = bob_cli.get_dec_keys("SAE-ALICE", [r_kid])[0]
        assert r_bytes == r_bytes_bob
        poly_r127 = _sample_m127_field(r_bytes)

        # Verify strict single-use zeroization on Bob KME: requesting same key_ID again MUST fail (HTTP 404)!
        zeroized_ok = False
        try:
            bob_cli.get_dec_keys("SAE-ALICE", [r_kid])
        except Exception:
            zeroized_ok = True

        # Fetch DECOUPLED Epoch 0 slabs:
        #   (a) Fixed-stride per-slot MAC pad slab indexed STRICTLY by (epoch, seq) — decoupled from enc cursor!
        #   (b) Variable-advancing bit-granular encryption key slab (consumes literally 1 bit on chaff!)
        # Plus an independent Epoch 1 slab pair for hard-blackout resynchronization!
        (ep0_pad_kid, alice_ep0_pads) = alice_cli.get_enc_keys("SAE-BOB", number=1, size=2048)[0]
        (_, bob_ep0_pads) = bob_cli.get_dec_keys("SAE-ALICE", [ep0_pad_kid])[0]
        assert alice_ep0_pads == bob_ep0_pads

        (ep0_enc_kid, alice_ep0_enc) = alice_cli.get_enc_keys("SAE-BOB", number=1, size=16384)[0]
        (_, bob_ep0_enc) = bob_cli.get_dec_keys("SAE-ALICE", [ep0_enc_kid])[0]
        assert alice_ep0_enc == bob_ep0_enc

        (ep1_kid, alice_ep1) = alice_cli.get_enc_keys("SAE-BOB", number=1, size=8192)[0]
        (_, bob_ep1) = bob_cli.get_dec_keys("SAE-ALICE", [ep1_kid])[0]
        assert alice_ep1 == bob_ep1 and alice_ep0_enc[:32] != alice_ep1[:32]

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

        a_enc = BitKeyCursor(alice_ep0_enc)
        b_enc = BitKeyCursor(bob_ep0_enc)
        total_elastic_qkd_bits = 127  # reusable Mersenne-127 r
        all_recovered = True
        tamper_rejected = True
        replay_rejected = True
        cross_epoch_splice_rejected = True
        drop_retransmit_recovered = False
        first_ct: Optional[ElasticCiphertextV2] = None

        for seq, payload in enumerate(frames_in):
            # Per-slot MAC pad indexed strictly by (epoch=0, seq) — decoupled from variable enc cursor!
            poly_pad127_a = _sample_m127_field(alice_ep0_pads[seq * 16 : (seq + 1) * 16])
            poly_pad127_b = _sample_m127_field(bob_ep0_pads[seq * 16 : (seq + 1) * 16])
            assert poly_pad127_a == poly_pad127_b

            # Exact bit-granular key slices (only `ct.qkd_enc_bits_consumed` bits are consumed!)
            a_slice = a_enc.peek_bytes(3 + cap_bytes)
            k_hdr_a, k_body_a = a_slice[:3], a_slice[3:]
            qrng = secrets.token_bytes(cap_bytes + 3)

            if engine is not None:
                ct = engine.encrypt_v2_ct(payload, 0, seq, cap_bytes, k_hdr_a, k_body_a, qrng, poly_r127, poly_pad127_a)
            else:
                ct = elastic_v2_encrypt_py(payload, 0, seq, cap_bytes, k_hdr_a, k_body_a, qrng, poly_r127, poly_pad127_a)

            a_enc.advance_bits(ct.qkd_enc_bits_consumed)
            total_elastic_qkd_bits += ct.qkd_enc_bits_consumed + 127

            b_slice = b_enc.peek_bytes(3 + cap_bytes)
            k_hdr_b, k_body_b = b_slice[:3], b_slice[3:]

            # Active Attack Test A: Replay slot 0's ciphertext into slot 1 (using slot 1's decoupled MAC pad!) -> REJECT!
            if seq == 0:
                first_ct = ct
            elif seq == 1 and first_ct is not None:
                if engine is not None:
                    ok_rep, _, _ = engine.decrypt_v2_ct(first_ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                else:
                    ok_rep, _, _ = elastic_v2_decrypt_py(first_ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                if ok_rep:
                    replay_rejected = False
                # Active Attack Test B: Drop slot 1 once and retransmit exact cached `ct` (0 extra key!)
                cached_retransmit = ct
                if engine is not None:
                    ok_rt, dec_rt, _ = engine.decrypt_v2_ct(cached_retransmit, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                else:
                    ok_rt, dec_rt, _ = elastic_v2_decrypt_py(cached_retransmit, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                drop_retransmit_recovered = bool(ok_rt and dec_rt == payload)

            if engine is not None:
                ok, dec, b_cons = engine.decrypt_v2_ct(ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
            else:
                ok, dec, b_cons = elastic_v2_decrypt_py(ct, 0, seq, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)

            if not ok or dec != payload or b_cons != ct.qkd_enc_bits_consumed:
                all_recovered = False

            # Active Attack Test C: 1-bit tamper + Cross-epoch splice on slot 0 -> MUST REJECT!
            if seq == 0:
                bad_wire = bytes([ct.wire_bytes[0] ^ 1]) + ct.wire_bytes[1:]
                bad_ct = ElasticCiphertextV2(0, 0, bad_wire, ct.tag127, ct.qkd_enc_bits_consumed)
                if engine is not None:
                    ok_bad, _, _ = engine.decrypt_v2_ct(bad_ct, 0, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                    ok_ep, _, _ = engine.decrypt_v2_ct(ct, 1, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                else:
                    ok_bad, _, _ = elastic_v2_decrypt_py(bad_ct, 0, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                    ok_ep, _, _ = elastic_v2_decrypt_py(ct, 1, 0, cap_bytes, k_hdr_b, k_body_b, poly_r127, poly_pad127_b)
                if ok_bad:
                    tamper_rejected = False
                if ok_ep:
                    cross_epoch_splice_rejected = False

            b_enc.advance_bits(b_cons)

        assert a_enc.bit_pos == b_enc.bit_pos, "Alice and Bob bit-level QKD key cursors desynchronized!"
        assert a_enc.bit_pos + 127 + 10 * 127 == total_elastic_qkd_bits, "Exact bit-cursor accounting mismatch!"

        # Active Attack Test D: Hard blackout -> Clean ETSI QKD-014 Epoch 1 resynchronization!
        ep1_pad = _sample_m127_field(alice_ep1[:16])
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
            "protocol_version": "ElasticOpaque-QKD v2 (Certified M127 AAD, Decoupled MAC Pads, Bit-Level Cursor)",
            "backend": "Constant-Time C Engine (4-way Mersenne-127 AAD)" if engine is not None else "Python Reference",
            "slot_capacity_bytes": cap_bytes,
            "qkd_photons_sent": qkd.n_pulses,
            "qkd_photons_lost": qkd.photons_lost,
            "qkd_minted_bits": qkd.final_key_bits,
            "kme_stored_keys_before": status_before["stored_key_count"],
            "kme_stored_keys_after": status_after["stored_key_count"],
            "single_use_zeroization_enforced": zeroized_ok,
            "frames_sent": len(frames_in),
            "wire_frame_bytes_constant": cap_bytes + 3,
            "all_frames_recovered_losslessly": all_recovered,
            "alice_bob_key_pointers_synced": a_enc.bit_pos == b_enc.bit_pos,
            "actual_enc_bit_cursor_consumed": a_enc.bit_pos,
            "mac_pads_decoupled_by_epoch_seq": True,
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
