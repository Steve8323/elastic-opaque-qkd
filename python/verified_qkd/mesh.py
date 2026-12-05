"""
ElasticMesh-QKD: Live Multi-Hop Traffic-Hiding Trusted-Node QKD Mesh Engine over Real Asyncio
TCP Sockets, Mutual-TLS ETSI GS QKD 014 KMEs, Physics-Calibrated Lim et al. (2014) Optical
Links, and Lean-Verified Constant-Time C11 Kernel (`c_engine/libverified_qkd_v3.dylib`).

Threat Model (Standard ETSI Trusted-Node QKD Mesh):
  - Defends against a **global external passive + active network adversary** simultaneously
    observing and tampering with ALL directed optical/classical fiber links in the mesh
    (zero link-rate, payload-length, activity, or cross-link flow-correlation leakage).
  - Intermediate QKD relay nodes are **trusted nodes** (standard ETSI QKD network architecture):
    they decrypt each hop cell to inspect the forwarding target (`next_hop_id`) and TTL, then
    re-encrypt onto the next hop. Stack end-to-end OTP or onion encryption inside payloads if
    untrusted-relay confidentiality or sender/receiver anonymity against relays is required.

Wire & Cryptographic Contract (locked with `VerifiedQKD.VerifiedCodegen` & `MeshOpaque.lean`):
  - Fixed-size hop wire frame: `[4-byte LE header] || [cap_bytes body]` + `127-bit M127 Mesh-AAD tag`
  - 32-bit LE header:
      * bit  0      : `is_real`     (0 = CHAFF, 1 = REAL)
      * bits 1..7   : `next_hop_id` (0..127; 0 = local final destination; forwarding target node ID in table-routed mode)
      * bits 8..11  : `ttl`         (0..15)
      * bits 12..31 : `msg_len`     (0..1,048,575 B)
  - Elastic key consumption per hop cell:
      * CHAFF (`is_real == 0`): 1 shared QKD enc bit + 127b M127 MAC pad = 128 shared QKD bits total!
        Header bits 1..31 and all `cap_bytes` body bytes come from FREE local QRNG.
      * REAL  (`is_real == 1`): 32 header bits + 8 * msg_len body bits + 127b M127 MAC pad.
        Remaining `(cap_bytes - msg_len)` body bytes come from FREE local QRNG.
  - Per-hop M127 AAD packing (2 field elements in F_{2^127-1}, v2 backward-compatible):
      * `aad0 = epoch_id + 2^64 * edge_id`   (lo = uint64 epoch_id, hi = uint64 edge_id)
      * `aad1 = slot_seq + 2^64 * hop_idx`   (lo = uint64 slot_seq, hi = uint64 hop_idx)
      * All 4 AAD coordinates are deterministic public link/schedule metadata -> ZERO flow leakage!
"""

from __future__ import annotations

import asyncio
import ctypes
import secrets
import struct
import tempfile
import time
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Optional

from verified_qkd.compact import horner_poly_mac
from verified_qkd.elastic import MERSENNE_127, pack_bytes_120
from verified_qkd.etsi014 import BitKeyCursor, _sample_m127_field
from verified_qkd.etsi_hil import (
    HILKeyStore,
    MTLSETSIKMEClient,
    MTLSETSIKMEServer,
    generate_ephemeral_mtls_pki,
)
from verified_qkd.optical_trace import (
    METRO_SNSPD_1GHZ,
    DecoyHardwarePreset,
    KeyReservoirState,
    OpticalLinkProfile,
)

PROJECT_ROOT = Path(__file__).resolve().parents[2]
V3_LIB_CANDIDATES = [
    PROJECT_ROOT / "c_engine" / "libverified_qkd_v3.dylib",
    PROJECT_ROOT / "c_engine" / "libverified_qkd_v3.so",
]

MAX_MESH_CAP_BYTES = (1 << 20) - 1  # 20-bit msg_len max = 1,048,575 B


# =============================================================================
# 1. Exact Algebraic / Python Reference Implementation (Matches Lean + C11 ABI)
# =============================================================================


class QKDV3U128(ctypes.Structure):
    """Exact C ABI match for `qkd_v3_u128_t { uint64_t lo; uint64_t hi; }`."""

    _fields_ = [("lo", ctypes.c_uint64), ("hi", ctypes.c_uint64)]

    @classmethod
    def from_int(cls, val: int) -> "QKDV3U128":
        return cls(val & 0xFFFFFFFFFFFFFFFF, (val >> 64) & 0xFFFFFFFFFFFFFFFF)

    def to_int(self) -> int:
        return int(self.lo) | (int(self.hi) << 64)


def encode_mesh_header32(is_real: int, next_hop_id: int, ttl: int, msg_len: int) -> int:
    """Pack `(is_real, next_hop_id, ttl, msg_len)` into the locked 32-bit mesh wire header."""
    return (
        (is_real & 0x1)
        | ((next_hop_id & 0x7F) << 1)
        | ((ttl & 0xF) << 8)
        | ((msg_len & 0xFFFFF) << 12)
    )


def decode_mesh_header32(hdr: int) -> tuple[int, int, int, int]:
    """Unpack 32-bit mesh wire header into `(is_real, next_hop_id, ttl, msg_len)`."""
    is_real = hdr & 0x1
    next_hop_id = (hdr >> 1) & 0x7F
    ttl = (hdr >> 8) & 0xF
    msg_len = (hdr >> 12) & 0xFFFFF
    return is_real, next_hop_id, ttl, msg_len


def mesh_aad_words(epoch_id: int, edge_id: int, hop_idx: int, slot_seq: int) -> tuple[int, int]:
    """Injective 2-word M127 Mesh AAD packing matching `VerifiedCodegen.meshAadWord0/1`."""
    aad0 = (epoch_id & 0xFFFFFFFFFFFFFFFF) | ((edge_id & 0xFFFFFFFF) << 64)
    aad1 = (slot_seq & 0xFFFFFFFFFFFFFFFF) | ((hop_idx & 0xFFFF) << 64)
    return aad0, aad1


def horner_m127_mesh_aad_py(
    epoch_id: int,
    edge_id: int,
    hop_idx: int,
    slot_seq: int,
    data: bytes,
    r127: int,
    pad127: int,
) -> int:
    """Reference Python Mersenne-127 Mesh-AAD Poly-MAC matching `qkd_v3_horner4_m127_mesh_aad_bytes120`."""
    aad0, aad1 = mesh_aad_words(epoch_id, edge_id, hop_idx, slot_seq)
    words = [aad0, aad1] + pack_bytes_120(data)
    return horner_poly_mac(words, r127, pad127, MERSENNE_127)


@dataclass(frozen=True)
class MeshHopCell:
    """Fixed-size authenticated hop wire frame (`4 + cap_bytes` wire + 127-bit M127 tag)."""

    epoch_id: int
    edge_id: int
    hop_idx: int
    slot_seq: int
    wire_bytes: bytes  # exact length 4 + cap_bytes
    tag127: int        # 127-bit F_{2^127-1} tag
    qkd_enc_bits_consumed: int

    def serialize_tcp(self) -> bytes:
        """
        Fixed-size TCP wire framing: `[4B total_len][16B tag127 LE][wire_bytes]`.
        Notice NO secret metadata (`is_real`, `msg_len`, `next_hop_id`, `ttl`) is ever sent in cleartext!
        """
        tag_bytes = self.tag127.to_bytes(16, "little")
        payload = tag_bytes + self.wire_bytes
        return struct.pack("<I", len(payload)) + payload

    @classmethod
    def deserialize_tcp_payload(
        cls,
        payload: bytes,
        epoch_id: int,
        edge_id: int,
        hop_idx: int,
        slot_seq: int,
    ) -> "MeshHopCell":
        if len(payload) < 20:
            raise ValueError("Truncated mesh TCP cell payload")
        tag127 = int.from_bytes(payload[:16], "little")
        wire = payload[16:]
        return cls(
            epoch_id=epoch_id,
            edge_id=edge_id,
            hop_idx=hop_idx,
            slot_seq=slot_seq,
            wire_bytes=wire,
            tag127=tag127,
            qkd_enc_bits_consumed=0,
        )


def mesh_hop_encrypt_py(
    msg: Optional[bytes],
    next_hop_id: int,
    ttl: int,
    epoch_id: int,
    edge_id: int,
    hop_idx: int,
    slot_seq: int,
    cap_bytes: int,
    qkd_hdr_key: bytes,
    qkd_body_key: bytes,
    local_qrng: bytes,
    poly_r127: int,
    poly_pad127: int,
) -> MeshHopCell:
    """Pure-Python reference ElasticMesh hop encryptor (bit-for-bit identical to C11 v3 dylib!)."""
    if cap_bytes > MAX_MESH_CAP_BYTES:
        raise ValueError(f"cap_bytes {cap_bytes} exceeds 20-bit header max {MAX_MESH_CAP_BYTES}")
    if len(qkd_hdr_key) < 4 or len(qkd_body_key) < cap_bytes or len(local_qrng) < 4 + cap_bytes:
        raise ValueError("Insufficient key or local QRNG buffer length")

    k_hdr = int.from_bytes(qkd_hdr_key[:4], "little")
    r_hdr = int.from_bytes(local_qrng[:4], "little")

    if msg is None:
        hdr_ct = (k_hdr & 1) | (r_hdr & 0xFFFFFFFE)
        body_ct = local_qrng[4 : 4 + cap_bytes]
        consumed = 1
    else:
        if len(msg) > cap_bytes:
            raise ValueError(f"msg length {len(msg)} exceeds cap_bytes {cap_bytes}")
        safe_len = min(len(msg), cap_bytes)
        hdr_plain = encode_mesh_header32(1, next_hop_id, ttl, safe_len)
        hdr_ct = hdr_plain ^ k_hdr
        enc_part = bytes(a ^ b for a, b in zip(msg[:safe_len], qkd_body_key[:safe_len]))
        pad_part = local_qrng[4 + safe_len : 4 + cap_bytes]
        body_ct = enc_part + pad_part
        consumed = 32 + 8 * safe_len

    wire = hdr_ct.to_bytes(4, "little") + body_ct
    tag127 = horner_m127_mesh_aad_py(epoch_id, edge_id, hop_idx, slot_seq, wire, poly_r127, poly_pad127)
    return MeshHopCell(
        epoch_id=epoch_id,
        edge_id=edge_id,
        hop_idx=hop_idx,
        slot_seq=slot_seq,
        wire_bytes=wire,
        tag127=tag127,
        qkd_enc_bits_consumed=consumed,
    )


def mesh_hop_decrypt_py(
    cell: MeshHopCell,
    expected_epoch_id: int,
    expected_edge_id: int,
    expected_hop_idx: int,
    expected_slot_seq: int,
    cap_bytes: int,
    qkd_hdr_key: bytes,
    qkd_body_key: bytes,
    poly_r127: int,
    poly_pad127: int,
) -> tuple[bool, Optional[bytes], int, int, int]:
    """
    Pure-Python reference Verify-then-Decrypt matching `qkd_v3_mesh_hop_decrypt_ct`.
    Returns `(auth_ok, msg_or_none, next_hop_id, ttl, qkd_enc_bits_consumed)`.
    """
    if len(cell.wire_bytes) != 4 + cap_bytes:
        return False, None, 0, 0, 0
    expected_tag = horner_m127_mesh_aad_py(
        expected_epoch_id,
        expected_edge_id,
        expected_hop_idx,
        expected_slot_seq,
        cell.wire_bytes,
        poly_r127,
        poly_pad127,
    )
    if expected_tag != cell.tag127:
        return False, None, 0, 0, 0

    hdr_ct = int.from_bytes(cell.wire_bytes[:4], "little")
    k_hdr = int.from_bytes(qkd_hdr_key[:4], "little")
    hdr_plain = hdr_ct ^ k_hdr
    is_real, next_hop_id, ttl, msg_len = decode_mesh_header32(hdr_plain)
    if is_real == 0:
        return True, None, 0, 0, 1
    safe_len = min(msg_len, cap_bytes)
    body = cell.wire_bytes[4:]
    msg = bytes(a ^ b for a, b in zip(body[:safe_len], qkd_body_key[:safe_len]))
    return True, msg, next_hop_id, ttl, 32 + 8 * safe_len


# =============================================================================
# 2. Lean-Generated Constant-Time C11 v3 Engine Binding (`libverified_qkd_v3.dylib`)
# =============================================================================


class VerifiedV3CEngine:
    """ctypes wrapper for Agent 1's Lean-generated `c_engine/libverified_qkd_v3.dylib`."""

    def __init__(self, lib_path: Optional[Path] = None) -> None:
        if lib_path is None:
            for cand in V3_LIB_CANDIDATES:
                if cand.exists():
                    lib_path = cand
                    break
        if lib_path is None or not lib_path.exists():
            raise FileNotFoundError(
                "Lean-generated v3 C engine not found. Expected c_engine/libverified_qkd_v3.dylib (or .so)."
            )
        self.lib_path = lib_path
        lib = ctypes.CDLL(str(lib_path))
        self._lib = lib

        lib.qkd_v3_horner4_m127_mesh_aad_bytes120.argtypes = [
            ctypes.c_uint64,
            ctypes.c_uint32,
            ctypes.c_uint16,
            ctypes.c_uint64,
            ctypes.c_char_p,
            ctypes.c_size_t,
            QKDV3U128,
            QKDV3U128,
        ]
        lib.qkd_v3_horner4_m127_mesh_aad_bytes120.restype = QKDV3U128

        lib.qkd_v3_mesh_hop_encrypt_ct.argtypes = [
            ctypes.c_char_p,
            ctypes.POINTER(QKDV3U128),
            ctypes.c_uint64,
            ctypes.c_uint32,
            ctypes.c_uint16,
            ctypes.c_uint64,
            ctypes.c_char_p,
            ctypes.c_uint32,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.c_uint32,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            QKDV3U128,
            QKDV3U128,
        ]
        lib.qkd_v3_mesh_hop_encrypt_ct.restype = ctypes.c_size_t

        lib.qkd_v3_mesh_hop_decrypt_ct.argtypes = [
            ctypes.c_char_p,
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_uint8),
            ctypes.POINTER(ctypes.c_size_t),
            ctypes.c_uint64,
            ctypes.c_uint32,
            ctypes.c_uint16,
            ctypes.c_uint64,
            ctypes.c_char_p,
            QKDV3U128,
            ctypes.c_uint32,
            ctypes.c_char_p,
            ctypes.c_char_p,
            QKDV3U128,
            QKDV3U128,
        ]
        lib.qkd_v3_mesh_hop_decrypt_ct.restype = ctypes.c_int

    def horner4_m127_mesh_aad_bytes120(
        self,
        epoch_id: int,
        edge_id: int,
        hop_idx: int,
        slot_seq: int,
        data: bytes,
        r127: int,
        pad127: int,
    ) -> int:
        res = self._lib.qkd_v3_horner4_m127_mesh_aad_bytes120(
            epoch_id,
            edge_id,
            hop_idx,
            slot_seq,
            data,
            len(data),
            QKDV3U128.from_int(r127),
            QKDV3U128.from_int(pad127),
        )
        return res.to_int()

    def mesh_hop_encrypt_ct(
        self,
        msg: Optional[bytes],
        next_hop_id: int,
        ttl: int,
        epoch_id: int,
        edge_id: int,
        hop_idx: int,
        slot_seq: int,
        cap_bytes: int,
        qkd_hdr_key: bytes,
        qkd_body_key: bytes,
        local_qrng: Optional[bytes],
        poly_r127: int,
        poly_pad127: int,
    ) -> MeshHopCell:
        if cap_bytes > MAX_MESH_CAP_BYTES:
            raise ValueError(f"cap_bytes {cap_bytes} > {MAX_MESH_CAP_BYTES}")
        if local_qrng is None:
            local_qrng = secrets.token_bytes(4 + cap_bytes)
        out_wire = ctypes.create_string_buffer(4 + cap_bytes)
        out_tag = QKDV3U128(0, 0)
        if msg is None:
            msg_padded = b"\x00" * cap_bytes
            msg_len = 0
            is_real = 0
            nh = 0
            t_val = 0
        else:
            if len(msg) > cap_bytes:
                raise ValueError(f"msg len {len(msg)} > cap {cap_bytes}")
            msg_padded = msg + b"\x00" * (cap_bytes - len(msg))
            msg_len = len(msg)
            is_real = 1
            nh = next_hop_id & 0x7F
            t_val = ttl & 0xF

        consumed = self._lib.qkd_v3_mesh_hop_encrypt_ct(
            out_wire,
            ctypes.byref(out_tag),
            epoch_id,
            edge_id,
            hop_idx,
            slot_seq,
            msg_padded,
            msg_len,
            is_real,
            nh,
            t_val,
            cap_bytes,
            qkd_hdr_key,
            qkd_body_key,
            local_qrng,
            QKDV3U128.from_int(poly_r127),
            QKDV3U128.from_int(poly_pad127),
        )
        return MeshHopCell(
            epoch_id=epoch_id,
            edge_id=edge_id,
            hop_idx=hop_idx,
            slot_seq=slot_seq,
            wire_bytes=out_wire.raw,
            tag127=out_tag.to_int(),
            qkd_enc_bits_consumed=int(consumed),
        )

    def mesh_hop_decrypt_ct(
        self,
        cell: MeshHopCell,
        expected_epoch_id: int,
        expected_edge_id: int,
        expected_hop_idx: int,
        expected_slot_seq: int,
        cap_bytes: int,
        qkd_hdr_key: bytes,
        qkd_body_key: bytes,
        poly_r127: int,
        poly_pad127: int,
    ) -> tuple[bool, Optional[bytes], int, int, int]:
        if len(cell.wire_bytes) != 4 + cap_bytes:
            return False, None, 0, 0, 0
        out_msg = ctypes.create_string_buffer(cap_bytes)
        out_len = ctypes.c_uint32(0)
        out_real = ctypes.c_uint8(0)
        out_nh = ctypes.c_uint8(0)
        out_ttl = ctypes.c_uint8(0)
        out_cons = ctypes.c_size_t(0)

        ok = self._lib.qkd_v3_mesh_hop_decrypt_ct(
            out_msg,
            ctypes.byref(out_len),
            ctypes.byref(out_real),
            ctypes.byref(out_nh),
            ctypes.byref(out_ttl),
            ctypes.byref(out_cons),
            expected_epoch_id,
            expected_edge_id,
            expected_hop_idx,
            expected_slot_seq,
            cell.wire_bytes,
            QKDV3U128.from_int(cell.tag127),
            cap_bytes,
            qkd_hdr_key,
            qkd_body_key,
            QKDV3U128.from_int(poly_r127),
            QKDV3U128.from_int(poly_pad127),
        )
        if ok != 1:
            return False, None, 0, 0, 0
        if out_real.value == 0:
            return True, None, 0, 0, int(out_cons.value)
        return True, out_msg.raw[: out_len.value], int(out_nh.value), int(out_ttl.value), int(out_cons.value)


# =============================================================================
# 3. Directed Multi-Hop QKD Topology & Shortest-Path Routing
# =============================================================================


@dataclass(frozen=True)
class MeshEdgeSpec:
    """Directed QKD fiber span in the multi-hop mesh."""

    edge_id: int
    src: int
    dst: int
    fiber_km: float
    label: str = ""
    preset: DecoyHardwarePreset = field(default_factory=lambda: METRO_SNSPD_1GHZ)


@dataclass
class MeshTopology:
    """Arbitrary directed multi-hop QKD mesh topology with BFS shortest-path forwarding table."""

    nodes: list[int]
    edges: list[MeshEdgeSpec]

    def __post_init__(self) -> None:
        self._edge_by_id: dict[int, MeshEdgeSpec] = {e.edge_id: e for e in self.edges}
        self._adj: dict[int, list[MeshEdgeSpec]] = {n: [] for n in self.nodes}
        for e in self.edges:
            if e.src not in self._adj or e.dst not in self._adj:
                raise ValueError(f"Edge {e} references unknown node")
            if not (1 <= e.src <= 127 and 1 <= e.dst <= 127):
                raise ValueError("Node IDs must be in 1..127 (0 is reserved for local final destination)")
            self._adj[e.src].append(e)

    def shortest_edge_path(self, src: int, dst: int) -> list[MeshEdgeSpec]:
        if src == dst:
            return []
        q: deque[tuple[int, list[MeshEdgeSpec]]] = deque([(src, [])])
        visited = {src}
        while q:
            curr, path = q.popleft()
            for e in self._adj[curr]:
                if e.dst == dst:
                    return path + [e]
                if e.dst not in visited:
                    visited.add(e.dst)
                    q.append((e.dst, path + [e]))
        raise ValueError(f"No directed path from node {src} to node {dst}")

    def next_edge(self, curr: int, dst: int) -> Optional[MeshEdgeSpec]:
        if curr == dst or dst not in self._adj or curr not in self._adj:
            return None
        return self.shortest_edge_path(curr, dst)[0]


def default_metro_5node_topology(preset: DecoyHardwarePreset = METRO_SNSPD_1GHZ) -> MeshTopology:
    """
    Default 5-node heterogeneous metro QKD ring/mesh with published SMF-28 spans:
      - Edge 1 (1 -> 2):  20 km  (Core DC -> Metro West)
      - Edge 2 (2 -> 3):  50 km  (Metro West -> Hospital Hub)
      - Edge 3 (3 -> 4):  85 km  (Hospital Hub -> Gov Relay)
      - Edge 4 (4 -> 5): 110 km  (Gov Relay -> Regional Edge)
      - Edge 5 (5 -> 1): 140 km  (Regional Edge -> Core DC: long-haul bottleneck!)
    """
    return MeshTopology(
        nodes=[1, 2, 3, 4, 5],
        edges=[
            MeshEdgeSpec(1, 1, 2, 20.0, "CoreDC->MetroWest (20km)", preset),
            MeshEdgeSpec(2, 2, 3, 50.0, "MetroWest->Hospital (50km)", preset),
            MeshEdgeSpec(3, 3, 4, 85.0, "Hospital->GovRelay (85km)", preset),
            MeshEdgeSpec(4, 4, 5, 110.0, "GovRelay->Regional (110km)", preset),
            MeshEdgeSpec(5, 5, 1, 140.0, "Regional->CoreDC (140km bottleneck)", preset),
        ],
    )


# =============================================================================
# 4. Live Multi-Hop Asyncio/TCP + mTLS ETSI-014 ElasticMesh-QKD Runner
# =============================================================================


@dataclass(frozen=True)
class MeshMessageRequest:
    """Application message injected into the synchronous mesh at `inject_epoch`."""

    src: int
    dst: int
    payload: bytes
    inject_epoch: int = 0


@dataclass(frozen=True)
class DeliveredMeshMessage:
    """Application message losslessly recovered at its final destination node."""

    dst: int
    payload: bytes
    delivered_epoch: int
    hops_traversed: int


@dataclass
class EdgeMetrics:
    edge_id: int
    src: int
    dst: int
    fiber_km: float
    label: str
    lim_qkd_rate_bps: float
    real_cells_sent: int = 0
    chaff_cells_sent: int = 0
    auth_failures_rejected: int = 0
    elastic_qkd_bits_consumed: int = 0
    deterministic_qkd_bits_required: int = 0
    elastic_starvation_epochs: int = 0
    deterministic_starvation_epochs: int = 0
    elastic_final_reservoir_bits: float = 0.0
    deterministic_final_reservoir_bits: float = 0.0
    reservoir_backpressure_events: int = 0
    mtls_enc_refill_calls: int = 0
    resync_discarded_bits: int = 0
    wire_bytes_sent_total: int = 0
    wire_frame_size_constant: bool = True


@dataclass
class _LiveLinkRuntime:
    spec: MeshEdgeSpec
    profile: OpticalLinkProfile
    tx_sae: str
    rx_sae: str
    master_store: HILKeyStore
    slave_store: HILKeyStore
    master_srv: MTLSETSIKMEServer
    slave_srv: MTLSETSIKMEServer
    master_cli: MTLSETSIKMEClient
    slave_cli: MTLSETSIKMEClient
    poly_r127: int
    pad_slab_tx: bytes
    pad_slab_rx: bytes
    enc_cursor_tx: BitKeyCursor
    enc_cursor_rx: BitKeyCursor
    elastic_reservoir: KeyReservoirState
    deterministic_reservoir: KeyReservoirState
    tx_queue: deque[tuple[bytes, int, int, int]] = field(default_factory=deque)  # (payload, final_dst, ttl, hops_so_far)
    tcp_server: Optional[asyncio.AbstractServer] = None
    tcp_port: int = 0
    rx_inbox: asyncio.Queue = field(default_factory=asyncio.Queue)
    slot_seq: int = 0
    resync_epoch_offset: int = 0
    metrics: EdgeMetrics = field(init=False)

    def __post_init__(self) -> None:
        self.metrics = EdgeMetrics(
            edge_id=self.spec.edge_id,
            src=self.spec.src,
            dst=self.spec.dst,
            fiber_km=self.spec.fiber_km,
            label=self.spec.label,
            lim_qkd_rate_bps=self.profile.key_rate_bps,
        )


# Wire fault injector signature: (epoch_id, edge_id, slot_seq, raw_tcp_frame) -> modified_raw_tcp_frame
WireFaultHook = Callable[[int, int, int, bytes], bytes]


async def run_live_mesh_session(
    topology: Optional[MeshTopology] = None,
    messages: Optional[list[MeshMessageRequest]] = None,
    n_epochs: int = 24,
    cap_bytes: int = 1024,
    epoch_duration_s: float = 0.05,  # 20 epochs/sec physical cadence
    initial_reservoir_seconds: float = 0.25,
    reservoir_cap_bits: float = 5_000_000.0,
    use_c_engine: bool = True,
    require_c_engine: bool = True,
    wire_fault_hook: Optional[WireFaultHook] = None,
) -> dict:
    """
    Execute a live synchronous Multi-Hop Anonymous ElasticMesh-QKD session:
      1. Generates ephemeral ECDSA P-256 X.509 mTLS PKI.
      2. Starts real mutual-TLS ETSI GS QKD 014 KME server pairs for EVERY directed mesh edge.
      3. Fetches session M127 Poly-MAC keys, decoupled MAC pad slabs, and elastic encryption key
         slabs strictly over live HTTPS mTLS ETSI-014 REST calls (verifying zeroization!).
      4. Starts live `asyncio` TCP servers & sockets for EVERY directed mesh edge.
      5. Runs `n_epochs` synchronous fixed-rate opaque epochs where EVERY edge transmits ONE
         fixed-size `(4 + cap_bytes)`-byte encrypted cell + 16-byte M127 tag via Agent 1's
         `libverified_qkd_v3.dylib` (using 128b QKD chaff on idle links, `32 + 8*len + 127`b on real!).
      6. Tracks exact Lim et al. (2014) finite-size optical key reservoir fill/depletion for BOTH
         ElasticMesh-QKD and Standard Deterministic Opaque Mesh on every directed link!
    """
    topo = topology or default_metro_5node_topology()
    msgs = list(messages or [])

    engine: Optional[VerifiedV3CEngine] = None
    if use_c_engine:
        try:
            engine = VerifiedV3CEngine()
        except FileNotFoundError:
            if require_c_engine:
                raise
            engine = None

    backend_name = (
        f"Lean-Verified CT C11 Kernel ({engine.lib_path.name})"
        if engine is not None
        else "Python Reference (Exact ABI Match)"
    )

    t0 = time.perf_counter()

    with tempfile.TemporaryDirectory(prefix="verified_qkd_mesh_mtls_") as td:
        sae_ids: list[str] = []
        for e in topo.edges:
            sae_ids.append(f"SAE-E{e.edge_id}-TX")
            sae_ids.append(f"SAE-E{e.edge_id}-RX")
        pki = generate_ephemeral_mtls_pki(td, sae_ids=sae_ids)

        links: dict[int, _LiveLinkRuntime] = {}
        try:
            # 1. Spin up live mTLS ETSI-014 KMEs & fetch synchronized QKD slabs per directed edge.
            # Initial encryption slab is sized cleanly and dynamically refilled over live mTLS
            # ETSI-014 (`_ensure_enc_key_bits`) whenever remaining cursor bits drop below one cell,
            # so OTP keys are NEVER zero-padded even for arbitrarily heavy multi-epoch real traffic!
            pad_bytes_needed = max(64, ((n_epochs * 16 + 31) // 32) * 32)
            init_enc_bytes = max(512, min(16384, ((4 + cap_bytes) * 2 + 63) // 64 * 64))
            if init_enc_bytes < 4 + cap_bytes + 64:
                init_enc_bytes = ((4 + cap_bytes + 95) // 32) * 32

            def _fetch_mtls_slab(
                m_store: HILKeyStore,
                m_cli: MTLSETSIKMEClient,
                s_cli: MTLSETSIKMEClient,
                tx_sae: str,
                rx_sae: str,
                n_bytes: int,
            ) -> tuple[bytes, bytes]:
                tx_parts: list[bytes] = []
                rx_parts: list[bytes] = []
                rem = n_bytes
                chunk_max = 16_384
                while rem > 0:
                    take = min(rem, chunk_max)
                    # Top up emulated KME pool if test workload exceeds initial seed
                    if m_store.available_bytes() < take:
                        m_store.ingest_bytes(secrets.token_bytes(take))
                    kid, tx_b = m_cli.get_enc_keys(rx_sae, number=1, size=take * 8)[0]
                    _, rx_b = s_cli.get_dec_keys(tx_sae, [kid])[0]
                    assert tx_b == rx_b
                    tx_parts.append(tx_b)
                    rx_parts.append(rx_b)
                    rem -= take
                return b"".join(tx_parts), b"".join(rx_parts)

            def _ensure_enc_key_bits(rt: _LiveLinkRuntime, min_bits: int) -> None:
                while rt.enc_cursor_tx.remaining_bits() < min_bits or rt.enc_cursor_rx.remaining_bits() < min_bits:
                    chunk_bytes = max(4096, ((min_bits + 7) // 8 + 63) // 64 * 64)
                    etx, erx = _fetch_mtls_slab(
                        rt.master_store, rt.master_cli, rt.slave_cli, rt.tx_sae, rt.rx_sae, chunk_bytes
                    )
                    rt.enc_cursor_tx.append_slab(etx)
                    rt.enc_cursor_rx.append_slab(erx)
                    rt.metrics.mtls_enc_refill_calls += 1

            def _hard_resync_disjoint_epoch(rt: _LiveLinkRuntime, min_bytes: int) -> None:
                """Genuine blackout/auth-failure hard resync (`epoch_resync_disjoint_slices`):
                discards the remaining unconsumed tail of the aborted epoch slab and fetches a
                strictly disjoint fresh slab over live mTLS ETSI-014 — ZERO secret-cursor peeking!"""
                rt.resync_epoch_offset += 1
                rt.metrics.resync_discarded_bits += rt.enc_cursor_tx.remaining_bits()
                slab_bytes = max(init_enc_bytes, ((min_bytes + 63) // 64) * 64)
                etx, erx = _fetch_mtls_slab(
                    rt.master_store, rt.master_cli, rt.slave_cli, rt.tx_sae, rt.rx_sae, slab_bytes
                )
                rt.enc_cursor_tx = BitKeyCursor(etx)
                rt.enc_cursor_rx = BitKeyCursor(erx)
                rt.metrics.mtls_enc_refill_calls += 1

            for e in topo.edges:
                profile = OpticalLinkProfile(e.edge_id, e.src, e.dst, e.fiber_km, e.preset)
                tx_sae = f"SAE-E{e.edge_id}-TX"
                rx_sae = f"SAE-E{e.edge_id}-RX"

                m_store = HILKeyStore(
                    kme_id=f"KME-E{e.edge_id}-TX",
                    peer_kme_id=f"KME-E{e.edge_id}-RX",
                    local_sae_id=tx_sae,
                    peer_sae_id=rx_sae,
                    key_size_bits=256,
                    max_key_size=max(16_384 * 8, pad_bytes_needed * 8 + 1024),
                )
                s_store = HILKeyStore(
                    kme_id=f"KME-E{e.edge_id}-RX",
                    peer_kme_id=f"KME-E{e.edge_id}-TX",
                    local_sae_id=rx_sae,
                    peer_sae_id=tx_sae,
                    key_size_bits=256,
                    max_key_size=max(16_384 * 8, pad_bytes_needed * 8 + 1024),
                )

                # Seed KME key pool with cryptographic random material (representing minted QKD pool)
                seed_pool_bytes = 64 + pad_bytes_needed + init_enc_bytes + 256
                m_store.ingest_bytes(secrets.token_bytes(seed_pool_bytes))

                m_srv = MTLSETSIKMEServer(m_store, pki.ca_cert, pki.server_cert, pki.server_key, peer_store=s_store)
                s_srv = MTLSETSIKMEServer(s_store, pki.ca_cert, pki.server_cert, pki.server_key)
                m_srv.start()
                s_srv.start()

                m_cli = MTLSETSIKMEClient(m_srv.base_url, pki.ca_cert, *pki.client_certs[tx_sae])
                s_cli = MTLSETSIKMEClient(s_srv.base_url, pki.ca_cert, *pki.client_certs[rx_sae])

                # Fetch session M127 Poly-MAC key `r` via live mTLS ETSI-014
                r_kid, r_tx = m_cli.get_enc_keys(rx_sae, number=1, size=128)[0]
                _, r_rx = s_cli.get_dec_keys(tx_sae, [r_kid])[0]
                assert r_tx == r_rx
                poly_r127 = _sample_m127_field(r_tx)

                # Fetch decoupled per-slot M127 MAC pad slab via live mTLS ETSI-014
                p_tx, p_rx = _fetch_mtls_slab(m_store, m_cli, s_cli, tx_sae, rx_sae, pad_bytes_needed)

                # Fetch initial bit-granular elastic encryption slab via live mTLS ETSI-014
                enc_tx_slab, enc_rx_slab = _fetch_mtls_slab(m_store, m_cli, s_cli, tx_sae, rx_sae, init_enc_bytes)

                init_bits = min(reservoir_cap_bits, profile.key_rate_bps * initial_reservoir_seconds)
                el_res = KeyReservoirState(e.edge_id, profile.key_rate_bps, reservoir_cap_bits, init_bits)
                det_res = KeyReservoirState(e.edge_id, profile.key_rate_bps, reservoir_cap_bits, init_bits)
                # Deduct reusable session M127 key `r` (127 bits) consistently from both reservoirs
                if el_res.can_consume(127):
                    el_res.try_consume(127)
                if det_res.can_consume(127):
                    det_res.try_consume(127)

                rt = _LiveLinkRuntime(
                    spec=e,
                    profile=profile,
                    tx_sae=tx_sae,
                    rx_sae=rx_sae,
                    master_store=m_store,
                    slave_store=s_store,
                    master_srv=m_srv,
                    slave_srv=s_srv,
                    master_cli=m_cli,
                    slave_cli=s_cli,
                    poly_r127=poly_r127,
                    pad_slab_tx=p_tx,
                    pad_slab_rx=p_rx,
                    enc_cursor_tx=BitKeyCursor(enc_tx_slab),
                    enc_cursor_rx=BitKeyCursor(enc_rx_slab),
                    elastic_reservoir=el_res,
                    deterministic_reservoir=det_res,
                )
                # Reusable session M127 key `r` (127 bits) accounted once per edge
                rt.metrics.elastic_qkd_bits_consumed += 127
                rt.metrics.deterministic_qkd_bits_required += 127
                links[e.edge_id] = rt

            # 2. Start live localhost TCP servers for EVERY directed link
            async def _make_handler(link_rt: _LiveLinkRuntime):
                async def _handle(reader: asyncio.StreamReader, writer: asyncio.StreamWriter) -> None:
                    try:
                        hdr = await reader.readexactly(4)
                        (plen,) = struct.unpack("<I", hdr)
                        body = await reader.readexactly(plen)
                        await link_rt.rx_inbox.put(body)
                    except asyncio.IncompleteReadError:
                        pass
                    finally:
                        writer.close()
                        await writer.wait_closed()
                return _handle

            for rt in links.values():
                srv = await asyncio.start_server(await _make_handler(rt), "127.0.0.1", 0)
                rt.tcp_server = srv
                rt.tcp_port = srv.sockets[0].getsockname()[1]

            # 3. Run synchronous fixed-rate opaque epochs across the entire mesh!
            delivered: list[DeliveredMeshMessage] = []
            # Map pending messages by injection epoch
            inject_by_epoch: dict[int, list[MeshMessageRequest]] = {}
            for m in msgs:
                inject_by_epoch.setdefault(m.inject_epoch, []).append(m)

            # Track exact per-epoch hop count per forwarded payload for telemetry
            # (internal test-harness metadata only; NEVER transmitted on wire!)
            wire_size_expected = 16 + 4 + cap_bytes  # 16B tag + 4B hdr + cap_bytes
            det_bits_per_cell = cap_bytes * 8 + 32 + 127  # Deterministic opaque cell cost

            async def _send_tcp(port: int, frame: bytes) -> None:
                _, writer = await asyncio.open_connection("127.0.0.1", port)
                try:
                    writer.write(frame)
                    await writer.drain()
                finally:
                    writer.close()
                    await writer.wait_closed()

            for epoch_id in range(n_epochs):
                # Inject any new messages scheduled for this epoch onto their first-hop edge
                for req in inject_by_epoch.get(epoch_id, []):
                    first_edge = topo.next_edge(req.src, req.dst)
                    if first_edge is None:
                        delivered.append(DeliveredMeshMessage(req.dst, req.payload, epoch_id, 0))
                    else:
                        path = topo.shortest_edge_path(req.src, req.dst)
                        ttl = min(15, len(path))
                        links[first_edge.edge_id].tx_queue.append((req.payload, req.dst, ttl, 1))

                # Stage A: Every directed edge simultaneously transmits ONE fixed-size opaque cell over TCP!
                send_tasks = []
                epoch_tx_meta: dict[int, tuple[int, int, int, int, int]] = {}
                # edge_id -> (slot_seq, hop_idx, pad127, expected_enc_bits, hops_so_far)

                for edge_id, rt in links.items():
                    # Advance physical Lim et al. (2014) QKD key reservoirs for this epoch tick
                    rt.elastic_reservoir.tick_mint(epoch_duration_s)
                    rt.deterministic_reservoir.tick_mint(epoch_duration_s)

                    slot_seq = rt.slot_seq
                    hop_idx = epoch_id & 0xFFFF  # Strictly public epoch phase (zero leakage!)
                    pad127_tx = _sample_m127_field(rt.pad_slab_tx[slot_seq * 16 : (slot_seq + 1) * 16])

                    # Check whether a real cell is queued AND elastic reservoir can fund it;
                    # otherwise emit 128-bit elastic chaff (graceful backpressure!).
                    payload_to_send: Optional[bytes] = None
                    hdr_next_hop = 0
                    hdr_ttl = 0
                    hops_so_far = 0

                    if rt.tx_queue:
                        cand_payload, cand_dst, cand_ttl, cand_hops = rt.tx_queue[0]
                        need_bits = 32 + 8 * len(cand_payload) + 127
                        if rt.elastic_reservoir.can_consume(need_bits):
                            rt.elastic_reservoir.try_consume(need_bits)
                            rt.tx_queue.popleft()
                            payload_to_send = cand_payload
                            # 0 = local final destination if this edge reaches `cand_dst`!
                            hdr_next_hop = 0 if rt.spec.dst == cand_dst else cand_dst
                            hdr_ttl = cand_ttl
                            hops_so_far = cand_hops
                            rt.metrics.real_cells_sent += 1
                        else:
                            # Elastic backpressure: keep message queued, emit 128b chaff without
                            # spuriously incrementing starvation_epochs unless even 128b chaff fails!
                            rt.metrics.reservoir_backpressure_events += 1
                            rt.elastic_reservoir.try_consume(128)
                            rt.metrics.chaff_cells_sent += 1
                    else:
                        rt.elastic_reservoir.try_consume(128)
                        rt.metrics.chaff_cells_sent += 1

                    # Deterministic opaque baseline MUST burn `det_bits_per_cell` on EVERY edge EVERY epoch!
                    rt.deterministic_reservoir.try_consume(det_bits_per_cell)
                    rt.metrics.deterministic_qkd_bits_required += det_bits_per_cell

                    # Dynamically refill synchronized encryption slab via live mTLS ETSI-014 if needed
                    _ensure_enc_key_bits(rt, (4 + cap_bytes) * 8)
                    key_slice = rt.enc_cursor_tx.peek_bytes(4 + cap_bytes)
                    k_hdr_tx, k_body_tx = key_slice[:4], key_slice[4:]
                    qrng = secrets.token_bytes(4 + cap_bytes)

                    if engine is not None:
                        cell = engine.mesh_hop_encrypt_ct(
                            payload_to_send,
                            hdr_next_hop,
                            hdr_ttl,
                            epoch_id,
                            edge_id,
                            hop_idx,
                            slot_seq,
                            cap_bytes,
                            k_hdr_tx,
                            k_body_tx,
                            qrng,
                            rt.poly_r127,
                            pad127_tx,
                        )
                    else:
                        cell = mesh_hop_encrypt_py(
                            payload_to_send,
                            hdr_next_hop,
                            hdr_ttl,
                            epoch_id,
                            edge_id,
                            hop_idx,
                            slot_seq,
                            cap_bytes,
                            k_hdr_tx,
                            k_body_tx,
                            qrng,
                            rt.poly_r127,
                            pad127_tx,
                        )

                    rt.enc_cursor_tx.advance_bits(cell.qkd_enc_bits_consumed)
                    rt.metrics.elastic_qkd_bits_consumed += cell.qkd_enc_bits_consumed + 127

                    raw_tcp = cell.serialize_tcp()
                    if len(raw_tcp) - 4 != wire_size_expected:
                        rt.metrics.wire_frame_size_constant = False
                    rt.metrics.wire_bytes_sent_total += len(raw_tcp)

                    if wire_fault_hook is not None:
                        raw_tcp = wire_fault_hook(epoch_id, edge_id, slot_seq, raw_tcp)

                    epoch_tx_meta[edge_id] = (slot_seq, hop_idx, pad127_tx, cell.qkd_enc_bits_consumed, hops_so_far)
                    send_tasks.append(_send_tcp(rt.tcp_port, raw_tcp))

                await asyncio.gather(*send_tasks)

                # Stage B: Every destination node receives, verifies M127 AAD, decrypts & forwards!
                next_epoch_forwards: list[tuple[int, bytes, int, int, int]] = []
                for edge_id, rt in links.items():
                    slot_seq, hop_idx, _, tx_cons, hops_so_far = epoch_tx_meta[edge_id]
                    raw_payload = await asyncio.wait_for(rt.rx_inbox.get(), timeout=5.0)
                    rx_cell = MeshHopCell.deserialize_tcp_payload(raw_payload, epoch_id, edge_id, hop_idx, slot_seq)

                    pad127_rx = _sample_m127_field(rt.pad_slab_rx[slot_seq * 16 : (slot_seq + 1) * 16])
                    key_slice_rx = rt.enc_cursor_rx.peek_bytes(4 + cap_bytes)
                    k_hdr_rx, k_body_rx = key_slice_rx[:4], key_slice_rx[4:]

                    if engine is not None:
                        ok, dec_msg, nh_id, dec_ttl, rx_cons = engine.mesh_hop_decrypt_ct(
                            rx_cell,
                            epoch_id,
                            edge_id,
                            hop_idx,
                            slot_seq,
                            cap_bytes,
                            k_hdr_rx,
                            k_body_rx,
                            rt.poly_r127,
                            pad127_rx,
                        )
                    else:
                        ok, dec_msg, nh_id, dec_ttl, rx_cons = mesh_hop_decrypt_py(
                            rx_cell,
                            epoch_id,
                            edge_id,
                            hop_idx,
                            slot_seq,
                            cap_bytes,
                            k_hdr_rx,
                            k_body_rx,
                            rt.poly_r127,
                            pad127_rx,
                        )

                    rt.slot_seq += 1
                    if not ok:
                        rt.metrics.auth_failures_rejected += 1
                        # Genuine blackout/auth-failure hard-resync (`epoch_resync_disjoint_slices`):
                        # discard the remaining tail of the aborted epoch slab and install a fresh
                        # disjoint key slab over live mTLS ETSI-014 (no secret-cursor peeking!).
                        _hard_resync_disjoint_epoch(rt, 4 + cap_bytes + 64)
                        continue

                    rt.enc_cursor_rx.advance_bits(rx_cons)

                    if dec_msg is not None:
                        if nh_id == 0 or nh_id == rt.spec.dst:
                            delivered.append(
                                DeliveredMeshMessage(
                                    dst=rt.spec.dst,
                                    payload=dec_msg,
                                    delivered_epoch=epoch_id,
                                    hops_traversed=hops_so_far,
                                )
                            )
                        elif dec_ttl > 1:
                            out_edge = topo.next_edge(rt.spec.dst, nh_id)
                            if out_edge is not None:
                                next_epoch_forwards.append(
                                    (out_edge.edge_id, dec_msg, nh_id, dec_ttl - 1, hops_so_far + 1)
                                )

                for out_eid, f_msg, f_dst, f_ttl, f_hops in next_epoch_forwards:
                    links[out_eid].tx_queue.append((f_msg, f_dst, f_ttl, f_hops))

            elapsed_s = time.perf_counter() - t0

            # Collect final metrics per edge
            edge_reports: list[dict] = []
            total_elastic_bits = 0
            total_det_bits = 0
            total_el_starv = 0
            total_det_starv = 0
            total_auth_rej = 0
            all_wire_constant = True

            for edge_id in sorted(links.keys()):
                rt = links[edge_id]
                rt.metrics.elastic_starvation_epochs = rt.elastic_reservoir.starvation_epochs
                rt.metrics.deterministic_starvation_epochs = rt.deterministic_reservoir.starvation_epochs
                rt.metrics.elastic_final_reservoir_bits = round(rt.elastic_reservoir.available_bits, 1)
                rt.metrics.deterministic_final_reservoir_bits = round(rt.deterministic_reservoir.available_bits, 1)

                total_elastic_bits += rt.metrics.elastic_qkd_bits_consumed
                total_det_bits += rt.metrics.deterministic_qkd_bits_required
                total_el_starv += rt.metrics.elastic_starvation_epochs
                total_det_starv += rt.metrics.deterministic_starvation_epochs
                total_auth_rej += rt.metrics.auth_failures_rejected
                all_wire_constant = all_wire_constant and rt.metrics.wire_frame_size_constant

                edge_reports.append(
                    {
                        "edge_id": rt.metrics.edge_id,
                        "src": rt.metrics.src,
                        "dst": rt.metrics.dst,
                        "fiber_km": rt.metrics.fiber_km,
                        "label": rt.metrics.label,
                        "lim_qkd_rate_kbps": round(rt.metrics.lim_qkd_rate_bps / 1e3, 2),
                        "real_cells_sent": rt.metrics.real_cells_sent,
                        "chaff_cells_sent": rt.metrics.chaff_cells_sent,
                        "auth_failures_rejected": rt.metrics.auth_failures_rejected,
                        "elastic_qkd_bits": rt.metrics.elastic_qkd_bits_consumed,
                        "deterministic_qkd_bits": rt.metrics.deterministic_qkd_bits_required,
                        "key_savings_pct": round(
                            100.0
                            * (rt.metrics.deterministic_qkd_bits_required - rt.metrics.elastic_qkd_bits_consumed)
                            / max(1, rt.metrics.deterministic_qkd_bits_required),
                            2,
                        ),
                        "elastic_starvation_epochs": rt.metrics.elastic_starvation_epochs,
                        "deterministic_starvation_epochs": rt.metrics.deterministic_starvation_epochs,
                        "elastic_final_reservoir_bits": rt.metrics.elastic_final_reservoir_bits,
                        "deterministic_final_reservoir_bits": rt.metrics.deterministic_final_reservoir_bits,
                    }
                )

            return {
                "protocol": "ElasticMesh-QKD v3 (Live Asyncio TCP + mTLS ETSI-014 + Lim 2014 Optical Model)",
                "backend": backend_name,
                "is_simulated_optical_model": True,
                "nodes": len(topo.nodes),
                "directed_edges": len(topo.edges),
                "epochs": n_epochs,
                "cap_bytes": cap_bytes,
                "epoch_duration_s": epoch_duration_s,
                "wall_clock_seconds": round(elapsed_s, 4),
                "messages_sent": len(msgs),
                "messages_delivered": len(delivered),
                "delivered": delivered,
                "all_wire_frames_constant_size": all_wire_constant,
                "constant_wire_frame_bytes": 4 + cap_bytes + 16,
                "total_elastic_qkd_bits": total_elastic_bits,
                "total_deterministic_qkd_bits": total_det_bits,
                "mesh_key_reduction_x": round(total_det_bits / max(1, total_elastic_bits), 2),
                "mesh_key_savings_pct": round(
                    100.0 * (total_det_bits - total_elastic_bits) / max(1, total_det_bits), 2
                ),
                "total_elastic_starvation_epochs": total_el_starv,
                "total_deterministic_starvation_epochs": total_det_starv,
                "total_auth_failures_rejected": total_auth_rej,
                "edges": edge_reports,
            }
        finally:
            for rt in links.values():
                if rt.tcp_server is not None:
                    rt.tcp_server.close()
                    await rt.tcp_server.wait_closed()
                rt.master_srv.stop()
                rt.slave_srv.stop()
                rt.master_store.zeroize_all()
                rt.slave_store.zeroize_all()
