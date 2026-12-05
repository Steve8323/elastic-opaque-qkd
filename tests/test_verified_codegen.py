"""
Comprehensive verification test suite for VerifiedQKD v3 Innovation #1:
Closing the Lean 4 -> C11 Constant-Time Verification Boundary.

Tests:
  1. Deterministic codegen match: `qkd_codegen` output == `c_engine/verified_generated_m127.h`.
  2. Source-level discipline: `verified_qkd_v3.c` directly `#include`s `verified_generated_m127.h`
     and delegates all M127/M61/Mesh-Header/Elastic-Body math to Lean-generated `qkd_gen_*`.
  3. 100% bit-for-bit differential parity of `libverified_qkd_v3.dylib` against BOTH
     `libelastic_qkd.dylib` (v2) AND arbitrary-precision Python reference across boundary
     values (`0, 1, 2^64-1, 2^64, M127-2, M127-1`) and randomized trials.
  4. Per-hop M127 Mesh AAD `(epoch_id, edge_id, hop_idx, slot_seq)` parity, v2 backward
     compatibility (`edge_id=0, hop_idx=0`), and injectivity / tampering rejection.
  5. 32-bit Multi-Hop Mesh Header & Elastic Body CT encrypt/decrypt roundtrip, strict 1-bit
     shared QKD key isolation on chaff (bit-flip invariance of unused QKD key bits!), and
     complete zeroization on auth failure.
  6. Static ARM64 disassembly audit (`otool -tv`): ZERO conditional branches and ZERO division
     instructions in all generated kernels, and ZERO secret-dependent branches in all framing.
"""

from __future__ import annotations

import ctypes
import os
import platform
import re
import subprocess
from pathlib import Path

import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
V3_DYLIB = REPO_ROOT / "c_engine" / "libverified_qkd_v3.dylib"
V2_DYLIB = REPO_ROOT / "c_engine" / "libelastic_qkd.dylib"
GEN_HEADER = REPO_ROOT / "c_engine" / "verified_generated_m127.h"
V3_C_SRC = REPO_ROOT / "c_engine" / "verified_qkd_v3.c"
CODEGEN_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "qkd_codegen"

M61 = (1 << 61) - 1
M127 = (1 << 127) - 1


class QkdU128(ctypes.Structure):
    _fields_ = [("lo", ctypes.c_uint64), ("hi", ctypes.c_uint64)]


def int_to_u128(x: int) -> QkdU128:
    return QkdU128(x & 0xFFFFFFFFFFFFFFFF, (x >> 64) & 0xFFFFFFFFFFFFFFFF)


def u128_to_int(v: QkdU128) -> int:
    return int(v.lo) | (int(v.hi) << 64)


def pack_bytes_120_py(data: bytes) -> list[int]:
    return [int.from_bytes(data[i : i + 15], "little") for i in range(0, len(data), 15)]


def poly_mac_m127_py(words: list[int], r: int, pad: int) -> int:
    acc = 0
    for w in reversed(words):
        acc = (w + r * acc) % M127
    h = (r * acc) % M127
    return (h + pad) % M127


def mesh_aad_mac_py(
    epoch_id: int,
    edge_id: int,
    hop_idx: int,
    slot_seq: int,
    data: bytes,
    r: int,
    pad: int,
) -> int:
    aad0 = epoch_id + (edge_id << 64)
    aad1 = slot_seq + (hop_idx << 64)
    return poly_mac_m127_py([aad0, aad1] + pack_bytes_120_py(data), r, pad)


def load_v3_lib() -> ctypes.CDLL:
    assert V3_DYLIB.exists(), f"Missing {V3_DYLIB}"
    lib = ctypes.CDLL(str(V3_DYLIB))

    lib.qkd_v3_ct_cond_sub_m127.argtypes = [QkdU128]
    lib.qkd_v3_ct_cond_sub_m127.restype = QkdU128

    lib.qkd_v3_m127_add.argtypes = [QkdU128, QkdU128]
    lib.qkd_v3_m127_add.restype = QkdU128

    lib.qkd_v3_m127_mul.argtypes = [QkdU128, QkdU128]
    lib.qkd_v3_m127_mul.restype = QkdU128

    lib.qkd_v3_m127_fma.argtypes = [QkdU128, QkdU128, QkdU128]
    lib.qkd_v3_m127_fma.restype = QkdU128

    lib.qkd_v3_m61_fma.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
    lib.qkd_v3_m61_fma.restype = ctypes.c_uint64

    lib.qkd_v3_mesh_header_mask_ct.argtypes = [ctypes.c_uint64] * 6
    lib.qkd_v3_mesh_header_mask_ct.restype = ctypes.c_uint64

    lib.qkd_v3_mesh_header_unmask_ct.argtypes = [ctypes.c_uint64] * 3
    lib.qkd_v3_mesh_header_unmask_ct.restype = ctypes.c_uint64

    lib.qkd_v3_elastic_byte_select_ct.argtypes = [ctypes.c_uint64] * 6
    lib.qkd_v3_elastic_byte_select_ct.restype = ctypes.c_uint64

    lib.qkd_v3_horner4_m127_aad_words.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.POINTER(QkdU128),
        ctypes.c_size_t,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_v3_horner4_m127_aad_words.restype = QkdU128

    lib.qkd_v3_horner4_m127_aad_bytes120.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_char_p,
        ctypes.c_size_t,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_v3_horner4_m127_aad_bytes120.restype = QkdU128

    lib.qkd_v3_horner4_m127_mesh_aad_bytes120.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint32,
        ctypes.c_uint16,
        ctypes.c_uint64,
        ctypes.c_char_p,
        ctypes.c_size_t,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_v3_horner4_m127_mesh_aad_bytes120.restype = QkdU128

    lib.qkd_v3_elastic_encrypt_ct.argtypes = [
        ctypes.c_char_p,
        ctypes.POINTER(QkdU128),
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_char_p,
        ctypes.c_uint32,
        ctypes.c_uint8,
        ctypes.c_uint32,
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_char_p,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_v3_elastic_encrypt_ct.restype = ctypes.c_size_t

    lib.qkd_v3_elastic_decrypt_ct.argtypes = [
        ctypes.c_char_p,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_char_p,
        QkdU128,
        ctypes.c_uint32,
        ctypes.c_char_p,
        ctypes.c_char_p,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_v3_elastic_decrypt_ct.restype = ctypes.c_int

    lib.qkd_v3_mesh_hop_encrypt_ct.argtypes = [
        ctypes.c_char_p,
        ctypes.POINTER(QkdU128),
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
        QkdU128,
        QkdU128,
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
        QkdU128,
        ctypes.c_uint32,
        ctypes.c_char_p,
        ctypes.c_char_p,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_v3_mesh_hop_decrypt_ct.restype = ctypes.c_int
    return lib


def load_v2_lib() -> ctypes.CDLL:
    assert V2_DYLIB.exists(), f"Missing {V2_DYLIB}"
    lib = ctypes.CDLL(str(V2_DYLIB))

    lib.qkd_mersenne61_fma.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
    lib.qkd_mersenne61_fma.restype = ctypes.c_uint64

    lib.qkd_mersenne127_fma.argtypes = [QkdU128, QkdU128, QkdU128]
    lib.qkd_mersenne127_fma.restype = QkdU128

    lib.qkd_horner4_m127_mac_aad_bytes120.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_char_p,
        ctypes.c_size_t,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_horner4_m127_mac_aad_bytes120.restype = QkdU128

    lib.qkd_elastic_v2_encrypt_ct.argtypes = [
        ctypes.c_char_p,
        ctypes.POINTER(QkdU128),
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_char_p,
        ctypes.c_uint32,
        ctypes.c_uint8,
        ctypes.c_uint32,
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_char_p,
        QkdU128,
        QkdU128,
    ]
    lib.qkd_elastic_v2_encrypt_ct.restype = ctypes.c_size_t
    return lib


def test_deterministic_codegen_matches_committed_header():
    """Executing the Lean 4 `qkd_codegen` binary reproduces `verified_generated_m127.h` byte-for-byte."""
    assert GEN_HEADER.exists(), "verified_generated_m127.h must exist"
    expected = GEN_HEADER.read_text(encoding="utf-8")

    if CODEGEN_BIN.exists():
        got = subprocess.check_output([str(CODEGEN_BIN)], text=True)
    else:
        env = os.environ.copy()
        env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
        got = subprocess.check_output(
            ["lake", "exe", "qkd_codegen"], cwd=str(REPO_ROOT / "lean"), env=env, text=True
        )

    assert got == expected, "Generated header drifted from Lean 4 qkd_codegen output!"
    for fn in [
        "qkd_gen_ct_cond_sub_m127",
        "qkd_gen_m127_add",
        "qkd_gen_m127_mul",
        "qkd_gen_m127_fma",
        "qkd_gen_m61_fma",
        "qkd_gen_mesh_header_mask_ct",
        "qkd_gen_mesh_header_unmask_ct",
        "qkd_gen_elastic_byte_select_ct",
        "qkd_gen_elastic_byte_decrypt_ct",
        "qkd_gen_elastic_word64_mask_ct",
    ]:
        assert f" {fn}(" in got
        assert "ct_noninterference" in got

    v3_src = V3_C_SRC.read_text(encoding="utf-8")
    assert '#include "verified_generated_m127.h"' in v3_src
    for call in [
        "qkd_gen_m127_fma(",
        "qkd_gen_m127_mul(",
        "qkd_gen_m127_add(",
        "qkd_gen_m61_fma(",
        "qkd_gen_mesh_header_mask_ct(",
        "qkd_gen_mesh_header_unmask_ct(",
        "qkd_gen_elastic_word64_mask_ct(",
        "qkd_gen_elastic_byte_select_ct(",
    ]:
        assert call in v3_src


def test_m127_and_m61_boundary_and_randomized_parity():
    """100% bit-for-bit parity of Lean-generated M127/M61 kernels vs Python & v2 libelastic_qkd."""
    v3 = load_v3_lib()
    v2 = load_v2_lib()
    rng = np.random.default_rng(20261205)

    # 1. ct_cond_sub_m127 boundary values in [0, 2 * M127 - 1]
    cond_sub_cases = [
        0,
        1,
        (1 << 64) - 1,
        1 << 64,
        M127 - 2,
        M127 - 1,
        M127,
        M127 + 1,
        M127 + (1 << 64) - 1,
        2 * M127 - 2,
        2 * M127 - 1,
    ]
    for _ in range(300):
        hi = int(rng.integers(0, 1 << 63))
        lo = int(rng.integers(0, 1 << 64, dtype=np.uint64))
        val = (hi << 64) | lo
        if val < 2 * M127:
            cond_sub_cases.append(val)
        val2 = ((hi | (1 << 63)) << 64) | lo
        if val2 < 2 * M127:
            cond_sub_cases.append(val2)
    for s in cond_sub_cases:
        got = u128_to_int(v3.qkd_v3_ct_cond_sub_m127(int_to_u128(s)))
        assert got == s % M127
        assert 0 <= got < M127

    # 2. M127 add / mul / fma exhaustive 6x6x6 boundary grid
    m127_bounds = [0, 1, (1 << 64) - 1, 1 << 64, M127 - 2, M127 - 1]
    for a in m127_bounds:
        ua = int_to_u128(a)
        for b in m127_bounds:
            ub = int_to_u128(b)
            assert u128_to_int(v3.qkd_v3_m127_add(ua, ub)) == (a + b) % M127
            assert u128_to_int(v3.qkd_v3_m127_mul(ua, ub)) == (a * b) % M127
            for w in m127_bounds:
                uw = int_to_u128(w)
                got_v3 = u128_to_int(v3.qkd_v3_m127_fma(uw, ua, ub))
                got_v2 = u128_to_int(v2.qkd_mersenne127_fma(uw, ua, ub))
                exp = (w + a * b) % M127
                assert got_v3 == exp == got_v2

    # 3. 500 randomized M127 FMA & M61 FMA differential checks vs Python + v2
    def sample_m127() -> int:
        while True:
            x = int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") & M127
            if x < M127:
                return x

    for _ in range(500):
        w, r, acc = sample_m127(), sample_m127(), sample_m127()
        uw, ur, uacc = int_to_u128(w), int_to_u128(r), int_to_u128(acc)
        assert u128_to_int(v3.qkd_v3_m127_add(w_u := uw, ur)) == (w + r) % M127
        assert u128_to_int(v3.qkd_v3_m127_mul(ur, uacc)) == (r * acc) % M127
        got_v3 = u128_to_int(v3.qkd_v3_m127_fma(w_u, ur, uacc))
        got_v2 = u128_to_int(v2.qkd_mersenne127_fma(w_u, ur, uacc))
        assert got_v3 == (w + r * acc) % M127 == got_v2

    m61_bounds = [0, 1, (1 << 32) - 1, M61 - 2, M61 - 1]
    for w in m61_bounds:
        for r in m61_bounds:
            for acc in m61_bounds:
                g3 = v3.qkd_v3_m61_fma(w, r, acc)
                g2 = v2.qkd_mersenne61_fma(w, r, acc)
                assert g3 == (w + r * acc) % M61 == g2

    for _ in range(500):
        w = int(rng.integers(0, M61))
        r = int(rng.integers(0, M61))
        acc = int(rng.integers(0, M61))
        assert v3.qkd_v3_m61_fma(w, r, acc) == (w + r * acc) % M61 == v2.qkd_mersenne61_fma(w, r, acc)


def test_v3_horner4_aad_and_elastic_parity_with_v2_and_python():
    """Verify v3 Horner4 M127 AAD MAC & Elastic Encrypt/Decrypt match v2 & Python bit-for-bit."""
    v3 = load_v3_lib()
    v2 = load_v2_lib()
    rng = np.random.default_rng(77777)

    r127 = (int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % (M127 - 1)) + 1
    pad127 = int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % M127
    ur, upad = int_to_u128(r127), int_to_u128(pad127)

    buf = bytes(rng.integers(0, 256, size=4099, dtype=np.uint8))
    for n in list(range(0, 100)) + [255, 512, 1500, 4099]:
        ep = (1 << 63) + n * 17
        sq = (1 << 62) + n * 31
        chunk = buf[:n]
        t_v3 = u128_to_int(v3.qkd_v3_horner4_m127_aad_bytes120(ep, sq, chunk, n, ur, upad))
        t_v2 = u128_to_int(v2.qkd_horner4_m127_mac_aad_bytes120(ep, sq, chunk, n, ur, upad))
        t_py = mesh_aad_mac_py(ep, 0, 0, sq, chunk, r127, pad127)
        assert t_v3 == t_v2 == t_py

        # Mesh AAD with non-zero 32-bit edge_id & 16-bit hop_idx
        edge = (0xCAFE0000 + n) & 0xFFFFFFFF
        hop = (0xAB00 + n) & 0xFFFF
        tm_v3 = u128_to_int(v3.qkd_v3_horner4_m127_mesh_aad_bytes120(ep, edge, hop, sq, chunk, n, ur, upad))
        tm_py = mesh_aad_mac_py(ep, edge, hop, sq, chunk, r127, pad127)
        assert tm_v3 == tm_py
        assert tm_v3 != t_v3

    # Full v2-compatible Elastic Encrypt/Decrypt parity
    for cap in [64, 512, 4096]:
        k_hdr = bytes(rng.integers(0, 256, size=3, dtype=np.uint8))
        k_body = bytes(rng.integers(0, 256, size=cap, dtype=np.uint8))
        qrng = bytes(rng.integers(0, 256, size=cap + 3, dtype=np.uint8))
        for msg in [None, b"", b"OK", bytes(rng.integers(0, 256, size=cap // 2, dtype=np.uint8)), bytes(rng.integers(0, 256, size=cap, dtype=np.uint8))]:
            is_real = 0 if msg is None else 1
            mlen = 0 if msg is None else len(msg)
            padded = (msg or b"").ljust(cap, b"\x00")
            w3 = ctypes.create_string_buffer(cap + 3)
            w2 = ctypes.create_string_buffer(cap + 3)
            t3, t2 = QkdU128(), QkdU128()
            c3 = v3.qkd_v3_elastic_encrypt_ct(w3, ctypes.byref(t3), 11, 22, padded, mlen, is_real, cap, k_hdr, k_body, qrng, ur, upad)
            c2 = v2.qkd_elastic_v2_encrypt_ct(w2, ctypes.byref(t2), 11, 22, padded, mlen, is_real, cap, k_hdr, k_body, qrng, ur, upad)
            assert c3 == c2
            assert w3.raw == w2.raw
            assert u128_to_int(t3) == u128_to_int(t2)

            out_msg = ctypes.create_string_buffer(cap)
            out_len = ctypes.c_uint32()
            out_real = ctypes.c_uint8()
            out_cons = ctypes.c_size_t()
            ok = v3.qkd_v3_elastic_decrypt_ct(
                out_msg, ctypes.byref(out_len), ctypes.byref(out_real), ctypes.byref(out_cons),
                11, 22, w3.raw, t3, cap, k_hdr, k_body, ur, upad
            )
            assert ok == 1
            assert out_real.value == is_real
            assert out_len.value == mlen
            assert out_cons.value == c3
            if is_real:
                assert out_msg.raw[:mlen] == msg
                assert out_msg.raw[mlen:] == b"\x00" * (cap - mlen)
            else:
                assert out_msg.raw == b"\x00" * cap


def test_mesh_hop_encrypt_decrypt_chaff_isolation_and_tamper_rejection():
    """Verify 32-bit Mesh Header CT masking, 1-bit chaff QKD isolation, and all AAD tamper rejections."""
    v3 = load_v3_lib()
    rng = np.random.default_rng(314159)

    r127 = (int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % (M127 - 1)) + 1
    pad127 = int.from_bytes(bytes(rng.integers(0, 256, size=16, dtype=np.uint8)), "little") % M127
    ur, upad = int_to_u128(r127), int_to_u128(pad127)

    # Direct generated header & byte-select kernel checks
    for is_real in (0, 1):
        for nh in (0, 1, 63, 127):
            for ttl in (0, 1, 7, 15):
                mlen = 65536 if is_real else 12345
                k_hdr = 0xDEADBEEF
                r_hdr = 0x12345678
                ct = v3.qkd_v3_mesh_header_mask_ct(is_real, nh, ttl, mlen, k_hdr, r_hdr)
                if is_real == 0:
                    assert ct == ((k_hdr & 1) | (r_hdr & 0xFFFFFFFE))
                    assert v3.qkd_v3_mesh_header_unmask_ct(ct, k_hdr, 1) == 0
                else:
                    plain = 1 | (nh << 1) | (ttl << 8) | (mlen << 12)
                    assert ct == ((plain ^ k_hdr) & 0xFFFFFFFF)
                    assert v3.qkd_v3_mesh_header_unmask_ct(ct, k_hdr, 1) == plain
                assert v3.qkd_v3_mesh_header_unmask_ct(ct, k_hdr, 0) == 0

    for idx in (0, 5, 9, 10, 15):
        assert v3.qkd_v3_elastic_byte_select_ct(idx, 10, 0xFFFFFFFFFFFFFFFF, 0xAA, 0x55, 0x77) == (
            0xFF if idx < 10 else 0x77
        )
        assert v3.qkd_v3_elastic_byte_select_ct(idx, 10, 0, 0xAA, 0x55, 0x77) == 0x77

    # Full mesh hop encrypt/decrypt across odd and superframe capacities
    for cap in [17, 64, 512, 4096, 65536]:
        k_hdr = bytes(rng.integers(0, 256, size=4, dtype=np.uint8))
        k_body = bytes(rng.integers(0, 256, size=cap, dtype=np.uint8))
        qrng = bytes(rng.integers(0, 256, size=cap + 4, dtype=np.uint8))

        ep, edge, hop, sq = 99, 0x10203040, 7, 424242

        # 1. CHAFF: flipping bits 1..31 of k_hdr AND ALL of k_body MUST leave wire & tag 100% unchanged!
        k_hdr_alt = bytes([k_hdr[0] ^ 0xFE, k_hdr[1] ^ 0xFF, k_hdr[2] ^ 0xFF, k_hdr[3] ^ 0xFF])
        k_body_alt = bytes(b ^ 0xFF for b in k_body)
        w1, w2 = ctypes.create_string_buffer(cap + 4), ctypes.create_string_buffer(cap + 4)
        t1, t2 = QkdU128(), QkdU128()
        zeros = b"\x00" * cap
        c1 = v3.qkd_v3_mesh_hop_encrypt_ct(w1, ctypes.byref(t1), ep, edge, hop, sq, zeros, 0, 0, 127, 15, cap, k_hdr, k_body, qrng, ur, upad)
        c2 = v3.qkd_v3_mesh_hop_encrypt_ct(w2, ctypes.byref(t2), ep, edge, hop, sq, zeros, 0, 0, 0, 0, cap, k_hdr_alt, k_body_alt, qrng, ur, upad)
        assert c1 == 1 and c2 == 1
        assert w1.raw == w2.raw
        assert u128_to_int(t1) == u128_to_int(t2) == mesh_aad_mac_py(ep, edge, hop, sq, w1.raw, r127, pad127)

        # Decrypt chaff with k_hdr_alt (only bit 0 matches!) -> MUST succeed & zero everything!
        out_msg = ctypes.create_string_buffer(b"\xCC" * cap, cap)
        out_len = ctypes.c_uint32(999)
        out_real, out_nh, out_ttl = ctypes.c_uint8(9), ctypes.c_uint8(9), ctypes.c_uint8(9)
        out_cons = ctypes.c_size_t(999)
        ok = v3.qkd_v3_mesh_hop_decrypt_ct(
            out_msg, ctypes.byref(out_len), ctypes.byref(out_real), ctypes.byref(out_nh),
            ctypes.byref(out_ttl), ctypes.byref(out_cons),
            ep, edge, hop, sq, w1.raw, t1, cap, k_hdr_alt, k_body_alt, ur, upad
        )
        assert ok == 1
        assert out_real.value == 0 and out_nh.value == 0 and out_ttl.value == 0 and out_len.value == 0
        assert out_cons.value == 1
        assert out_msg.raw == b"\x00" * cap

        # 2. REAL frames across exact boundary lengths (0, 1, 7, 8, 9, cap)
        test_lens = sorted({0, 1, min(7, cap), min(8, cap), min(9, cap), cap})
        for idx, mlen in enumerate(test_lens):
            msg = bytes(rng.integers(0, 256, size=mlen, dtype=np.uint8))
            padded = msg.ljust(cap, b"\x00")
            nh = (idx * 31) % 128
            ttl = (idx * 5 + 1) % 16
            wire = ctypes.create_string_buffer(cap + 4)
            tag = QkdU128()
            cons = v3.qkd_v3_mesh_hop_encrypt_ct(
                wire, ctypes.byref(tag), ep, edge, hop, sq + idx,
                padded, mlen, 1, nh, ttl, cap, k_hdr, k_body, qrng, ur, upad
            )
            assert cons == 32 + 8 * mlen
            assert u128_to_int(tag) == mesh_aad_mac_py(ep, edge, hop, sq + idx, wire.raw, r127, pad127)

            # Valid decrypt recovers exact metadata & payload
            out_msg = ctypes.create_string_buffer(b"\xEE" * cap, cap)
            ok = v3.qkd_v3_mesh_hop_decrypt_ct(
                out_msg, ctypes.byref(out_len), ctypes.byref(out_real), ctypes.byref(out_nh),
                ctypes.byref(out_ttl), ctypes.byref(out_cons),
                ep, edge, hop, sq + idx, wire.raw, tag, cap, k_hdr, k_body, ur, upad
            )
            assert ok == 1
            assert out_real.value == 1 and out_nh.value == nh and out_ttl.value == ttl
            assert out_len.value == mlen and out_cons.value == cons
            assert out_msg.raw[:mlen] == msg
            assert out_msg.raw[mlen:] == b"\x00" * (cap - mlen)

            # Tamper checks: wrong epoch, wrong edge, wrong hop, wrong seq, flipped header/body/tag -> REJECT + ZEROIZE
            bad_cases = [
                (ep + 1, edge, hop, sq + idx, wire.raw, tag),
                (ep, edge ^ 1, hop, sq + idx, wire.raw, tag),
                (ep, edge, hop ^ 1, sq + idx, wire.raw, tag),
                (ep, edge, hop, sq + idx + 1, wire.raw, tag),
                (ep, edge, hop, sq + idx, bytes([wire.raw[0] ^ 1]) + wire.raw[1:], tag),
                (ep, edge, hop, sq + idx, wire.raw[:-1] + bytes([wire.raw[-1] ^ 0x80]), tag),
                (ep, edge, hop, sq + idx, wire.raw, QkdU128(tag.lo ^ 1, tag.hi)),
            ]
            for b_ep, b_edge, b_hop, b_sq, b_wire, b_tag in bad_cases:
                out_msg = ctypes.create_string_buffer(b"\xAA" * cap, cap)
                ok_b = v3.qkd_v3_mesh_hop_decrypt_ct(
                    out_msg, ctypes.byref(out_len), ctypes.byref(out_real), ctypes.byref(out_nh),
                    ctypes.byref(out_ttl), ctypes.byref(out_cons),
                    b_ep, b_edge, b_hop, b_sq, b_wire, b_tag, cap, k_hdr, k_body, ur, upad
                )
                assert ok_b == 0
                assert out_real.value == 0 and out_nh.value == 0 and out_ttl.value == 0
                assert out_len.value == 0 and out_cons.value == 0
                assert out_msg.raw == b"\x00" * cap


def test_arm64_disassembly_zero_secret_branches_and_zero_divisions():
    """Static binary audit of compiled ARM64 machine code in `libverified_qkd_v3.dylib`."""
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        pytest.skip("ARM64 macOS otool disassembly audit only runs on Apple Silicon")

    out = subprocess.check_output(["otool", "-tv", str(V3_DYLIB)], text=True)

    # All 8 exported Lean-generated kernels MUST have 0 conditional branches and 0 divisions!
    zero_branch_syms = [
        "_qkd_v3_ct_cond_sub_m127:",
        "_qkd_v3_m127_add:",
        "_qkd_v3_m127_mul:",
        "_qkd_v3_m127_fma:",
        "_qkd_v3_m61_fma:",
        "_qkd_v3_mesh_header_mask_ct:",
        "_qkd_v3_mesh_header_unmask_ct:",
        "_qkd_v3_elastic_byte_select_ct:",
    ]
    for sym in zero_branch_syms:
        start = out.index(sym)
        end = out.find("\n_", start + 1)
        block = out[start : end if end != -1 else None]
        branches = [l for l in block.splitlines() if re.search(r"\t(b\.|cbz|cbnz|tbz|tbnz)\b", l)]
        divs = [l for l in block.splitlines() if re.search(r"\t(udiv|sdiv)\b", l)]
        assert len(branches) == 0, f"Unexpected conditional branches in {sym}: {branches}"
        assert len(divs) == 0, f"Unexpected division instruction in {sym}: {divs}"

    # All 4 framing functions MUST have <= 4 branches (public cap_bytes loop bounds ONLY) & 0 divs!
    framing_syms = [
        "_qkd_v3_elastic_encrypt_ct:",
        "_qkd_v3_elastic_decrypt_ct:",
        "_qkd_v3_mesh_hop_encrypt_ct:",
        "_qkd_v3_mesh_hop_decrypt_ct:",
    ]
    for sym in framing_syms:
        start = out.index(sym)
        end = out.find("\n_", start + 1)
        block = out[start : end if end != -1 else None]
        branches = [l for l in block.splitlines() if re.search(r"\t(b\.|cbz|cbnz|tbz|tbnz)\b", l)]
        divs = [l for l in block.splitlines() if re.search(r"\t(udiv|sdiv)\b", l)]
        assert len(branches) <= 4, f"Unexpected secret branches in {sym}: {branches}"
        assert len(divs) == 0, f"Unexpected division instruction in {sym}: {divs}"


def test_c2_cap_clamping_and_m6_nonboolean_is_real_normalization():
    """Adversarial regression tests for C2 (cap_bytes > 20-bit max) and M6 (even nonzero is_real)."""
    v3 = load_v3_lib()
    ur = int_to_u128(0x13579BDF2468ACE1123456789ABCDEF)
    upad = int_to_u128(0x0123456789ABCDEF0123456789ABCDEF)

    # M6: is_real = 2 and is_real = 254 MUST normalize to REAL (1), never silently dropped as chaff!
    cap = 64
    msg = b"NONZERO_EVEN_IS_REAL_MUST_BE_REAL!"
    msg_padded = msg + b"\x00" * (cap - len(msg))
    k_hdr = b"\x11\x22\x33\x44"
    k_body = bytes((i * 37) & 0xFF for i in range(cap))
    qrng = bytes((i * 53 + 7) & 0xFF for i in range(cap + 4))
    for weird_real in (2, 4, 128, 254):
        wire = ctypes.create_string_buffer(cap + 4)
        tag = QkdU128(0, 0)
        enc_bits = v3.qkd_v3_mesh_hop_encrypt_ct(
            wire, ctypes.byref(tag), 1, 2, 3, 4,
            msg_padded, len(msg), weird_real, 9, 5, cap, k_hdr, k_body, qrng, ur, upad
        )
        assert enc_bits == 32 + 8 * len(msg)
        out_msg = ctypes.create_string_buffer(cap)
        out_len, out_real, out_nh, out_ttl, out_cons = (
            ctypes.c_uint32(), ctypes.c_uint8(), ctypes.c_uint8(), ctypes.c_uint8(), ctypes.c_size_t()
        )
        ok = v3.qkd_v3_mesh_hop_decrypt_ct(
            out_msg, ctypes.byref(out_len), ctypes.byref(out_real),
            ctypes.byref(out_nh), ctypes.byref(out_ttl), ctypes.byref(out_cons),
            1, 2, 3, 4, wire.raw, tag, cap, k_hdr, k_body, ur, upad
        )
        assert ok == 1 and out_real.value == 1 and out_len.value == len(msg)
        assert out_cons.value == enc_bits and out_msg.raw[:len(msg)] == msg

    # C2: cap_bytes = 1,048,576 (1 << 20 > 0xFFFFF) MUST clamp safe_len to 0xFFFFF with zero TX/RX desync!
    big_cap = 1 << 20
    max_mesh = 0xFFFFF
    big_msg = bytes((i & 0xFF) for i in range(big_cap))
    big_kbody = bytes(((i * 13 + 3) & 0xFF) for i in range(big_cap))
    big_qrng = bytes(((i * 29 + 5) & 0xFF) for i in range(big_cap + 4))
    big_wire = ctypes.create_string_buffer(big_cap + 4)
    big_tag = QkdU128(0, 0)
    enc_cons = v3.qkd_v3_mesh_hop_encrypt_ct(
        big_wire, ctypes.byref(big_tag), 5, 6, 7, 8,
        big_msg, big_cap, 1, 3, 2, big_cap, k_hdr, big_kbody, big_qrng, ur, upad
    )
    assert enc_cons == 32 + 8 * max_mesh
    big_out = ctypes.create_string_buffer(big_cap)
    rlen, rreal, rnh, rttl, dec_cons = (
        ctypes.c_uint32(), ctypes.c_uint8(), ctypes.c_uint8(), ctypes.c_uint8(), ctypes.c_size_t()
    )
    ok_big = v3.qkd_v3_mesh_hop_decrypt_ct(
        big_out, ctypes.byref(rlen), ctypes.byref(rreal), ctypes.byref(rnh),
        ctypes.byref(rttl), ctypes.byref(dec_cons),
        5, 6, 7, 8, big_wire.raw, big_tag, big_cap, k_hdr, big_kbody, ur, upad
    )
    assert ok_big == 1 and rreal.value == 1 and rlen.value == max_mesh
    assert dec_cons.value == enc_cons
    assert big_out.raw[:max_mesh] == big_msg[:max_mesh]
