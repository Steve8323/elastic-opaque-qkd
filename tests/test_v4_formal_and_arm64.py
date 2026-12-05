"""
Comprehensive verification test suite for VerifiedQKD v4 Formal Security & Verified TCB:
  1. Executes `lake exe qkd_arm64_audit` directly on `otool -tv c_engine/libverified_qkd_v3.dylib`
     (both stdin and file-path modes), asserting exit 0 and JSON PASS on all 12 symbols
     (8 Lean-generated kernels with 0 branches/0 divs + 4 CT framing wrappers with <=4
     public-loop branches/0 divs) plus the Clang-outlined helper `_v3_ct_body_encrypt`.
  2. Adversarial negative tests injecting fake `cbz`, `udiv`, `sdiv`, and `br` instructions
     into both full `otool -tv` output and standalone `--snippet` disassembly, asserting
     `qkd_arm64_audit` exits non-zero (REJECT) and pinpoints the violating symbol & metric.
  3. Static trust-boundary hygiene checks on all v4 Lean modules (zero `sorry`, zero custom
     `axiom`, zero `native_decide`/`bv_decide`, zero `unsafe`/`implemented_by`, zero Mathlib,
     zero `_root_.main` collision in library modules).
  4. Independent kernel verification via `lake env leanchecker` and `#print axioms` audit
     confirming strictly standard Lean 4 kernel axioms (`propext`, `Classical.choice`,
     `Quot.sound`) for all flagship v4 theorems.
  5. End-to-end operational parity test of `HybridElastic` (`wire_hybrid = wire_elastic ^ s_pqc`)
     over `c_engine/libverified_qkd_v3.dylib` confirming lossless roundtrip and strict 1-bit
     shared QKD isolation on chaff (0 extra QKD bits for PQ overlay).
"""

from __future__ import annotations

import ctypes
import json
import os
import platform
import re
import subprocess
from pathlib import Path

import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
V3_DYLIB = REPO_ROOT / "c_engine" / "libverified_qkd_v3.dylib"
ARM64_AUDIT_BIN = LEAN_DIR / ".lake" / "build" / "bin" / "qkd_arm64_audit"

V4_LEAN_LIB_FILES = [
    LEAN_DIR / "VerifiedQKD" / "StatefulCursor.lean",
    LEAN_DIR / "VerifiedQKD" / "MiniCSound.lean",
    LEAN_DIR / "VerifiedQKD" / "Arm64CTVerify.lean",
]
V4_LEAN_ALL_FILES = V4_LEAN_LIB_FILES + [
    LEAN_DIR / "VerifiedQKD" / "Arm64AuditMain.lean",
]

GENERATED_KERNEL_SYMS = [
    "_qkd_v3_ct_cond_sub_m127",
    "_qkd_v3_m127_add",
    "_qkd_v3_m127_mul",
    "_qkd_v3_m127_fma",
    "_qkd_v3_m61_fma",
    "_qkd_v3_mesh_header_mask_ct",
    "_qkd_v3_mesh_header_unmask_ct",
    "_qkd_v3_elastic_byte_select_ct",
]

FRAMING_WRAPPER_SYMS = [
    "_qkd_v3_elastic_encrypt_ct",
    "_qkd_v3_elastic_decrypt_ct",
    "_qkd_v3_mesh_hop_encrypt_ct",
    "_qkd_v3_mesh_hop_decrypt_ct",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def _run_arm64_audit(
    args: list[str], stdin_text: str | None = None, via_lake: bool = False
) -> subprocess.CompletedProcess[str]:
    if via_lake or not ARM64_AUDIT_BIN.exists():
        cmd = ["lake", "exe", "qkd_arm64_audit", *args]
        return subprocess.run(
            cmd,
            input=stdin_text,
            cwd=str(LEAN_DIR),
            env=_lean_env(),
            text=True,
            capture_output=True,
            check=False,
        )
    cmd = [str(ARM64_AUDIT_BIN), *args]
    return subprocess.run(
        cmd,
        input=stdin_text,
        cwd=str(REPO_ROOT),
        text=True,
        capture_output=True,
        check=False,
    )


@pytest.fixture(scope="module")
def real_otool_disasm() -> str:
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        pytest.skip("ARM64 macOS otool disassembly audit only runs on Apple Silicon")
    assert V3_DYLIB.exists(), f"Missing {V3_DYLIB}"
    return subprocess.check_output(["otool", "-tv", str(V3_DYLIB)], text=True)


def test_qkd_arm64_audit_passes_all_12_symbols_on_real_dylib(
    real_otool_disasm: str, tmp_path: Path
):
    """Run `lake exe qkd_arm64_audit` on `otool -tv libverified_qkd_v3.dylib` -> exit 0 & 12/12 PASS."""
    # 1. Invoke via `lake exe qkd_arm64_audit` reading disassembly from stdin
    proc = _run_arm64_audit([], stdin_text=real_otool_disasm, via_lake=True)
    assert proc.returncode == 0, f"qkd_arm64_audit failed: {proc.stdout}\n{proc.stderr}"

    report = json.loads(proc.stdout)
    assert report["status"] == "PASS"
    assert report["overall_pass"] is True
    assert report["symbols_audited"] == 12
    assert report["symbols_passed"] == 12
    assert len(report["symbols"]) == 12

    by_sym = {entry["symbol"]: entry for entry in report["symbols"]}
    for sym in GENERATED_KERNEL_SYMS:
        entry = by_sym[sym]
        assert entry["category"] == "generated_kernel"
        assert entry["found"] is True
        assert entry["instruction_count"] > 0
        assert entry["conditional_branch_count"] == 0
        assert entry["indirect_branch_count"] == 0
        assert entry["division_count"] == 0
        assert entry["max_allowed_branches"] == 0
        assert entry["passed"] is True

    for sym in FRAMING_WRAPPER_SYMS:
        entry = by_sym[sym]
        assert entry["category"] == "ct_framing_wrapper"
        assert entry["found"] is True
        assert entry["instruction_count"] > 0
        assert entry["conditional_branch_count"] <= 4
        assert entry["indirect_branch_count"] == 0
        assert entry["division_count"] == 0
        assert entry["max_allowed_branches"] == 4
        assert entry["passed"] is True

    helpers = {entry["symbol"]: entry for entry in report["outlined_helpers"]}
    assert "_v3_ct_body_encrypt" in helpers
    helper = helpers["_v3_ct_body_encrypt"]
    assert helper["conditional_branch_count"] <= 4
    assert helper["indirect_branch_count"] == 0
    assert helper["division_count"] == 0
    assert helper["passed"] is True

    # 2. File-path CLI mode must reproduce identical JSON report
    disasm_file = tmp_path / "libverified_qkd_v3.disasm.txt"
    disasm_file.write_text(real_otool_disasm, encoding="utf-8")
    proc_file = _run_arm64_audit([str(disasm_file)], via_lake=False)
    assert proc_file.returncode == 0
    assert json.loads(proc_file.stdout) == report


def test_qkd_arm64_audit_rejects_injected_cbz(real_otool_disasm: str):
    """Adversarial negative test: injecting a fake `cbz` MUST be rejected with non-zero exit."""
    # 1. Inject `cbz` inside generated kernel `_qkd_v3_m127_fma` in real disassembly
    marker = "_qkd_v3_m127_fma:\n"
    assert marker in real_otool_disasm
    poisoned_full = real_otool_disasm.replace(
        marker,
        marker + "000000000000262e\tcbz\tx0, 0x26a8\n",
        1,
    )
    proc_full = _run_arm64_audit([], stdin_text=poisoned_full, via_lake=False)
    assert proc_full.returncode != 0, "Expected non-zero exit when cbz is injected!"
    rep_full = json.loads(proc_full.stdout)
    assert rep_full["status"] == "FAIL"
    assert rep_full["overall_pass"] is False
    assert rep_full["symbols_passed"] == 11
    fma = next(s for s in rep_full["symbols"] if s["symbol"] == "_qkd_v3_m127_fma")
    assert fma["conditional_branch_count"] == 1
    assert fma["passed"] is False

    # 2. Standalone `--snippet` mode with injected `cbz` -> REJECT
    snippet_cbz = (
        "_synthetic_ct_kernel:\n"
        "0000000000001000\teor\tx0, x0, x1\n"
        "0000000000001004\tcbz\tx0, 0x1010\n"
        "0000000000001008\tret\n"
    )
    proc_snip = _run_arm64_audit(["--snippet"], stdin_text=snippet_cbz, via_lake=False)
    assert proc_snip.returncode != 0
    rep_snip = json.loads(proc_snip.stdout)
    assert rep_snip["overall_pass"] is False
    assert rep_snip["symbols"][0]["conditional_branch_count"] == 1
    assert rep_snip["symbols"][0]["passed"] is False


def test_qkd_arm64_audit_rejects_injected_udiv_sdiv_and_br(real_otool_disasm: str):
    """Adversarial negative tests: injected `udiv`, `sdiv`, and indirect `br` MUST all be rejected."""
    # 1. Inject `udiv` into a generated kernel (`_qkd_v3_m127_mul`)
    marker_mul = "_qkd_v3_m127_mul:\n"
    assert marker_mul in real_otool_disasm
    poisoned_mul = real_otool_disasm.replace(
        marker_mul,
        marker_mul + "00000000000025be\tudiv\tx8, x0, x2\n",
        1,
    )
    proc_mul = _run_arm64_audit([], stdin_text=poisoned_mul, via_lake=False)
    assert proc_mul.returncode != 0
    rep_mul = json.loads(proc_mul.stdout)
    assert rep_mul["overall_pass"] is False
    mul_entry = next(s for s in rep_mul["symbols"] if s["symbol"] == "_qkd_v3_m127_mul")
    assert mul_entry["division_count"] == 1
    assert mul_entry["passed"] is False

    # 2. Inject `udiv` into a framing wrapper (`_qkd_v3_elastic_encrypt_ct`, where <=4 branches are allowed!)
    marker_wrap = "_qkd_v3_elastic_encrypt_ct:\n"
    assert marker_wrap in real_otool_disasm
    poisoned_wrap = real_otool_disasm.replace(
        marker_wrap,
        marker_wrap + "00000000000037d2\tudiv\tx9, x0, x1\n",
        1,
    )
    proc_wrap = _run_arm64_audit([], stdin_text=poisoned_wrap, via_lake=False)
    assert proc_wrap.returncode != 0
    rep_wrap = json.loads(proc_wrap.stdout)
    assert rep_wrap["overall_pass"] is False
    wrap_entry = next(s for s in rep_wrap["symbols"] if s["symbol"] == "_qkd_v3_elastic_encrypt_ct")
    assert wrap_entry["division_count"] == 1
    assert wrap_entry["passed"] is False

    # 3. Standalone snippet tests for `udiv`, `sdiv`, indirect `br`, and clean baseline PASS
    bad_snippets = [
        ("udiv", "0000000000001004\tudiv\tx0, x0, x1\n", "division_count"),
        ("sdiv", "0000000000001004\tsdiv\tx0, x0, x1\n", "division_count"),
        ("br", "0000000000001004\tbr\tx8\n", "indirect_branch_count"),
    ]
    for name, bad_line, metric_key in bad_snippets:
        snippet = (
            f"_synthetic_{name}:\n"
            "0000000000001000\tadds\tx0, x0, x1\n"
            + bad_line
            + "0000000000001008\tret\n"
        )
        proc = _run_arm64_audit(["--snippet"], stdin_text=snippet, via_lake=False)
        assert proc.returncode != 0, f"Expected non-zero exit for injected {name}"
        rep = json.loads(proc.stdout)
        assert rep["overall_pass"] is False
        assert rep["symbols"][0][metric_key] == 1
        assert rep["symbols"][0]["passed"] is False

    # Clean 0-branch snippet MUST pass `--snippet` (proving non-triviality)
    clean_snippet = (
        "_synthetic_clean_ct:\n"
        "0000000000001000\tadds\tx0, x0, x1\n"
        "0000000000001004\tcinc\tx1, x2, hs\n"
        "0000000000001008\tret\n"
    )
    proc_clean = _run_arm64_audit(["--snippet"], stdin_text=clean_snippet, via_lake=False)
    assert proc_clean.returncode == 0
    rep_clean = json.loads(proc_clean.stdout)
    assert rep_clean["overall_pass"] is True
    assert rep_clean["symbols"][0]["instruction_count"] == 3
    assert rep_clean["symbols"][0]["passed"] is True


def test_v4_lean_sources_trust_hygiene():
    """Verify zero sorry, zero custom axioms, zero native_decide/bv_decide, zero unsafe, zero Mathlib."""
    forbidden_patterns = [
        r"\bsorry\b",
        r"^\s*axiom\b",
        r"\bnative_decide\b",
        r"\bbv_decide\b",
        r"\bunsafe\b",
        r"\bimplemented_by\b",
        r"\bimport\s+Mathlib\b",
    ]
    for path in V4_LEAN_ALL_FILES:
        assert path.exists(), f"Missing {path}"
        text = path.read_text(encoding="utf-8")
        # Strip block comments `/- ... -/` and line comments `-- ...` before scanning code tokens
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        no_comments = re.sub(r"--.*", "", no_block)
        for pat in forbidden_patterns:
            assert not re.search(pat, no_comments, flags=re.MULTILINE), (
                f"Forbidden pattern {pat!r} found in {path}"
            )

    # Library modules MUST NOT define `_root_.main` (prevents collision with Engine.lean)
    for lib_path in V4_LEAN_LIB_FILES:
        text = lib_path.read_text(encoding="utf-8")
        assert not re.search(r"^\s*def\s+main\b", text, flags=re.MULTILINE), (
            f"Library module {lib_path} must not define `_root_.main`"
        )


def test_v4_leanchecker_and_standard_axioms():
    """Run independent `lake env leanchecker` and `#print axioms` on all flagship v4 theorems."""
    env = _lean_env()
    for mod in [
        "VerifiedQKD.StatefulCursor",
        "VerifiedQKD.MiniCSound",
        "VerifiedQKD.Arm64CTVerify",
    ]:
        proc = subprocess.run(
            ["lake", "env", "leanchecker", mod],
            cwd=str(LEAN_DIR),
            env=env,
            text=True,
            capture_output=True,
            check=False,
        )
        assert proc.returncode == 0, f"leanchecker failed on {mod}: {proc.stdout}\n{proc.stderr}"

    flagship_theorems = [
        "VerifiedQKD.StatefulCursor.stateful_adaptive_cursor_exact_indist",
        "VerifiedQKD.StatefulCursor.stateful_adaptive_cursor_block_bound",
        "VerifiedQKD.StatefulCursor.block_bound_strictly_tighter_than_epoch_bound",
        "VerifiedQKD.StatefulCursor.blackout_resync_wastage_bound",
        "VerifiedQKD.StatefulCursor.hybrid_elastic_roundtrip",
        "VerifiedQKD.StatefulCursor.hybrid_chaff_zero_extra_qkd_bits",
        "VerifiedQKD.StatefulCursor.hybrid_elastic_it_fallback",
        "VerifiedQKD.StatefulCursor.hybrid_elastic_pqc_fallback",
        "VerifiedQKD.MiniCSound.compileToMiniC_preserves_semantics",
        "VerifiedQKD.MiniCSound.compileToMiniC_preserves_ct",
        "VerifiedQKD.MiniCSound.allVerifiedProgs_miniC_sound_and_ct",
        "VerifiedQKD.Arm64CTVerify.verifySymbolCT_zero_branch_no_pc_leak",
        "VerifiedQKD.Arm64CTVerify.verifySymbolCT_rejects_cbz",
        "VerifiedQKD.Arm64CTVerify.verifySymbolCT_rejects_udiv",
    ]
    lean_script = (
        "import VerifiedQKD.StatefulCursor\n"
        "import VerifiedQKD.MiniCSound\n"
        "import VerifiedQKD.Arm64CTVerify\n"
        "import VerifiedQKD.Engine\n"
        + "".join(f"#print axioms {thm}\n" for thm in flagship_theorems)
    )
    proc_ax = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_script,
        cwd=str(LEAN_DIR),
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    assert proc_ax.returncode == 0, f"Axiom audit failed:\n{proc_ax.stdout}\n{proc_ax.stderr}"

    # Verify every theorem uses ONLY standard kernel axioms
    matches = re.findall(
        r"'([^']+)' depends on axioms: \[([^\]]*)\]",
        proc_ax.stdout,
        flags=re.DOTALL,
    )
    found = {name: {a.strip() for a in ax_str.split(",") if a.strip()} for name, ax_str in matches}
    for thm in flagship_theorems:
        assert thm in found, f"Missing axiom line for {thm}"
        extra = found[thm] - ALLOWED_AXIOMS
        assert not extra, f"Non-standard axioms {extra} in {thm}"


def test_hybrid_elastic_overlay_roundtrip_and_chaff_zero_extra_qkd_bits():
    """Operational parity check of PQ-Hybrid XOR overlay (`wire_hybrid = wire_elastic ^ s_pqc`) on v3 C dylib."""
    assert V3_DYLIB.exists(), f"Missing {V3_DYLIB}"

    class QkdU128(ctypes.Structure):
        _fields_ = [("lo", ctypes.c_uint64), ("hi", ctypes.c_uint64)]

    lib = ctypes.CDLL(str(V3_DYLIB))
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

    rng = np.random.default_rng(20261205)
    cap = 256
    ur = QkdU128(0x1122334455667788, 0x0123456789ABCDEF)
    upad = QkdU128(0xCAFEBABE12345678, 0x0FEDCBA987654321)
    k_hdr = bytes(rng.integers(0, 256, size=4, dtype=np.uint8))
    k_body = bytes(rng.integers(0, 256, size=cap, dtype=np.uint8))
    qrng = bytes(rng.integers(0, 256, size=cap + 4, dtype=np.uint8))
    # Full authenticated-frame PQ-Hybrid mask covers BOTH wire (cap+4) AND 16-byte M127 tag!
    s_pqc_full = bytes(rng.integers(0, 256, size=cap + 4 + 16, dtype=np.uint8))

    def xor_bytes(a: bytes, b: bytes) -> bytes:
        return bytes(x ^ y for x, y in zip(a, b))

    def pack_tag(t: QkdU128) -> bytes:
        return int(t.lo).to_bytes(8, "little") + int(t.hi).to_bytes(8, "little")

    def unpack_tag(b: bytes) -> QkdU128:
        return QkdU128(int.from_bytes(b[:8], "little"), int.from_bytes(b[8:16], "little"))

    # 1. Chaff frame: burns 1 shared QKD enc bit (0 extra QKD bits for PQ overlay!)
    k_hdr_alt = bytes([k_hdr[0] ^ 0xFE, k_hdr[1] ^ 0xFF, k_hdr[2] ^ 0xFF, k_hdr[3] ^ 0xFF])
    k_body_alt = bytes(b ^ 0xFF for b in k_body)
    w1, w2 = ctypes.create_string_buffer(cap + 4), ctypes.create_string_buffer(cap + 4)
    t1, t2 = QkdU128(), QkdU128()
    c1 = lib.qkd_v3_mesh_hop_encrypt_ct(
        w1, ctypes.byref(t1), 1, 2, 3, 4, b"\x00" * cap, 0, 0, 0, 0, cap, k_hdr, k_body, qrng, ur, upad
    )
    c2 = lib.qkd_v3_mesh_hop_encrypt_ct(
        w2, ctypes.byref(t2), 1, 2, 3, 4, b"\x00" * cap, 0, 0, 0, 0, cap, k_hdr_alt, k_body_alt, qrng, ur, upad
    )
    assert c1 == 1 and c2 == 1
    frame_hyb1 = xor_bytes(w1.raw + pack_tag(t1), s_pqc_full)
    frame_hyb2 = xor_bytes(w2.raw + pack_tag(t2), s_pqc_full)
    assert frame_hyb1 == frame_hyb2  # Flipping unused QKD key bits changes 0 bits of hybrid (wire||tag)!
    assert frame_hyb1[cap + 4 :] != pack_tag(t1)  # Tag itself is masked under PQC fallback!

    # 2. Real message hybrid roundtrip + active tamper rejection on both masked wire and masked tag
    msg = b"HybridElastic-QKD everlasting + PQC dual-fallback payload!"
    w_real = ctypes.create_string_buffer(cap + 4)
    t_real = QkdU128()
    c_real = lib.qkd_v3_mesh_hop_encrypt_ct(
        w_real,
        ctypes.byref(t_real),
        1,
        2,
        3,
        5,
        msg.ljust(cap, b"\x00"),
        len(msg),
        1,
        7,
        3,
        cap,
        k_hdr,
        k_body,
        qrng,
        ur,
        upad,
    )
    assert c_real == 32 + 8 * len(msg)
    frame_hybrid = xor_bytes(w_real.raw + pack_tag(t_real), s_pqc_full)
    assert frame_hybrid[cap + 4 :] != pack_tag(t_real)
    frame_unmasked = xor_bytes(frame_hybrid, s_pqc_full)
    wire_unmasked = frame_unmasked[: cap + 4]
    tag_unmasked = unpack_tag(frame_unmasked[cap + 4 :])

    out_msg = ctypes.create_string_buffer(cap)
    out_len, out_real, out_nh, out_ttl, out_cons = (
        ctypes.c_uint32(),
        ctypes.c_uint8(),
        ctypes.c_uint8(),
        ctypes.c_uint8(),
        ctypes.c_size_t(),
    )
    ok = lib.qkd_v3_mesh_hop_decrypt_ct(
        out_msg,
        ctypes.byref(out_len),
        ctypes.byref(out_real),
        ctypes.byref(out_nh),
        ctypes.byref(out_ttl),
        ctypes.byref(out_cons),
        1,
        2,
        3,
        5,
        wire_unmasked,
        tag_unmasked,
        cap,
        k_hdr,
        k_body,
        ur,
        upad,
    )
    assert ok == 1
    assert out_real.value == 1 and out_nh.value == 7 and out_ttl.value == 3
    assert out_len.value == len(msg) and out_cons.value == c_real
    assert out_msg.raw[: len(msg)] == msg

    # Tampering 1 bit in either masked wire or masked tag must fail verify-then-decrypt
    for flip_idx in (0, cap + 4):
        tampered = bytearray(frame_hybrid)
        tampered[flip_idx] ^= 0x01
        unm = xor_bytes(bytes(tampered), s_pqc_full)
        ok_bad = lib.qkd_v3_mesh_hop_decrypt_ct(
            out_msg,
            ctypes.byref(out_len),
            ctypes.byref(out_real),
            ctypes.byref(out_nh),
            ctypes.byref(out_ttl),
            ctypes.byref(out_cons),
            1,
            2,
            3,
            5,
            unm[: cap + 4],
            unpack_tag(unm[cap + 4 :]),
            cap,
            k_hdr,
            k_body,
            ur,
            upad,
        )
        assert ok_bad == 0


def test_cemitter_delegates_directly_to_verified_minic_pass_with_zero_byte_diff() -> None:
    """Confirm CEmitter.lean imports VerifiedQKD.MiniCSound and emits via compileToMiniC + renderMiniCFunc."""
    cemitter_src = (LEAN_DIR / "VerifiedQKD" / "CEmitter.lean").read_text(encoding="utf-8")
    assert "import VerifiedQKD.MiniCSound" in cemitter_src
    assert "compileToMiniC prog" in cemitter_src
    assert "renderMiniCFunc mcFunc" in cemitter_src

    codegen_bin = LEAN_DIR / ".lake" / "build" / "bin" / "qkd_codegen"
    if codegen_bin.exists():
        cmd = [str(codegen_bin)]
    else:
        lake_bin = str(Path.home() / ".elan" / "bin" / "lake")
        cmd = [lake_bin, "exe", "qkd_codegen"]

    proc = subprocess.run(
        cmd,
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        check=True,
    )
    committed = (REPO_ROOT / "c_engine" / "verified_generated_m127.h").read_text(encoding="utf-8")
    assert proc.stdout == committed, "qkd_codegen output via MiniCSound diverged from committed header!"
