"""
Classical QKD post-processing matching the Lean 4 formal verification:
  - Post-selection sifting over lossy channels
  - Parameter estimation (QBER sampling & abort check)
  - Full Brassard–Salvail Cascade error reconciliation with exact parity-leakage tracking
  - Toeplitz matrix 2-universal Privacy Amplification over GF(2)
    (bit-for-bit identical to `VerifiedQKD.PrivacyAmplification.toeplitzHash`)
  - Carter–Wegman information-theoretically secure polynomial MAC over F_{2^61 - 1}
  - One-Time Pad (OTP) encryption / decryption
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import numpy as np

from verified_qkd.quantum import QuantumTrace


# ---------------------------------------------------------------------------
# 1. Sifting & Parameter Estimation
# ---------------------------------------------------------------------------

@dataclass
class SiftResult:
    indices: np.ndarray           # surviving & basis-matched pulse indices
    alice_sifted: np.ndarray      # uint8 bits
    bob_sifted: np.ndarray        # uint8 bits
    eve_known_mask: np.ndarray    # bool: True if Eve holds exact copy (PNS)
    eve_guessed_bits: np.ndarray  # int8: Eve's best bit guess (-1 if unknown)

    @property
    def raw_qber(self) -> float:
        if len(self.alice_sifted) == 0:
            return 0.0
        return float(np.mean(self.alice_sifted != self.bob_sifted))

    @property
    def eve_exact_knowledge_fraction(self) -> float:
        if len(self.alice_sifted) == 0:
            return 0.0
        known = self.eve_known_mask
        return float(np.mean(known))


def sift_trace(trace: QuantumTrace) -> SiftResult:
    """Post-selection sifting: retain only detected pulses with matching bases."""
    mask = trace.detected & (trace.alice_bases == trace.bob_bases)
    indices = np.flatnonzero(mask)
    return SiftResult(
        indices=indices,
        alice_sifted=trace.alice_bits[indices].copy(),
        bob_sifted=trace.bob_bits[indices].copy(),
        eve_known_mask=trace.eve_has_copy[indices].copy(),
        eve_guessed_bits=trace.eve_bits_after_sift[indices].copy(),
    )


@dataclass
class ParameterEstimate:
    n_check: int
    n_errors: int
    qber_est: float
    alice_remaining: np.ndarray
    bob_remaining: np.ndarray
    eve_known_remaining: np.ndarray
    aborted: bool


def estimate_qber(
    sift: SiftResult,
    check_fraction: float = 0.15,
    qber_abort_threshold: float = 0.11,
    rng: np.random.Generator | None = None,
) -> ParameterEstimate:
    """Disclose a random subset of sifted bits to estimate QBER and discard them."""
    if rng is None:
        rng = np.random.default_rng()

    n = len(sift.alice_sifted)
    if n == 0 or check_fraction <= 0.0:
        return ParameterEstimate(
            n_check=0,
            n_errors=0,
            qber_est=0.0,
            alice_remaining=sift.alice_sifted.copy(),
            bob_remaining=sift.bob_sifted.copy(),
            eve_known_remaining=sift.eve_known_mask.copy(),
            aborted=False,
        )

    n_check = max(1, min(n - 1, int(round(n * check_fraction)))) if n > 1 else 0
    perm = rng.permutation(n)
    check_idx = np.sort(perm[:n_check])
    keep_idx = np.sort(perm[n_check:])

    n_errors = int(np.sum(sift.alice_sifted[check_idx] != sift.bob_sifted[check_idx]))
    qber_est = n_errors / n_check if n_check > 0 else 0.0
    aborted = qber_est > qber_abort_threshold

    return ParameterEstimate(
        n_check=n_check,
        n_errors=n_errors,
        qber_est=qber_est,
        alice_remaining=sift.alice_sifted[keep_idx].copy(),
        bob_remaining=sift.bob_sifted[keep_idx].copy(),
        eve_known_remaining=sift.eve_known_mask[keep_idx].copy(),
        aborted=aborted,
    )


# ---------------------------------------------------------------------------
# 2. Brassard–Salvail Cascade Error Reconciliation
# ---------------------------------------------------------------------------

@dataclass
class CascadeResult:
    bob_reconciled: np.ndarray
    leak_ec_bits: int
    residual_errors: int
    passes_run: int
    efficiency_f: float


def _block_parity(bits: np.ndarray, indices: np.ndarray) -> int:
    return int(np.bitwise_xor.reduce(bits[indices])) if len(indices) > 0 else 0


def cascade_reconcile(
    alice_key: np.ndarray,
    bob_key: np.ndarray,
    qber_est: float,
    n_passes: int = 4,
    seed: int = 42,
) -> CascadeResult:
    """
    Real Brassard–Salvail (1993) Cascade information reconciliation with multi-pass
    permutations, binary search error localization (BINARY), and full backtracking
    to previously reconciled passes.

    Tracks the exact number of parity bits leaked over the authenticated classical channel.
    """
    n = len(alice_key)
    bob = bob_key.copy()
    if n == 0:
        return CascadeResult(bob, 0, 0, 0, 1.0)

    rng = np.random.default_rng(seed)
    leak_bits = 0

    # Initial block size k_1 ≈ 0.73 / QBER (Brassard-Salvail optimal rule)
    q_eff = max(qber_est, 0.005)
    k1 = max(4, min(n, int(round(0.73 / q_eff))))

    # Track blocks from all passes for backtracking:
    # pass_blocks[p] = list of index arrays; bit_to_blocks[bit_idx] = list of (pass, block_idx)
    pass_blocks: list[list[np.ndarray]] = []
    bit_to_blocks: list[list[tuple[int, int]]] = [[] for _ in range(n)]

    def binary_search_fix(indices: np.ndarray) -> int:
        """Locate and flip 1 error inside `indices` using BINARY protocol."""
        nonlocal leak_bits
        lo, hi = 0, len(indices)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            left = indices[lo:mid]
            leak_bits += 1
            if _block_parity(alice_key, left) != _block_parity(bob, left):
                hi = mid
            else:
                lo = mid
        err_idx = int(indices[lo])
        bob[err_idx] ^= 1
        return err_idx

    def backtrack(flipped_idx: int, current_pass: int) -> None:
        """Cascade backtracking across all earlier passes containing flipped bits."""
        # Queue of (pass_id, block_id) whose parity became odd after a bit flip
        odd_blocks: set[tuple[int, int]] = set()
        for p_id, b_id in bit_to_blocks[flipped_idx]:
            if p_id < current_pass:
                odd_blocks.add((p_id, b_id))

        while odd_blocks:
            # Always resolve the smallest odd block first (minimizes leakage)
            best = min(odd_blocks, key=lambda pb: len(pass_blocks[pb[0]][pb[1]]))
            odd_blocks.remove(best)
            p_id, b_id = best
            blk = pass_blocks[p_id][b_id]
            # Verify parity is still mismatched (an even number of flips could have restored it)
            if _block_parity(alice_key, blk) != _block_parity(bob, blk):
                new_flip = binary_search_fix(blk)
                for p2, b2 in bit_to_blocks[new_flip]:
                    if p2 <= current_pass:
                        if (p2, b2) in odd_blocks:
                            odd_blocks.remove((p2, b2))
                        else:
                            odd_blocks.add((p2, b2))

    block_size = k1
    for p in range(n_passes):
        perm = np.arange(n) if p == 0 else rng.permutation(n)
        blocks: list[np.ndarray] = []
        for start in range(0, n, block_size):
            blk = perm[start : start + block_size]
            b_id = len(blocks)
            blocks.append(blk)
            for idx in blk:
                bit_to_blocks[int(idx)].append((p, b_id))
        pass_blocks.append(blocks)

        for b_id, blk in enumerate(blocks):
            leak_bits += 1
            if _block_parity(alice_key, blk) != _block_parity(bob, blk):
                flipped = binary_search_fix(blk)
                if p > 0:
                    backtrack(flipped, p)

        block_size = min(n, block_size * 2)

    # Final verification tag (64-bit hash check cost if residual errors existed)
    residual = int(np.sum(alice_key != bob))
    # Compute Cascade efficiency f = leak / (n * h_2(Q))
    actual_q = float(np.mean(alice_key != bob_key))
    if 0.0 < actual_q < 0.5:
        h2 = -actual_q * math.log2(actual_q) - (1.0 - actual_q) * math.log2(1.0 - actual_q)
        eff = leak_bits / max(1e-9, n * h2)
    else:
        eff = 1.0

    return CascadeResult(
        bob_reconciled=bob,
        leak_ec_bits=leak_bits,
        residual_errors=residual,
        passes_run=n_passes,
        efficiency_f=eff,
    )


# ---------------------------------------------------------------------------
# 3. Toeplitz 2-Universal Privacy Amplification over GF(2)
#    Bit-for-bit identical to Lean 4 `VerifiedQKD.PrivacyAmplification.toeplitzHash`
# ---------------------------------------------------------------------------

def toeplitz_hash(seed: np.ndarray, key_bits: np.ndarray, out_len: int) -> np.ndarray:
    """
    Compute Toeplitz matrix-vector product over GF(2):
        out[i] = XOR_{j=0}^{n-1} (seed[i + (n - 1 - j)] & key_bits[j])
    for i in 0 .. out_len - 1, where len(seed) == n + out_len - 1.

    Matches `VerifiedQKD.PrivacyAmplification.toeplitzHash` bit-for-bit.
    Uses FFT-based convolution over integers mod 2 for O((n+m) log(n+m)) speed
    when n >= 512, and direct exact dot-product for smaller keys.
    """
    n = len(key_bits)
    if out_len == 0:
        return np.zeros(0, dtype=np.uint8)
    if n == 0:
        raise ValueError("Input key must be non-empty for Toeplitz hashing")
    expected_seed_len = n + out_len - 1
    if len(seed) != expected_seed_len:
        raise ValueError(f"Expected Toeplitz seed of length {expected_seed_len}, got {len(seed)}")

    s = (np.asarray(seed, dtype=np.uint8) & 1)
    x = (np.asarray(key_bits, dtype=np.uint8) & 1)

    if n * out_len <= 200_000:
        # Exact reference matrix product:
        # row i dots s[i : i + n] with reversed(x)
        x_rev = x[::-1].astype(np.int64)
        out = np.empty(out_len, dtype=np.uint8)
        s_i64 = s.astype(np.int64)
        for i in range(out_len):
            out[i] = int(np.dot(s_i64[i : i + n], x_rev)) & 1
        return out

    # Fast exact convolution via FFT (exact for n <= 2^20 because max dot product <= n < 2^52)
    x_rev = x[::-1].astype(np.float64)
    s_f = s.astype(np.float64)
    conv_len = 1 << (len(s_f) + len(x_rev) - 1).bit_length()
    # We want sum_{k=0}^{n-1} s[i + k] * x_rev[k] = cross-correlation = conv(s, x)[i + n - 1]
    prod = np.fft.irfft(np.fft.rfft(s_f, conv_len) * np.fft.rfft(x.astype(np.float64), conv_len), conv_len)
    vals = np.rint(prod[n - 1 : n - 1 + out_len]).astype(np.int64)
    return (vals & 1).astype(np.uint8)


# ---------------------------------------------------------------------------
# 4. Carter–Wegman Information-Theoretic Authentication (Universal Hash MAC)
# ---------------------------------------------------------------------------

MERSENNE_61 = (1 << 61) - 1


def carter_wegman_mac(message: bytes, auth_key_a: int, auth_key_b: int) -> int:
    """
    Information-theoretically secure Carter–Wegman polynomial MAC over F_{2^61 - 1}:
      tag = (sum_{k} chunk_k * a^{k+1} + b) mod (2^61 - 1).
    Forgery probability for any unbounded adversary is <= ceil(|msg|/7) / (2^61 - 1).
    """
    a = auth_key_a % MERSENNE_61
    b = auth_key_b % MERSENNE_61
    acc = 0
    # Split into 7-byte (56-bit < 61-bit) field elements with length framing
    padded = message + len(message).to_bytes(8, "big")
    for offset in range(0, len(padded), 7):
        chunk = int.from_bytes(padded[offset : offset + 7], "big")
        acc = ((acc + chunk) * a) % MERSENNE_61
    return (acc + b) % MERSENNE_61


def verify_carter_wegman_mac(message: bytes, tag: int, auth_key_a: int, auth_key_b: int) -> bool:
    return carter_wegman_mac(message, auth_key_a, auth_key_b) == tag


# ---------------------------------------------------------------------------
# 5. One-Time Pad (OTP) Encryption & Text/Bit Utilities
#    Bit-for-bit identical to Lean 4 `VerifiedQKD.ReconciliationAndOTP`
# ---------------------------------------------------------------------------

def text_to_bits(text: str) -> np.ndarray:
    """Encode UTF-8 text into MSB-first bit array (matching Lean 4 `bytes4ToBits`)."""
    raw = text.encode("utf-8")
    return bytes_to_bits(raw)


def bytes_to_bits(data: bytes) -> np.ndarray:
    if len(data) == 0:
        return np.zeros(0, dtype=np.uint8)
    arr = np.frombuffer(data, dtype=np.uint8)
    return np.unpackbits(arr, bitorder="big").astype(np.uint8)


def bits_to_bytes(bits: np.ndarray) -> bytes:
    b = (np.asarray(bits, dtype=np.uint8) & 1)
    if len(b) % 8 != 0:
        raise ValueError(f"Bit length {len(b)} must be a multiple of 8")
    return np.packbits(b, bitorder="big").tobytes()


def bits_to_text(bits: np.ndarray) -> str:
    return bits_to_bytes(bits).decode("utf-8", errors="replace")


def otp_encrypt(key_bits: np.ndarray, msg_bits: np.ndarray) -> np.ndarray:
    """One-Time Pad encryption: C = M XOR K."""
    if len(key_bits) < len(msg_bits):
        raise ValueError(f"OTP key length ({len(key_bits)}) < message length ({len(msg_bits)})")
    return (msg_bits ^ key_bits[: len(msg_bits)]).astype(np.uint8)


def otp_decrypt(key_bits: np.ndarray, ct_bits: np.ndarray) -> np.ndarray:
    """One-Time Pad decryption: M = C XOR K."""
    if len(key_bits) < len(ct_bits):
        raise ValueError(f"OTP key length ({len(key_bits)}) < ciphertext length ({len(ct_bits)})")
    return (ct_bits ^ key_bits[: len(ct_bits)]).astype(np.uint8)
