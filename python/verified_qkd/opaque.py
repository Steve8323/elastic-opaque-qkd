"""
OpaqueFrame-QKD: Information-Theoretically Optimal Length-, Category-, Format-,
and Activity-Hiding Authenticated QKD Framing.

Matches `lean/VerifiedQKD/OpaqueFrame.lean` bit-for-bit:
  - Optimal (B + 1)-bit framing: exact Pigeonhole lower bound (1 bit overhead!)
  - Exact zero-waste bijection onto {0,1}^(B+1):
      * 2^(B+1) - 1 real binary messages of length 0 <= |m| <= B  (m || [1] || 0^(B-|m|))
      * 1 built-in indistinguishable Chaff / Cover-Traffic frame  (0^(B+1))
  - Encrypt-then-MAC using Carter–Wegman GF(2) Toeplitz One-Time MAC:
      * Exact 1 / 2^t unforgeability against known-category bit-flipping
      * Exact 0-bit leakage from both ciphertext and MAC tag
  - Multi-frame constant-rate streaming (`OpaqueStream`) with chaff padding
"""

from __future__ import annotations

from dataclasses import dataclass
import numpy as np

from verified_qkd.postproc import (
    bits_to_bytes,
    bytes_to_bits,
    otp_decrypt,
    otp_encrypt,
    toeplitz_hash,
)


@dataclass(frozen=True)
class AuthOpaqueCiphertext:
    ct_bits: np.ndarray   # uint8 shape (B + 1,)
    tag_bits: np.ndarray  # uint8 shape (t,)


def encode_opaque_frame(msg_bits: np.ndarray | None, capacity_bits: int) -> np.ndarray:
    """
    Optimal (B + 1)-bit OpaqueFrame encoder (bit-for-bit identical to Lean 4 `encodeOpaque`):
      - None (Chaff / Cover Traffic) -> all zeros 0^(B+1)
      - msg_bits (len L <= B)        -> msg_bits || [1] || 0^(B - L)
    """
    frame = np.zeros(capacity_bits + 1, dtype=np.uint8)
    if msg_bits is None:
        return frame
    m = (np.asarray(msg_bits, dtype=np.uint8) & 1)
    if len(m) > capacity_bits:
        raise ValueError(f"Message length {len(m)} exceeds frame capacity {capacity_bits} bits")
    frame[: len(m)] = m
    frame[len(m)] = 1  # Sentinel 1 bit
    return frame


def decode_opaque_frame(frame_bits: np.ndarray) -> np.ndarray | None:
    """
    Optimal (B + 1)-bit OpaqueFrame decoder (bit-for-bit identical to Lean 4 `decodeOpaque`):
      - Scans from the right for the last `1` bit.
      - If no `1` bit exists (all zeros), returns None (Chaff / Cover Traffic frame).
      - Otherwise returns all bits strictly before the sentinel `1`.
    """
    f = (np.asarray(frame_bits, dtype=np.uint8) & 1)
    ones = np.flatnonzero(f)
    if len(ones) == 0:
        return None
    sentinel_idx = int(ones[-1])
    return f[:sentinel_idx].copy()


def cw_toeplitz_mac(mac_seed: np.ndarray, mac_pad: np.ndarray, ct_bits: np.ndarray) -> np.ndarray:
    """
    Carter–Wegman GF(2) Toeplitz One-Time MAC (bit-for-bit identical to Lean 4 `cwToeplitzMac`):
        tag = T(mac_seed) · ct_bits XOR mac_pad.
    Forgery probability for any ct' != ct is provably exact 1 / 2^len(mac_pad).
    """
    t = len(mac_pad)
    h = toeplitz_hash(mac_seed, ct_bits, t)
    return (h ^ (np.asarray(mac_pad, dtype=np.uint8) & 1)).astype(np.uint8)


def auth_opaque_encrypt(
    enc_key: np.ndarray,
    mac_seed: np.ndarray,
    mac_pad: np.ndarray,
    msg_bits: np.ndarray | None,
    capacity_bits: int,
) -> AuthOpaqueCiphertext:
    """Encrypt-then-MAC OpaqueFrame-QKD sender."""
    if len(enc_key) != capacity_bits + 1:
        raise ValueError(f"Expected enc_key of length {capacity_bits + 1}, got {len(enc_key)}")
    frame = encode_opaque_frame(msg_bits, capacity_bits)
    ct = otp_encrypt(enc_key, frame)
    tag = cw_toeplitz_mac(mac_seed, mac_pad, ct)
    return AuthOpaqueCiphertext(ct_bits=ct, tag_bits=tag)


def auth_opaque_decrypt(
    enc_key: np.ndarray,
    mac_seed: np.ndarray,
    mac_pad: np.ndarray,
    ac: AuthOpaqueCiphertext,
) -> tuple[bool, np.ndarray | None]:
    """
    Verify-then-Decrypt OpaqueFrame-QKD receiver.
    Returns `(True, payload_or_None_if_chaff)` if authentic, or `(False, None)` if tampered!
    """
    expected_tag = cw_toeplitz_mac(mac_seed, mac_pad, ac.ct_bits)
    if not np.array_equal(expected_tag, ac.tag_bits):
        return False, None
    plain_frame = otp_decrypt(enc_key, ac.ct_bits)
    return True, decode_opaque_frame(plain_frame)


# ---------------------------------------------------------------------------
# Multi-Frame Constant-Rate OpaqueStream (for Videos, Documents, & Chaff)
# ---------------------------------------------------------------------------

@dataclass
class OpaqueStreamPacket:
    frames: list[AuthOpaqueCiphertext]
    capacity_bits: int
    mac_tag_bits: int


def encrypt_opaque_stream(
    payload_bytes: bytes | None,
    n_frames: int,
    capacity_bits: int,
    mac_tag_bits: int,
    key_pool: np.ndarray,
) -> tuple[OpaqueStreamPacket, int]:
    """
    Pack an arbitrary-length document/video/command (or None for pure idle chaff)
    into an exact constant-rate stream of `n_frames` authenticated OpaqueFrames,
    filling unused frame slots with indistinguishable Chaff frames (`None`).

    Returns `(packet, key_bits_consumed)`.
    Note: `key_bits_consumed` is CONSTANT for every input category and length!
    """
    frame_bits = capacity_bits + 1
    seed_bits = capacity_bits + mac_tag_bits
    per_frame_key = frame_bits + seed_bits + mac_tag_bits
    total_key_needed = n_frames * per_frame_key
    if len(key_pool) < total_key_needed:
        raise ValueError(f"Need {total_key_needed} QKD key bits for stream, got {len(key_pool)}")

    chunks: list[np.ndarray | None] = []
    if payload_bytes is not None:
        all_bits = bytes_to_bits(payload_bytes)
        if len(all_bits) > n_frames * capacity_bits:
            raise ValueError(
                f"Payload ({len(all_bits)} bits) exceeds stream capacity ({n_frames * capacity_bits} bits)"
            )
        if len(all_bits) == 0:
            chunks.append(np.zeros(0, dtype=np.uint8))
        else:
            for offset in range(0, len(all_bits), capacity_bits):
                chunks.append(all_bits[offset : offset + capacity_bits])

    # Pad remaining frame slots with indistinguishable Chaff frames!
    while len(chunks) < n_frames:
        chunks.append(None)

    frames: list[AuthOpaqueCiphertext] = []
    cursor = 0
    for chunk in chunks:
        enc_key = key_pool[cursor : cursor + frame_bits]
        cursor += frame_bits
        mac_seed = key_pool[cursor : cursor + seed_bits]
        cursor += seed_bits
        mac_pad = key_pool[cursor : cursor + mac_tag_bits]
        cursor += mac_tag_bits
        frames.append(auth_opaque_encrypt(enc_key, mac_seed, mac_pad, chunk, capacity_bits))

    return OpaqueStreamPacket(frames=frames, capacity_bits=capacity_bits, mac_tag_bits=mac_tag_bits), cursor


def decrypt_opaque_stream(
    packet: OpaqueStreamPacket,
    key_pool: np.ndarray,
) -> tuple[bool, bytes | None]:
    """
    Verify every frame's Carter–Wegman MAC and reassemble the exact original bytes
    (or return `(True, None)` if the entire stream was idle chaff!).
    Returns `(False, None)` if ANY single bit in ANY frame was tampered with.
    """
    frame_bits = packet.capacity_bits + 1
    seed_bits = packet.capacity_bits + packet.mac_tag_bits
    cursor = 0
    collected: list[np.ndarray] = []
    saw_real_frame = False

    for ac in packet.frames:
        enc_key = key_pool[cursor : cursor + frame_bits]
        cursor += frame_bits
        mac_seed = key_pool[cursor : cursor + seed_bits]
        cursor += seed_bits
        mac_pad = key_pool[cursor : cursor + packet.mac_tag_bits]
        cursor += packet.mac_tag_bits

        ok, payload = auth_opaque_decrypt(enc_key, mac_seed, mac_pad, ac)
        if not ok:
            return False, None
        if payload is not None:
            saw_real_frame = True
            collected.append(payload)

    if not saw_real_frame:
        return True, None
    merged = np.concatenate(collected) if collected else np.zeros(0, dtype=np.uint8)
    return True, bits_to_bytes(merged)


# ---------------------------------------------------------------------------
# Adversarial Category-Fingerprinting & Malleability Benchmark
# ---------------------------------------------------------------------------

SAMPLE_CATEGORIES: dict[str, bytes | None] = {
    # Realistic MP4/H.264 video container header (48 bytes = 384 bits)
    "mp4_video_header": (
        b"\x00\x00\x00\x18ftypisom\x00\x00\x02\x00isomiso2"
        b"\x00\x00\x00\x10mdat\x00\x00\x00\x01\x67\x42\x00\x1e\x9a\x74\x05\x01"
        b"\x00\x00\x00\x00\x00\x00\x00\x00"
    ),
    # Realistic PNG image header + IHDR (24 bytes = 192 bits)
    "png_image_header": (
        b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR\x00\x00\x07\x80\x00\x00\x04\x38"
    ),
    # Short command (2 bytes = 16 bits)
    "short_cmd_NO": b"NO",
    # Idle / No real message sent (Chaff / Cover Traffic)
    "idle_chaff": None,
}


def run_category_hiding_benchmark(
    n_trials_per_category: int = 200,
    capacity_bits: int = 512,
    mac_tag_bits: int = 32,
    seed: int = 2026,
) -> dict:
    """
    Empirically benchmark an eavesdropper attempting to classify 4 radically different
    document categories (MP4 video header, PNG image header, 2-byte "NO", and Idle/Chaff)
    AND attempting a 1-bit header-tampering attack:
      - Standard QKD + OTP: 100% category classification accuracy (length/presence leak!)
        & 100% undetected malleability.
      - OpaqueFrame-QKD: ~25% accuracy (exact 1/4 random guessing!), 1-bit frame overhead
        (exact Pigeonhole limit), & 0% undetected tampering!
    """
    rng = np.random.default_rng(seed)
    cat_names = list(SAMPLE_CATEGORIES.keys())
    len_to_cat = {
        (0 if v is None else len(v) * 8): name for name, v in SAMPLE_CATEGORIES.items()
    }

    std_correct = 0
    opaque_correct_len_and_weight = 0
    std_tamper_accepted = 0
    opaque_tamper_accepted = 0
    opaque_roundtrip_ok = 0
    total = n_trials_per_category * len(cat_names)

    # Track empirical ciphertext bit balance (should be 0.500 across ALL categories!)
    bit_means: dict[str, list[float]] = {c: [] for c in cat_names}
    ct_lengths_std: dict[str, int] = {}
    ct_lengths_opaque: dict[str, int] = {}

    frame_bits = capacity_bits + 1
    seed_bits = capacity_bits + mac_tag_bits

    for cat in cat_names:
        raw = SAMPLE_CATEGORIES[cat]
        msg_bits = None if raw is None else bytes_to_bits(raw)

        for _ in range(n_trials_per_category):
            # --- 1. Standard variable-length QKD + OTP ---
            if msg_bits is None:
                std_ct_len = 0
                std_tamper_accepted += 1  # Unauthenticated!
            else:
                std_k = rng.integers(0, 2, size=len(msg_bits), dtype=np.uint8)
                std_ct = otp_encrypt(std_k, msg_bits)
                std_ct_len = len(std_ct)
                # Flip bit 0: unauthenticated OTP silently accepts!
                tampered_std = std_ct.copy()
                tampered_std[0] ^= 1
                if not np.array_equal(otp_decrypt(std_k, tampered_std), msg_bits):
                    std_tamper_accepted += 1
            ct_lengths_std[cat] = std_ct_len
            # Length distinguisher on standard OTP
            if len_to_cat.get(std_ct_len) == cat:
                std_correct += 1

            # --- 2. OpaqueFrame-QKD (Optimal (B+1)-bit frame + CW Toeplitz MAC) ---
            enc_key = rng.integers(0, 2, size=frame_bits, dtype=np.uint8)
            mac_seed = rng.integers(0, 2, size=seed_bits, dtype=np.uint8)
            mac_pad = rng.integers(0, 2, size=mac_tag_bits, dtype=np.uint8)

            ac = auth_opaque_encrypt(enc_key, mac_seed, mac_pad, msg_bits, capacity_bits)
            ct_lengths_opaque[cat] = len(ac.ct_bits)
            bit_means[cat].append(float(np.mean(ac.ct_bits)))

            # Verify exact roundtrip recovery
            ok, dec = auth_opaque_decrypt(enc_key, mac_seed, mac_pad, ac)
            if ok:
                if msg_bits is None and dec is None:
                    opaque_roundtrip_ok += 1
                elif msg_bits is not None and dec is not None and np.array_equal(dec, msg_bits):
                    opaque_roundtrip_ok += 1

            # Try 1-bit known-header tampering on OpaqueFrame ciphertext
            tampered_ct = ac.ct_bits.copy()
            tampered_ct[0] ^= 1
            ok_tamper, _ = auth_opaque_decrypt(
                enc_key, mac_seed, mac_pad, AuthOpaqueCiphertext(tampered_ct, ac.tag_bits)
            )
            if ok_tamper:
                opaque_tamper_accepted += 1

            # Best Eve can do on OpaqueFrame: inspect length (constant!) + Hamming weight quartile
            # Every category has identical length = capacity_bits + 1 and identical Binomial(B+1, 0.5)
            hw = int(np.sum(ac.ct_bits))
            mu = frame_bits * 0.5
            sd = (frame_bits * 0.25) ** 0.5
            guess_idx = 0 if hw < mu - 0.674 * sd else (1 if hw < mu else (2 if hw < mu + 0.674 * sd else 3))
            if cat_names[guess_idx] == cat:
                opaque_correct_len_and_weight += 1

    return {
        "n_trials_total": total,
        "capacity_bits": capacity_bits,
        "optimal_frame_bits": frame_bits,
        "mac_tag_bits": mac_tag_bits,
        "standard_otp_ct_lengths": ct_lengths_std,
        "opaque_frame_ct_lengths": ct_lengths_opaque,
        "standard_otp_eve_category_accuracy": std_correct / total,
        "opaque_frame_eve_category_accuracy": opaque_correct_len_and_weight / total,
        "random_guessing_baseline": 1.0 / len(cat_names),
        "standard_otp_tamper_bypass_rate": std_tamper_accepted / total,
        "opaque_frame_tamper_bypass_rate": opaque_tamper_accepted / total,
        "opaque_frame_roundtrip_accuracy": opaque_roundtrip_ok / total,
        "opaque_frame_ct_bit_means": {c: float(np.mean(v)) for c, v in bit_means.items()},
    }
