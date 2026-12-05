/*
 * verified_qkd_v3.h — VerifiedQKD v3 Constant-Time Cryptographic Kernel & Multi-Hop Mesh C11 ABI
 *
 * All Mersenne-127, Mersenne-61, Mesh Header CT masking, and Elastic Body CT selection
 * primitives are auto-generated directly from formally verified Lean 4 IR ASTs in
 * `lean/VerifiedQKD/VerifiedCodegen.lean` via `lake exe qkd_codegen` -> `verified_generated_m127.h`.
 */
#ifndef VERIFIED_QKD_V3_H
#define VERIFIED_QKD_V3_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Binary-compatible 128-bit field element struct (canonical elements satisfy value < 2^127 - 1,
 * i.e. hi < 2^63 and NOT (hi == 0x7FFFFFFFFFFFFFFF && lo == 0xFFFFFFFFFFFFFFFF)). */
typedef struct {
    uint64_t lo;
    uint64_t hi;
} qkd_v3_u128_t;

/* Maximum wire payload capacities representable in the 23-bit v2 / 20-bit v3 mesh headers. */
#define QKD_V3_ELASTIC_MAX_CAP_BYTES 0x7FFFFFU  /* 8,388,607 B (23-bit header length) */
#define QKD_V3_MESH_MAX_CAP_BYTES    0xFFFFFU   /* 1,048,575 B (20-bit mesh header length) */

/* ============================================================================
 * 1. Direct Exports of Lean-Generated Constant-Time Kernels
 *    (Auto-emitted into verified_generated_m127.h by `lake exe qkd_codegen`)
 * ============================================================================ */

/* Branchless reduction mod (2^127 - 1) for s < 2 * M127 (ir_ct_cond_sub_m127_correct). */
qkd_v3_u128_t qkd_v3_ct_cond_sub_m127(qkd_v3_u128_t s);

/* Branchless addition mod (2^127 - 1) for a, b < M127 (ir_m127_add_correct). */
qkd_v3_u128_t qkd_v3_m127_add(qkd_v3_u128_t a, qkd_v3_u128_t b);

/* Branchless 4-product 64x64->128 multiply mod (2^127 - 1) (ir_m127_mul_correct). */
qkd_v3_u128_t qkd_v3_m127_mul(qkd_v3_u128_t a, qkd_v3_u128_t b);

/* Branchless zero-division Mersenne-127 FMA: (w + r * acc) mod (2^127 - 1)
 * Proven bit-for-bit equal to FastMersenne.mersenne127Fma (ir_m127_fma_eq_mersenne127Fma). */
qkd_v3_u128_t qkd_v3_m127_fma(qkd_v3_u128_t w, qkd_v3_u128_t r, qkd_v3_u128_t acc);

/* Branchless zero-division Mersenne-61 FMA: (w + r * acc) mod (2^61 - 1)
 * Proven bit-for-bit equal to FastMersenne.mersenne61Fma (ir_m61_fma_eq_mersenne61Fma). */
uint64_t qkd_v3_m61_fma(uint64_t w, uint64_t r, uint64_t acc);

/* Direct exports of verified Mesh Header & Elastic Byte CT primitives (for differential auditing). */
uint64_t qkd_v3_mesh_header_mask_ct(
    uint64_t is_real,
    uint64_t next_hop_id,
    uint64_t ttl,
    uint64_t safe_len,
    uint64_t k_hdr,
    uint64_t r_hdr
);

uint64_t qkd_v3_mesh_header_unmask_ct(
    uint64_t hdr_ct,
    uint64_t k_hdr,
    uint64_t tag_ok
);

uint64_t qkd_v3_elastic_byte_select_ct(
    uint64_t idx,
    uint64_t eff_len,
    uint64_t real_mask,
    uint64_t msg_byte,
    uint64_t key_byte,
    uint64_t qrng_byte
);

/* ============================================================================
 * 2. 4-Way ILP Horner Polynomial MAC over Certified F_{2^127-1}
 *    Built strictly on Lean-generated qkd_gen_m127_{fma,mul,add}!
 * ============================================================================ */

/* v2-compatible 2-word AAD (epoch_id, slot_seq) over explicit 128-bit field words. */
qkd_v3_u128_t qkd_v3_horner4_m127_aad_words(
    uint64_t epoch_id,
    uint64_t slot_seq,
    const qkd_v3_u128_t *words,
    size_t k,
    qkd_v3_u128_t r,
    qkd_v3_u128_t pad
);

/* v2-compatible 2-word AAD (epoch_id, slot_seq) over arbitrary byte buffer (15B = 120-bit chunks). */
qkd_v3_u128_t qkd_v3_horner4_m127_aad_bytes120(
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *data,
    size_t len_bytes,
    qkd_v3_u128_t r,
    qkd_v3_u128_t pad
);

/* v3 Per-Hop Mesh AAD over F_{2^127-1} (injective 2-word packing):
 *   aad0 = { lo = epoch_id, hi = (uint64_t)edge_id } = epoch_id + 2^64 * edge_id (< 2^96 < M127)
 *   aad1 = { lo = slot_seq, hi = (uint64_t)hop_idx } = slot_seq + 2^64 * hop_idx (< 2^80 < M127)
 * Reduces bit-for-bit to qkd_v3_horner4_m127_aad_bytes120 when edge_id == 0 && hop_idx == 0! */
qkd_v3_u128_t qkd_v3_horner4_m127_mesh_aad_bytes120(
    uint64_t epoch_id,
    uint32_t edge_id,
    uint16_t hop_idx,
    uint64_t slot_seq,
    const uint8_t *data,
    size_t len_bytes,
    qkd_v3_u128_t r,
    qkd_v3_u128_t pad
);

/* ============================================================================
 * 3. Constant-Time Point-to-Point ElasticOpaque v2-Compatible Framing
 *    Wire format: [3-byte LE header] || [cap_bytes body] + 127-bit M127 AAD tag
 * ============================================================================ */

size_t qkd_v3_elastic_encrypt_ct(
    uint8_t *out_wire,           /* size: 3 + cap_bytes */
    qkd_v3_u128_t *out_tag,
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *msg_padded,   /* size: cap_bytes */
    uint32_t msg_len,            /* 0..cap_bytes */
    uint8_t is_real,             /* 0 = chaff, 1 = real */
    uint32_t cap_bytes,          /* <= 8,388,607 */
    const uint8_t *qkd_hdr_key,  /* 3 bytes */
    const uint8_t *qkd_body_key, /* cap_bytes */
    const uint8_t *local_qrng,   /* 3 + cap_bytes */
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
);

int qkd_v3_elastic_decrypt_ct(
    uint8_t *out_msg_padded,     /* size: cap_bytes */
    uint32_t *out_msg_len,
    uint8_t *out_is_real,
    size_t *out_qkd_enc_bits_consumed,
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *in_wire,      /* size: 3 + cap_bytes */
    qkd_v3_u128_t in_tag,
    uint32_t cap_bytes,
    const uint8_t *qkd_hdr_key,  /* 3 bytes */
    const uint8_t *qkd_body_key, /* cap_bytes */
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
);

/* ============================================================================
 * 4. Constant-Time Multi-Hop QKD Mesh Per-Hop Framing (Locked v3 ABI)
 *    Wire format: [4-byte LE Mesh Header] || [cap_bytes body] + 127-bit M127 Mesh-AAD tag
 *    32-bit Header layout:
 *      bit  0     (1b): is_real     (0 = CHAFF, 1 = REAL)
 *      bits 1..7  (7b): next_hop_id (0..127; 0 = local final destination)
 *      bits 8..11 (4b): ttl         (0..15)
 *      bits 12..31(20b): msg_len    (0..1,048,575 B)
 *    QKD encryption bits consumed:
 *      CHAFF: 1 bit  (+ 127-bit MAC pad = 128 shared QKD bits total!)
 *      REAL : 32 + 8 * min(msg_len, cap_bytes) bits (+ 127-bit MAC pad)
 * ============================================================================ */

size_t qkd_v3_mesh_hop_encrypt_ct(
    uint8_t *out_wire,            /* size: 4 + cap_bytes */
    qkd_v3_u128_t *out_tag,
    uint64_t epoch_id,
    uint32_t edge_id,
    uint16_t hop_idx,
    uint64_t slot_seq,
    const uint8_t *msg_padded,    /* size: cap_bytes */
    uint32_t msg_len,             /* 0..cap_bytes */
    uint8_t is_real,              /* 0 = chaff, 1 = real */
    uint8_t next_hop_id,          /* 0..127 */
    uint8_t ttl,                  /* 0..15 */
    uint32_t cap_bytes,           /* <= 1,048,575 */
    const uint8_t *qkd_hdr_key,   /* 4 bytes */
    const uint8_t *qkd_body_key,  /* cap_bytes */
    const uint8_t *local_qrng,    /* 4 + cap_bytes */
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
);

int qkd_v3_mesh_hop_decrypt_ct(
    uint8_t *out_msg_padded,      /* size: cap_bytes */
    uint32_t *out_msg_len,
    uint8_t *out_is_real,
    uint8_t *out_next_hop_id,
    uint8_t *out_ttl,
    size_t *out_qkd_enc_bits_consumed,
    uint64_t epoch_id,
    uint32_t edge_id,
    uint16_t hop_idx,
    uint64_t slot_seq,
    const uint8_t *in_wire,       /* size: 4 + cap_bytes */
    qkd_v3_u128_t in_tag,
    uint32_t cap_bytes,
    const uint8_t *qkd_hdr_key,   /* 4 bytes */
    const uint8_t *qkd_body_key,  /* cap_bytes */
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
);

#ifdef __cplusplus
}
#endif

#endif /* VERIFIED_QKD_V3_H */
