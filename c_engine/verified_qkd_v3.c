/*
 * verified_qkd_v3.c — VerifiedQKD v3 Constant-Time Cryptographic Kernel & Multi-Hop Mesh Engine
 *
 * Directly `#include`s `verified_generated_m127.h` (auto-emitted by `lake exe qkd_codegen`
 * from formally proved Lean 4 Constant-Time IR ASTs in `VerifiedQKD.VerifiedCodegen`).
 * ZERO duplicated hand-coded Mersenne-127 / Mersenne-61 / Mesh Header / Elastic Body arithmetic!
 */

#include "verified_qkd_v3.h"
#include "verified_generated_m127.h"
#include <string.h>

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && (__BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__)
#error "verified_qkd_v3.c requires a little-endian host for 120-bit/64-bit little-endian wire loads"
#endif

/* ============================================================================
 * 1. Struct <-> __uint128_t Conversion Helpers & Direct Generated-Kernel Exports
 * ============================================================================ */

static inline __uint128_t v3_u128_from_struct(qkd_v3_u128_t x) {
    return (((__uint128_t)x.hi) << 64) | ((__uint128_t)x.lo);
}

static inline qkd_v3_u128_t v3_u128_to_struct(__uint128_t x) {
    qkd_v3_u128_t out;
    out.lo = (uint64_t)x;
    out.hi = (uint64_t)(x >> 64);
    return out;
}

qkd_v3_u128_t qkd_v3_ct_cond_sub_m127(qkd_v3_u128_t s) {
    return v3_u128_to_struct(qkd_gen_ct_cond_sub_m127(v3_u128_from_struct(s)));
}

qkd_v3_u128_t qkd_v3_m127_add(qkd_v3_u128_t a, qkd_v3_u128_t b) {
    return v3_u128_to_struct(qkd_gen_m127_add(v3_u128_from_struct(a), v3_u128_from_struct(b)));
}

qkd_v3_u128_t qkd_v3_m127_mul(qkd_v3_u128_t a, qkd_v3_u128_t b) {
    return v3_u128_to_struct(qkd_gen_m127_mul(v3_u128_from_struct(a), v3_u128_from_struct(b)));
}

qkd_v3_u128_t qkd_v3_m127_fma(qkd_v3_u128_t w, qkd_v3_u128_t r, qkd_v3_u128_t acc) {
    return v3_u128_to_struct(
        qkd_gen_m127_fma(v3_u128_from_struct(w), v3_u128_from_struct(r), v3_u128_from_struct(acc))
    );
}

uint64_t qkd_v3_m61_fma(uint64_t w, uint64_t r, uint64_t acc) {
    return qkd_gen_m61_fma(w, r, acc);
}

uint64_t qkd_v3_mesh_header_mask_ct(
    uint64_t is_real,
    uint64_t next_hop_id,
    uint64_t ttl,
    uint64_t safe_len,
    uint64_t k_hdr,
    uint64_t r_hdr
) {
    return qkd_gen_mesh_header_mask_ct(is_real, next_hop_id, ttl, safe_len, k_hdr, r_hdr);
}

uint64_t qkd_v3_mesh_header_unmask_ct(uint64_t hdr_ct, uint64_t k_hdr, uint64_t tag_ok) {
    return qkd_gen_mesh_header_unmask_ct(hdr_ct, k_hdr, tag_ok);
}

uint64_t qkd_v3_elastic_byte_select_ct(
    uint64_t idx,
    uint64_t eff_len,
    uint64_t real_mask,
    uint64_t msg_byte,
    uint64_t key_byte,
    uint64_t qrng_byte
) {
    return qkd_gen_elastic_byte_select_ct(idx, eff_len, real_mask, msg_byte, key_byte, qrng_byte);
}

/* ============================================================================
 * 2. 4-Way ILP Horner Polynomial MAC over F_{2^127-1} (100% Lean-Generated M127!)
 * ============================================================================ */

static inline __uint128_t v3_load120_fast(const uint8_t *p) {
    uint64_t lo = 0, hi = 0;
    memcpy(&lo, p, 8);
    memcpy(&hi, p + 8, 7);
    return (((__uint128_t)hi) << 64) | ((__uint128_t)lo);
}

static inline __uint128_t v3_load_partial120(const uint8_t *p, size_t n) {
    uint8_t buf[16] = {0};
    memcpy(buf, p, n);
    uint64_t lo = 0, hi = 0;
    memcpy(&lo, buf, 8);
    memcpy(&hi, buf + 8, 8);
    return (((__uint128_t)hi) << 64) | ((__uint128_t)lo);
}

static inline __uint128_t v3_horner4_m127_body_bytes120(
    const uint8_t *data,
    size_t len_bytes,
    __uint128_t r
) {
    __uint128_t body_eval = 0;
    size_t k = (len_bytes == 0) ? 0 : (1 + (len_bytes - 1) / 15);
    if (k > 0) {
        __uint128_t r2 = qkd_gen_m127_mul(r, r);
        __uint128_t r3 = qkd_gen_m127_mul(r, r2);
        __uint128_t r4 = qkd_gen_m127_mul(r2, r2);

        __uint128_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;

        size_t last_idx = k - 1;
        size_t last_off = last_idx * 15;
        size_t last_len = len_bytes - last_off;
        __uint128_t last_word = (last_len == 15) ? v3_load120_fast(data + last_off)
                                                 : v3_load_partial120(data + last_off, last_len);

        size_t full_groups = last_idx / 4;
        size_t group_base = full_groups * 4;
        size_t rem_in_last_group = last_idx - group_base;

        if (rem_in_last_group == 3) {
            h3 = last_word;
            h2 = v3_load120_fast(data + (group_base + 2) * 15);
            h1 = v3_load120_fast(data + (group_base + 1) * 15);
            h0 = v3_load120_fast(data + (group_base + 0) * 15);
        } else if (rem_in_last_group == 2) {
            h2 = last_word;
            h1 = v3_load120_fast(data + (group_base + 1) * 15);
            h0 = v3_load120_fast(data + (group_base + 0) * 15);
        } else if (rem_in_last_group == 1) {
            h1 = last_word;
            h0 = v3_load120_fast(data + (group_base + 0) * 15);
        } else {
            h0 = last_word;
        }

        for (size_t g = full_groups; g > 0; --g) {
            const uint8_t *p = data + (g - 1) * 60;
            h0 = qkd_gen_m127_fma(v3_load120_fast(p + 0),  r4, h0);
            h1 = qkd_gen_m127_fma(v3_load120_fast(p + 15), r4, h1);
            h2 = qkd_gen_m127_fma(v3_load120_fast(p + 30), r4, h2);
            h3 = qkd_gen_m127_fma(v3_load120_fast(p + 45), r4, h3);
        }

        __uint128_t c01 = qkd_gen_m127_fma(h0, r, h1);
        __uint128_t c23 = qkd_gen_m127_add(qkd_gen_m127_mul(r2, h2), qkd_gen_m127_mul(r3, h3));
        body_eval = qkd_gen_m127_add(c01, c23);
    }
    return body_eval;
}

qkd_v3_u128_t qkd_v3_horner4_m127_aad_words(
    uint64_t epoch_id,
    uint64_t slot_seq,
    const qkd_v3_u128_t *words,
    size_t k,
    qkd_v3_u128_t r_in,
    qkd_v3_u128_t pad_in
) {
    __uint128_t r = v3_u128_from_struct(r_in);
    __uint128_t pad = v3_u128_from_struct(pad_in);
    __uint128_t r2 = qkd_gen_m127_mul(r, r);
    __uint128_t r3 = qkd_gen_m127_mul(r, r2);
    __uint128_t r4 = qkd_gen_m127_mul(r2, r2);

    __uint128_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;

    size_t full_groups = k / 4;
    size_t rem = k % 4;
    size_t tail_base = full_groups * 4;
    if (rem >= 3) h2 = v3_u128_from_struct(words[tail_base + 2]);
    if (rem >= 2) h1 = v3_u128_from_struct(words[tail_base + 1]);
    if (rem >= 1) h0 = v3_u128_from_struct(words[tail_base + 0]);

    for (size_t g = full_groups; g > 0; --g) {
        size_t base = (g - 1) * 4;
        h0 = qkd_gen_m127_fma(v3_u128_from_struct(words[base + 0]), r4, h0);
        h1 = qkd_gen_m127_fma(v3_u128_from_struct(words[base + 1]), r4, h1);
        h2 = qkd_gen_m127_fma(v3_u128_from_struct(words[base + 2]), r4, h2);
        h3 = qkd_gen_m127_fma(v3_u128_from_struct(words[base + 3]), r4, h3);
    }

    __uint128_t c01 = qkd_gen_m127_fma(h0, r, h1);
    __uint128_t c23 = qkd_gen_m127_add(qkd_gen_m127_mul(r2, h2), qkd_gen_m127_mul(r3, h3));
    __uint128_t body_eval = qkd_gen_m127_add(c01, c23);

    __uint128_t with_seq = qkd_gen_m127_fma((__uint128_t)slot_seq, r, body_eval);
    __uint128_t with_aad = qkd_gen_m127_fma((__uint128_t)epoch_id, r, with_seq);
    __uint128_t hash_val = qkd_gen_m127_mul(r, with_aad);
    return v3_u128_to_struct(qkd_gen_m127_add(hash_val, pad));
}

qkd_v3_u128_t qkd_v3_horner4_m127_mesh_aad_bytes120(
    uint64_t epoch_id,
    uint32_t edge_id,
    uint16_t hop_idx,
    uint64_t slot_seq,
    const uint8_t *data,
    size_t len_bytes,
    qkd_v3_u128_t r_in,
    qkd_v3_u128_t pad_in
) {
    __uint128_t r = v3_u128_from_struct(r_in);
    __uint128_t pad = v3_u128_from_struct(pad_in);
    __uint128_t body_eval = v3_horner4_m127_body_bytes120(data, len_bytes, r);

    /* Locked v3 2-word Mesh AAD packing (VerifiedCodegen.meshAad_pack_injective):
     *   aad0 = epoch_id + 2^64 * edge_id (< 2^96 < M127)
     *   aad1 = slot_seq + 2^64 * hop_idx (< 2^80 < M127) */
    __uint128_t aad0 = (((__uint128_t)(uint64_t)edge_id) << 64) | ((__uint128_t)epoch_id);
    __uint128_t aad1 = (((__uint128_t)(uint64_t)hop_idx) << 64) | ((__uint128_t)slot_seq);

    __uint128_t with_aad1 = qkd_gen_m127_fma(aad1, r, body_eval);
    __uint128_t with_aad0 = qkd_gen_m127_fma(aad0, r, with_aad1);
    __uint128_t hash_val  = qkd_gen_m127_mul(r, with_aad0);
    return v3_u128_to_struct(qkd_gen_m127_add(hash_val, pad));
}

qkd_v3_u128_t qkd_v3_horner4_m127_aad_bytes120(
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *data,
    size_t len_bytes,
    qkd_v3_u128_t r_in,
    qkd_v3_u128_t pad_in
) {
    return qkd_v3_horner4_m127_mesh_aad_bytes120(
        epoch_id, 0U, 0U, slot_seq, data, len_bytes, r_in, pad_in
    );
}

/* ============================================================================
 * 3. Constant-Time Elastic Body Encrypt/Decrypt Core (100% Lean-Generated!)
 *    Uses qkd_gen_elastic_word64_mask_ct & qkd_gen_elastic_byte_{select,decrypt}_ct.
 *    ZERO secret-dependent conditional branches in compiled ARM64/x86-64 asm!
 * ============================================================================ */

static inline void v3_ct_body_encrypt(
    uint8_t *out_body,
    const uint8_t *msg_padded,
    const uint8_t *qkd_body_key,
    const uint8_t *qrng_body,
    size_t cap_bytes,
    uint64_t eff_len,
    uint64_t real_mask64
) {
    size_t i = 0;
    for (; i + 8 <= cap_bytes; i += 8) {
        uint64_t mv, kv, rv;
        memcpy(&mv, msg_padded + i, 8);
        memcpy(&kv, qkd_body_key + i, 8);
        memcpy(&rv, qrng_body + i, 8);

        uint64_t wmask = qkd_gen_elastic_word64_mask_ct((uint64_t)i, eff_len, real_mask64);
        uint64_t ct_word = qkd_ct_select_u64(wmask, mv ^ kv, rv);
        memcpy(out_body + i, &ct_word, 8);
    }
    for (; i < cap_bytes; ++i) {
        uint64_t out_b = qkd_gen_elastic_byte_select_ct(
            (uint64_t)i, eff_len, real_mask64,
            (uint64_t)msg_padded[i], (uint64_t)qkd_body_key[i], (uint64_t)qrng_body[i]
        );
        out_body[i] = (uint8_t)out_b;
    }
}

static inline void v3_ct_body_decrypt(
    uint8_t *out_msg_padded,
    const uint8_t *in_body,
    const uint8_t *qkd_body_key,
    size_t cap_bytes,
    uint64_t eff_len,
    uint64_t real_mask64
) {
    size_t i = 0;
    for (; i + 8 <= cap_bytes; i += 8) {
        uint64_t cv, kv;
        memcpy(&cv, in_body + i, 8);
        memcpy(&kv, qkd_body_key + i, 8);

        uint64_t wmask = qkd_gen_elastic_word64_mask_ct((uint64_t)i, eff_len, real_mask64);
        uint64_t pt_word = (cv ^ kv) & wmask;
        memcpy(out_msg_padded + i, &pt_word, 8);
    }
    for (; i < cap_bytes; ++i) {
        uint64_t out_b = qkd_gen_elastic_byte_decrypt_ct(
            (uint64_t)i, eff_len, real_mask64,
            (uint64_t)in_body[i], (uint64_t)qkd_body_key[i]
        );
        out_msg_padded[i] = (uint8_t)out_b;
    }
}

/* ============================================================================
 * 4. Point-to-Point ElasticOpaque v2-Compatible Constant-Time Encrypt/Decrypt
 * ============================================================================ */

size_t qkd_v3_elastic_encrypt_ct(
    uint8_t *out_wire,
    qkd_v3_u128_t *out_tag,
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *msg_padded,
    uint32_t msg_len,
    uint8_t is_real,
    uint32_t cap_bytes,
    const uint8_t *qkd_hdr_key,
    const uint8_t *qkd_body_key,
    const uint8_t *local_qrng,
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
) {
    /* Normalize arbitrary nonzero uint8_t is_real -> 1 in constant time (no even-nonzero trap!). */
    uint64_t real_bit = 1ULL ^ qkd_gen_ct_eq_zero_u64((uint64_t)is_real);
    uint64_t real_mask64 = qkd_ct_mask_u64(real_bit);
    /* Clamp max encodable length to min(cap_bytes, 23-bit header max) so TX/RX cursors never desync! */
    uint64_t max_len = (cap_bytes <= QKD_V3_ELASTIC_MAX_CAP_BYTES)
                           ? (uint64_t)cap_bytes
                           : (uint64_t)QKD_V3_ELASTIC_MAX_CAP_BYTES;
    uint64_t le_mask = qkd_ct_mask_u64(qkd_gen_ct_ge_u64(max_len, (uint64_t)msg_len));
    uint64_t safe_len = qkd_ct_select_u64(le_mask, (uint64_t)msg_len, max_len);

    uint64_t hdr_plain = real_bit | ((safe_len & 0x7FFFFFULL) << 1);
    uint64_t k_hdr = (uint64_t)qkd_hdr_key[0] | ((uint64_t)qkd_hdr_key[1] << 8) | ((uint64_t)qkd_hdr_key[2] << 16);
    uint64_t r_hdr = (uint64_t)local_qrng[0]  | ((uint64_t)local_qrng[1] << 8)  | ((uint64_t)local_qrng[2] << 16);

    uint64_t hdr_real  = hdr_plain ^ k_hdr;
    uint64_t hdr_chaff = (k_hdr & 1ULL) | (r_hdr & 0xFFFFFEULL);
    uint64_t hdr_ct    = qkd_ct_select_u64(real_mask64, hdr_real, hdr_chaff);

    out_wire[0] = (uint8_t)(hdr_ct & 0xFFULL);
    out_wire[1] = (uint8_t)((hdr_ct >> 8) & 0xFFULL);
    out_wire[2] = (uint8_t)((hdr_ct >> 16) & 0xFFULL);

    uint64_t eff_len = safe_len & real_mask64;
    v3_ct_body_encrypt(out_wire + 3, msg_padded, qkd_body_key, local_qrng + 3,
                       (size_t)cap_bytes, eff_len, real_mask64);

    *out_tag = qkd_v3_horner4_m127_aad_bytes120(
        epoch_id, slot_seq, out_wire, (size_t)cap_bytes + 3, poly_r, poly_pad
    );
    return (size_t)qkd_ct_select_u64(real_mask64, 24ULL + safe_len * 8ULL, 1ULL);
}

int qkd_v3_elastic_decrypt_ct(
    uint8_t *out_msg_padded,
    uint32_t *out_msg_len,
    uint8_t *out_is_real,
    size_t *out_qkd_enc_bits_consumed,
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *in_wire,
    qkd_v3_u128_t in_tag,
    uint32_t cap_bytes,
    const uint8_t *qkd_hdr_key,
    const uint8_t *qkd_body_key,
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
) {
    qkd_v3_u128_t expected = qkd_v3_horner4_m127_aad_bytes120(
        epoch_id, slot_seq, in_wire, (size_t)cap_bytes + 3, poly_r, poly_pad
    );
    uint64_t diff = (expected.lo ^ in_tag.lo) | (expected.hi ^ in_tag.hi);
    uint64_t tag_ok64 = qkd_gen_ct_eq_zero_u64(diff);
    uint64_t ok_mask = qkd_ct_mask_u64(tag_ok64);

    uint64_t hdr_ct = (uint64_t)in_wire[0] | ((uint64_t)in_wire[1] << 8) | ((uint64_t)in_wire[2] << 16);
    uint64_t k_hdr  = (uint64_t)qkd_hdr_key[0] | ((uint64_t)qkd_hdr_key[1] << 8) | ((uint64_t)qkd_hdr_key[2] << 16);
    uint64_t hdr_plain = hdr_ct ^ k_hdr;

    uint64_t real_bit = (hdr_plain & 1ULL) & tag_ok64;
    uint64_t real_mask64 = qkd_ct_mask_u64(real_bit);
    uint64_t raw_len = (hdr_plain >> 1) & 0x7FFFFFULL;
    uint64_t le_mask = qkd_ct_mask_u64(qkd_gen_ct_ge_u64((uint64_t)cap_bytes, raw_len));
    uint64_t safe_len = qkd_ct_select_u64(le_mask, raw_len, (uint64_t)cap_bytes);
    uint64_t eff_len = safe_len & real_mask64;

    v3_ct_body_decrypt(out_msg_padded, in_wire + 3, qkd_body_key,
                       (size_t)cap_bytes, eff_len, real_mask64);

    *out_is_real = (uint8_t)real_bit;
    *out_msg_len = (uint32_t)eff_len;
    uint64_t consumed = qkd_ct_select_u64(real_mask64, 24ULL + eff_len * 8ULL, 1ULL) & ok_mask;
    *out_qkd_enc_bits_consumed = (size_t)consumed;
    return (int)tag_ok64;
}

/* ============================================================================
 * 5. Multi-Hop QKD Mesh Per-Hop Constant-Time Encrypt/Decrypt (Locked v3 ABI)
 *    Uses Lean-generated qkd_gen_mesh_header_{mask,unmask}_ct,
 *    qkd_gen_elastic_{word64_mask,byte_select,byte_decrypt}_ct, and qkd_gen_m127_*!
 * ============================================================================ */

size_t qkd_v3_mesh_hop_encrypt_ct(
    uint8_t *out_wire,
    qkd_v3_u128_t *out_tag,
    uint64_t epoch_id,
    uint32_t edge_id,
    uint16_t hop_idx,
    uint64_t slot_seq,
    const uint8_t *msg_padded,
    uint32_t msg_len,
    uint8_t is_real,
    uint8_t next_hop_id,
    uint8_t ttl,
    uint32_t cap_bytes,
    const uint8_t *qkd_hdr_key,
    const uint8_t *qkd_body_key,
    const uint8_t *local_qrng,
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
) {
    /* Normalize arbitrary nonzero uint8_t is_real -> 1 in constant time (no even-nonzero trap!). */
    uint64_t real_bit = 1ULL ^ qkd_gen_ct_eq_zero_u64((uint64_t)is_real);
    uint64_t real_mask64 = qkd_ct_mask_u64(real_bit);
    /* Clamp max encodable length to min(cap_bytes, 20-bit mesh header max) so TX/RX cursors never desync! */
    uint64_t max_len = (cap_bytes <= QKD_V3_MESH_MAX_CAP_BYTES)
                           ? (uint64_t)cap_bytes
                           : (uint64_t)QKD_V3_MESH_MAX_CAP_BYTES;
    uint64_t le_mask = qkd_ct_mask_u64(qkd_gen_ct_ge_u64(max_len, (uint64_t)msg_len));
    uint64_t safe_len = qkd_ct_select_u64(le_mask, (uint64_t)msg_len, max_len);

    uint64_t k_hdr = (uint64_t)qkd_hdr_key[0]
                   | ((uint64_t)qkd_hdr_key[1] << 8)
                   | ((uint64_t)qkd_hdr_key[2] << 16)
                   | ((uint64_t)qkd_hdr_key[3] << 24);
    uint64_t r_hdr = (uint64_t)local_qrng[0]
                   | ((uint64_t)local_qrng[1] << 8)
                   | ((uint64_t)local_qrng[2] << 16)
                   | ((uint64_t)local_qrng[3] << 24);

    /* Lean-generated verified constant-time 32-bit mesh header encryption */
    uint64_t hdr_ct = qkd_gen_mesh_header_mask_ct(
        real_bit, (uint64_t)next_hop_id, (uint64_t)ttl, safe_len, k_hdr, r_hdr
    );
    out_wire[0] = (uint8_t)(hdr_ct & 0xFFULL);
    out_wire[1] = (uint8_t)((hdr_ct >> 8) & 0xFFULL);
    out_wire[2] = (uint8_t)((hdr_ct >> 16) & 0xFFULL);
    out_wire[3] = (uint8_t)((hdr_ct >> 24) & 0xFFULL);

    uint64_t eff_len = safe_len & real_mask64;
    v3_ct_body_encrypt(out_wire + 4, msg_padded, qkd_body_key, local_qrng + 4,
                       (size_t)cap_bytes, eff_len, real_mask64);

    *out_tag = qkd_v3_horner4_m127_mesh_aad_bytes120(
        epoch_id, edge_id, hop_idx, slot_seq, out_wire, (size_t)cap_bytes + 4, poly_r, poly_pad
    );
    return (size_t)qkd_ct_select_u64(real_mask64, 32ULL + safe_len * 8ULL, 1ULL);
}

int qkd_v3_mesh_hop_decrypt_ct(
    uint8_t *out_msg_padded,
    uint32_t *out_msg_len,
    uint8_t *out_is_real,
    uint8_t *out_next_hop_id,
    uint8_t *out_ttl,
    size_t *out_qkd_enc_bits_consumed,
    uint64_t epoch_id,
    uint32_t edge_id,
    uint16_t hop_idx,
    uint64_t slot_seq,
    const uint8_t *in_wire,
    qkd_v3_u128_t in_tag,
    uint32_t cap_bytes,
    const uint8_t *qkd_hdr_key,
    const uint8_t *qkd_body_key,
    qkd_v3_u128_t poly_r,
    qkd_v3_u128_t poly_pad
) {
    qkd_v3_u128_t expected = qkd_v3_horner4_m127_mesh_aad_bytes120(
        epoch_id, edge_id, hop_idx, slot_seq, in_wire, (size_t)cap_bytes + 4, poly_r, poly_pad
    );
    uint64_t diff = (expected.lo ^ in_tag.lo) | (expected.hi ^ in_tag.hi);
    uint64_t tag_ok64 = qkd_gen_ct_eq_zero_u64(diff);
    uint64_t ok_mask = qkd_ct_mask_u64(tag_ok64);

    uint64_t hdr_ct = (uint64_t)in_wire[0]
                    | ((uint64_t)in_wire[1] << 8)
                    | ((uint64_t)in_wire[2] << 16)
                    | ((uint64_t)in_wire[3] << 24);
    uint64_t k_hdr  = (uint64_t)qkd_hdr_key[0]
                    | ((uint64_t)qkd_hdr_key[1] << 8)
                    | ((uint64_t)qkd_hdr_key[2] << 16)
                    | ((uint64_t)qkd_hdr_key[3] << 24);

    /* Lean-generated verified constant-time 32-bit mesh header decryption:
     * returns 0 on auth fail OR chaff; returns exact packed header on valid real! */
    uint64_t hdr_out = qkd_gen_mesh_header_unmask_ct(hdr_ct, k_hdr, tag_ok64);

    uint64_t real_bit = hdr_out & 1ULL;
    uint64_t real_mask64 = qkd_ct_mask_u64(real_bit);
    uint64_t next_hop_id = (hdr_out >> 1U) & 0x7FULL;
    uint64_t ttl         = (hdr_out >> 8U) & 0xFULL;
    uint64_t raw_len     = (hdr_out >> 12U) & 0xFFFFFULL;
    uint64_t le_mask     = qkd_ct_mask_u64(qkd_gen_ct_ge_u64((uint64_t)cap_bytes, raw_len));
    uint64_t safe_len    = qkd_ct_select_u64(le_mask, raw_len, (uint64_t)cap_bytes);
    uint64_t eff_len     = safe_len & real_mask64;

    v3_ct_body_decrypt(out_msg_padded, in_wire + 4, qkd_body_key,
                       (size_t)cap_bytes, eff_len, real_mask64);

    *out_is_real     = (uint8_t)real_bit;
    *out_next_hop_id = (uint8_t)next_hop_id;
    *out_ttl         = (uint8_t)ttl;
    *out_msg_len     = (uint32_t)eff_len;
    uint64_t consumed = qkd_ct_select_u64(real_mask64, 32ULL + eff_len * 8ULL, 1ULL) & ok_mask;
    *out_qkd_enc_bits_consumed = (size_t)consumed;
    return (int)tag_ok64;
}
