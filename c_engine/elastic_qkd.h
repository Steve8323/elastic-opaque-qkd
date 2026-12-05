#ifndef VERIFIED_ELASTIC_QKD_H
#define VERIFIED_ELASTIC_QKD_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Certified Mersenne prime p_61 = 2^61 - 1 = 2305843009213693951
 * Certified prime in Lean 4: VerifiedQKD.MersennePrimes.isPrime_mersenne61 */
#define QKD_MERSENNE_61 ((uint64_t)2305843009213693951ULL)

/* Certified 39-digit Mersenne prime p_127 = 2^127 - 1
 * Certified prime in Lean 4: VerifiedQKD.MersennePrimes.isPrime_mersenne127 */
typedef struct {
    uint64_t lo;
    uint64_t hi; /* always < 2^63 */
} qkd_u128_t;

/* Branchless zero-division Mersenne 2^61-1 FMA: (w + r * acc) mod (2^61 - 1).
 * Proven exact in Lean 4: VerifiedQKD.FastMersenne.mersenne61_fma_exact */
uint64_t qkd_mersenne61_fma(uint64_t w, uint64_t r, uint64_t acc);

/* Branchless zero-division Mersenne 2^127-1 FMA: (w + r * acc) mod (2^127 - 1) for w, r, acc < 2^127 - 1.
 * Proven exact in Lean 4: VerifiedQKD.FastMersenne.mersenne127_fma_exact */
qkd_u128_t qkd_mersenne127_fma(qkd_u128_t w, qkd_u128_t r, qkd_u128_t acc);

/* 4-way & 8-way ILP Horner Polynomial MAC over F_{2^61-1} on explicit 60-bit word arrays.
 * Proven bit-for-bit equal to CompactOpaque.polyMac in FastMersenne.horner4Mac_eq_polyMac
 * and FastMersenne.horner8Mac_eq_polyMac. */
uint64_t qkd_horner4_mac_words(const uint64_t *words, size_t k, uint64_t r, uint64_t pad);
uint64_t qkd_horner8_mac_words(const uint64_t *words, size_t k, uint64_t r, uint64_t pad);

/* High-speed 4-way & 8-way ILP Horner Polynomial MAC over byte buffers (7 bytes = 56-bit words). */
uint64_t qkd_horner4_mac_bytes56(const uint8_t *data, size_t len_bytes, uint64_t r, uint64_t pad);
uint64_t qkd_horner8_mac_bytes56(const uint8_t *data, size_t len_bytes, uint64_t r, uint64_t pad);

/* 4-way ILP Horner Polynomial MAC over certified 39-digit prime F_{2^127-1} with explicit
 * (epoch_id, slot_seq) AAD prefix!
 * Unconditional forgery bound <= (2 + ceil(len_bytes/15)) / (2^127 - 1) (< 2^-118 on 4 KB!).
 * Proven in MersennePrimes.poly_mac_m127_unforgeable & ResilientElastic.aad_replay_reorder_m127_rejected. */
qkd_u128_t qkd_horner4_m127_mac_aad_words(
    uint64_t epoch_id,
    uint64_t slot_seq,
    const qkd_u128_t *words,
    size_t k,
    qkd_u128_t r,
    qkd_u128_t pad
);

qkd_u128_t qkd_horner4_m127_mac_aad_bytes120(
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *data,
    size_t len_bytes,
    qkd_u128_t r,
    qkd_u128_t pad
);

/* Constant-time ElasticOpaque-QKD v1 Encrypt (61-bit Poly-MAC, 16-bit header, <= 32767 B). */
size_t qkd_elastic_encrypt_ct(
    uint8_t *out_wire,
    uint64_t *out_tag,
    const uint8_t *msg_padded,
    uint16_t msg_len,
    uint8_t is_real,
    uint16_t cap_bytes,
    const uint8_t *qkd_hdr_key,
    const uint8_t *qkd_body_key,
    const uint8_t *local_qrng,
    uint64_t poly_r,
    uint64_t poly_pad
);

/* Constant-time ElasticOpaque-QKD v1 Decrypt (61-bit Poly-MAC). */
int qkd_elastic_decrypt_ct(
    uint8_t *out_msg_padded,
    uint16_t *out_msg_len,
    uint8_t *out_is_real,
    size_t *out_qkd_enc_bits_consumed,
    const uint8_t *in_wire,
    uint64_t in_tag,
    uint16_t cap_bytes,
    const uint8_t *qkd_hdr_key,
    const uint8_t *qkd_body_key,
    uint64_t poly_r,
    uint64_t poly_pad
);

/*
 * Hardened Constant-Time ElasticOpaque-QKD v2 Encrypt (Certified M127 AAD + Superframes up to 8 MB!):
 *   - Wire format: [3-byte encrypted header] || [cap_bytes body]  +  127-bit Mersenne-127 AAD MAC
 *   - Header bit 0 = is_real (0 = CHAFF, 1 = REAL); bits 1..23 = msg_len (0..8,388,607 B).
 *   - Authenticates (epoch_id, slot_seq) AAD prefix inside F_{2^127-1} (< 2^-118 forgery on 4 KB,
 *     < 2^-114 on 64 KB superframes!).
 *   - Shared QKD encryption bits consumed:
 *       CHAFF (is_real == 0): 1 bit (flag only! Total 1 + 127 = 128 bits even on 64 KB superframes -> 4,097x vs 64 KB / 4,112x vs 16x4 KB!)
 *       REAL  (is_real == 1): 24 bits (header) + 8 * msg_len bits (+ 127-bit MAC pad).
 *   - Pure compiler-barrier bitmask constant-time (zero secret-dependent branches in ARM64/x86-64 asm!).
 */
size_t qkd_elastic_v2_encrypt_ct(
    uint8_t *out_wire,           /* size: 3 + cap_bytes */
    qkd_u128_t *out_tag,
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *msg_padded,   /* size: cap_bytes */
    uint32_t msg_len,            /* 0..cap_bytes */
    uint8_t is_real,             /* 0 = chaff, 1 = real */
    uint32_t cap_bytes,          /* <= 8,388,607 */
    const uint8_t *qkd_hdr_key,  /* 3 bytes of shared QKD key (only bit 0 used on chaff!) */
    const uint8_t *qkd_body_key, /* cap_bytes of shared QKD key (only msg_len bytes consumed!) */
    const uint8_t *local_qrng,   /* 3 + cap_bytes of FREE local QRNG randomness */
    qkd_u128_t poly_r,
    qkd_u128_t poly_pad
);

/* Hardened Constant-Time ElasticOpaque-QKD v2 Decrypt (Verify-then-Decrypt, M127 AAD, zero secret branches!). */
int qkd_elastic_v2_decrypt_ct(
    uint8_t *out_msg_padded,     /* size: cap_bytes */
    uint32_t *out_msg_len,
    uint8_t *out_is_real,
    size_t *out_qkd_enc_bits_consumed,
    uint64_t epoch_id,
    uint64_t slot_seq,
    const uint8_t *in_wire,      /* size: 3 + cap_bytes */
    qkd_u128_t in_tag,
    uint32_t cap_bytes,
    const uint8_t *qkd_hdr_key,  /* 3 bytes */
    const uint8_t *qkd_body_key, /* cap_bytes */
    qkd_u128_t poly_r,
    qkd_u128_t poly_pad
);

/* Word-packed 64-bit Toeplitz Privacy Amplification (n_in sifted bits -> m_out key bits). */
void qkd_toeplitz_pa_u64(
    uint64_t *out_words,
    const uint64_t *sifted_words,
    const uint64_t *seed_words,
    size_t n_in,
    size_t m_out
);

/* Fast C implementation of VerifiedReconciliation.reconcileCascade (exact bit-for-bit match). */
size_t qkd_cascade_reconcile_c(
    const uint8_t *alice_bits,
    uint8_t *bob_bits,
    size_t n_bits,
    size_t rounds,
    size_t init_blk_size,
    size_t *out_residual_errors
);

#ifdef __cplusplus
}
#endif

#endif /* VERIFIED_ELASTIC_QKD_H */
