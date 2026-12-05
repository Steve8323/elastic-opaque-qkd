/*
 * bench_baselines.c — Single-Core Systems Baselines, Barrier/Codegen Overhead Ablation,
 *                     and PQ-Hybrid Dual-Fallback Overlay Benchmark for VerifiedQKD v4
 *
 * Compares on identical payload sizes (64 B, 512 B, 4 KB, 16 KB, 64 KB):
 *   (a) Lean-emitted `qkd_v3_horner4_m127_mesh_aad_bytes120` (certified IT F_{2^127-1} MAC)
 *   (b) Hand-written v2 `qkd_horner4_m127_mac_aad_bytes120`  (exact barrier/codegen ablation)
 *   (c) OpenSSL 3 `Poly1305` (EVP_MAC Poly1305, standard computational 128-bit polynomial MAC)
 *   (d) OpenSSL 3 `AES-256-GMAC` (AAD-only AES-256-GCM, hardware-accelerated ARMv8 AES/PMULL)
 *   (e) OpenSSL 3 `AES-256-GCM` & `ChaCha20-Poly1305` full encrypt+auth vs.
 *       Lean-emitted `qkd_v3_mesh_hop_encrypt_ct` & Hand-written `qkd_elastic_v2_encrypt_ct`
 *   (f) PQ-Hybrid Dual-Fallback Overlay (`wire_hybrid = wire_elastic ^ ChaCha20(k_pq, nonce)`
 *       wrapping `qkd_v3_mesh_hop_encrypt_ct`, matching `HybridElastic` in StatefulCursor.lean,
 *       burning 0 extra shared QKD bits!)
 */

#define _POSIX_C_SOURCE 200809L

#include "verified_qkd_v3.h"
#include "elastic_qkd.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <openssl/crypto.h>
#include <openssl/evp.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static void fill_deterministic(uint8_t *buf, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; ++i) {
        buf[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
    }
}

static void set_nonce12(uint8_t iv[12], uint64_t ctr) {
    iv[0] = 0x56; iv[1] = 0x51; iv[2] = 0x4B; iv[3] = 0x44; /* "VQKD" */
    for (int k = 0; k < 8; ++k) {
        iv[4 + k] = (uint8_t)((ctr >> (8 * k)) & 0xFFU);
    }
}

static void set_chacha_iv16(uint8_t iv[16], uint64_t ctr) {
    /* OpenSSL EVP_chacha20 IV layout: 4-byte LE block counter (0) || 12-byte nonce */
    iv[0] = 0; iv[1] = 0; iv[2] = 0; iv[3] = 0;
    set_nonce12(iv + 4, ctr);
}

static void die_msg(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

static uint64_t median3_u64(uint64_t a, uint64_t b, uint64_t c) {
    if (a > b) { uint64_t t = a; a = b; b = t; }
    if (b > c) { uint64_t t = b; b = c; c = t; }
    if (a > b) { uint64_t t = a; a = b; b = t; }
    return b;
}

static int cmp_double_asc(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da < db) ? -1 : ((da > db) ? 1 : 0);
}

typedef struct {
    size_t samples;
    size_t batch_size;
    double median_us;
    double mean_us;
    double p95_us;
    double min_us;
    double max_us;
    uint64_t sink_guard;
} c11_latency_dist_t;

static c11_latency_dist_t measure_c11_4kb_roundtrip_dist(void) {
    const uint32_t cap_bytes = 4096U;
    const size_t wire_len = (size_t)cap_bytes + 4U;
    const size_t samples = 200U;
    const size_t batch = 100U;

    uint64_t rng = 0x51C0FFEE20261205ULL;
    uint8_t *msg_real = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *msg_zero = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *out_msg  = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *wire     = (uint8_t *)calloc(wire_len, 1);
    uint8_t *qkd_body = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *qrng     = (uint8_t *)calloc(wire_len, 1);
    double  *vals_us  = (double *)calloc(samples, sizeof(double));
    if (!msg_real || !msg_zero || !out_msg || !wire || !qkd_body || !qrng || !vals_us) {
        die_msg("Allocation failed in measure_c11_4kb_roundtrip_dist");
    }

    fill_deterministic(msg_real, cap_bytes, &rng);
    fill_deterministic(qkd_body, cap_bytes, &rng);
    fill_deterministic(qrng, wire_len, &rng);
    uint8_t qkd_hdr[4] = {0x5A, 0xA5, 0x3C, 0xC3};
    qkd_v3_u128_t r127   = {0x13579BDF2468ACE1ULL, 0x2468ACE113579BDFULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_v3_u128_t pad127 = {0xFEDCBA9876543210ULL, 0x1122334455667788ULL & 0x7FFFFFFFFFFFFFFFULL};

    volatile uint64_t sink = 0;
    qkd_v3_u128_t tag = {0, 0};
    uint32_t rec_len = 0;
    uint8_t rec_real = 0, rec_nh = 0, rec_ttl = 0;
    size_t dec_bits = 0;

    /* Warmup */
    for (size_t i = 0; i < 500U; ++i) {
        qkd_v3_mesh_hop_encrypt_ct(
            wire, &tag, 7, 42, 3, i, msg_real, cap_bytes, 1, 19, 5, cap_bytes,
            qkd_hdr, qkd_body, qrng, r127, pad127
        );
        int ok = qkd_v3_mesh_hop_decrypt_ct(
            out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 3, i, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127
        );
        sink ^= (uint64_t)ok ^ dec_bits;
    }

    double sum_us = 0.0;
    for (size_t s = 0; s < samples; ++s) {
        uint64_t t0 = now_ns();
        for (size_t b = 0; b < batch; ++b) {
            uint64_t seq = s * batch + b;
            uint8_t is_r = (uint8_t)((b % 10U) == 0U);
            qkd_v3_mesh_hop_encrypt_ct(
                wire, &tag, 7, 42, 3, seq, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127
            );
            int ok = qkd_v3_mesh_hop_decrypt_ct(
                out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
                7, 42, 3, seq, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127
            );
            sink ^= (uint64_t)ok ^ dec_bits;
        }
        uint64_t t1 = now_ns();
        double per_call_us = (double)(t1 - t0) / (double)batch / 1000.0;
        vals_us[s] = per_call_us;
        sum_us += per_call_us;
    }

    qsort(vals_us, samples, sizeof(double), cmp_double_asc);
    c11_latency_dist_t dist;
    dist.samples = samples;
    dist.batch_size = batch;
    dist.median_us = 0.5 * (vals_us[samples / 2U - 1U] + vals_us[samples / 2U]);
    dist.mean_us = sum_us / (double)samples;
    dist.p95_us = vals_us[(size_t)(0.95 * (double)(samples - 1U))];
    dist.min_us = vals_us[0];
    dist.max_us = vals_us[samples - 1U];
    dist.sink_guard = (uint64_t)(sink & 0ULL);

    free(msg_real); free(msg_zero); free(out_msg);
    free(wire); free(qkd_body); free(qrng); free(vals_us);
    return dist;
}

typedef struct {
    uint32_t payload_bytes;
    size_t iterations;
    int all_checks_passed;
    int pq_hybrid_extra_qkd_bits_chaff;

    /* (a)-(d) MAC-only throughput (Gbps) & latency (us) over exact wire length (payload_bytes + 4) */
    double lean_v3_m127_mesh_aad_mac_gbps;
    double lean_v3_m127_mesh_aad_mac_us;
    double handwritten_v2_m127_aad_mac_gbps;
    double handwritten_v2_m127_aad_mac_us;
    double barrier_codegen_mac_overhead_pct;
    double openssl_poly1305_mac_gbps;
    double openssl_poly1305_mac_us;
    double openssl_aes256_gmac_gbps;
    double openssl_aes256_gmac_us;

    /* (e) Full Encrypt+Auth (AEAD) throughput (Gbps) & latency (us) */
    double lean_v3_mesh_hop_encrypt_auth_gbps;
    double lean_v3_mesh_hop_encrypt_auth_us;
    double lean_v3_mesh_hop_roundtrip_gbps;
    double lean_v3_mesh_hop_roundtrip_us;
    double handwritten_v2_elastic_encrypt_auth_gbps;
    double handwritten_v2_elastic_encrypt_auth_us;
    double barrier_codegen_encrypt_overhead_pct;
    double openssl_aes256_gcm_encrypt_auth_gbps;
    double openssl_aes256_gcm_encrypt_auth_us;
    double openssl_chacha20_poly1305_encrypt_auth_gbps;
    double openssl_chacha20_poly1305_encrypt_auth_us;

    /* (f) PQ-Hybrid Dual-Fallback Overlay (ChaCha20 keystream XOR + v3 mesh hop) */
    double openssl_chacha20_stream_gbps;
    double openssl_chacha20_stream_us;
    double pq_hybrid_encrypt_auth_gbps;
    double pq_hybrid_encrypt_auth_us;
    double pq_hybrid_roundtrip_gbps;
    double pq_hybrid_roundtrip_us;
    double pq_hybrid_encrypt_overhead_pct;
    double pq_hybrid_added_latency_us;

    uint64_t sink_guard;
} baseline_row_t;

static baseline_row_t run_size_benchmark(
    uint32_t cap_bytes,
    size_t iters,
    EVP_MAC *poly_mac_alg
) {
    baseline_row_t row;
    memset(&row, 0, sizeof(row));
    row.payload_bytes = cap_bytes;
    row.iterations = iters;
    row.all_checks_passed = 1;
    row.pq_hybrid_extra_qkd_bits_chaff = -1;

    const size_t wire_len = (size_t)cap_bytes + 4U;
    const size_t hyb_frame_len = wire_len + 16U; /* wire || tag16 (both masked by ChaCha20) */
    uint64_t rng = 0xA5A55A5A20261205ULL ^ (uint64_t)cap_bytes;

    uint8_t *msg_real   = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *msg_zero   = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *out_msg    = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *wire       = (uint8_t *)calloc(hyb_frame_len, 1);
    uint8_t *wire_hyb   = (uint8_t *)calloc(hyb_frame_len, 1);
    uint8_t *wire_unhyb = (uint8_t *)calloc(hyb_frame_len, 1);
    uint8_t *ct_buf     = (uint8_t *)calloc(cap_bytes + 32U, 1);
    uint8_t *pt_buf     = (uint8_t *)calloc(cap_bytes + 32U, 1);
    uint8_t *qkd_body   = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *qrng       = (uint8_t *)calloc(wire_len, 1);
    if (!msg_real || !msg_zero || !out_msg || !wire || !wire_hyb || !wire_unhyb ||
        !ct_buf || !pt_buf || !qkd_body || !qrng) {
        die_msg("Memory allocation failed");
    }

    fill_deterministic(msg_real, cap_bytes, &rng);
    fill_deterministic(qkd_body, cap_bytes, &rng);
    fill_deterministic(qrng, wire_len, &rng);

    uint8_t qkd_hdr[4] = {0x5A, 0xA5, 0x3C, 0xC3};
    uint8_t aes_key[32];
    uint8_t cc_key[32];
    uint8_t pq_key[32];
    uint8_t poly_key[32];
    uint8_t aad16[16];
    fill_deterministic(aes_key, sizeof(aes_key), &rng);
    fill_deterministic(cc_key, sizeof(cc_key), &rng);
    fill_deterministic(pq_key, sizeof(pq_key), &rng);
    fill_deterministic(poly_key, sizeof(poly_key), &rng);
    fill_deterministic(aad16, sizeof(aad16), &rng);

    qkd_v3_u128_t r127_v3   = {0x13579BDF2468ACE1ULL, 0x2468ACE113579BDFULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_v3_u128_t pad127_v3 = {0xFEDCBA9876543210ULL, 0x1122334455667788ULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_u128_t r127_v2      = {r127_v3.lo, r127_v3.hi};
    qkd_u128_t pad127_v2    = {pad127_v3.lo, pad127_v3.hi};

    /* Pre-allocate reusable OpenSSL contexts outside all timed loops for a fair baseline */
    EVP_MAC_CTX *poly_ctx = EVP_MAC_CTX_new(poly_mac_alg);
    EVP_CIPHER_CTX *gmac_ctx = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *gcm_enc_ctx = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *gcm_dec_ctx = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *cc_enc_ctx = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *cc_dec_ctx = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *pq_enc_ctx = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *pq_dec_ctx = EVP_CIPHER_CTX_new();
    if (!poly_ctx || !gmac_ctx || !gcm_enc_ctx || !gcm_dec_ctx ||
        !cc_enc_ctx || !cc_dec_ctx || !pq_enc_ctx || !pq_dec_ctx) {
        die_msg("OpenSSL context allocation failed");
    }

    if (EVP_CIPHER_iv_length(EVP_chacha20()) != 16 ||
        EVP_CIPHER_iv_length(EVP_aes_256_gcm()) != 12 ||
        EVP_CIPHER_iv_length(EVP_chacha20_poly1305()) != 12) {
        die_msg("Unexpected OpenSSL IV length");
    }

    /* Pre-expand AES-256 & ChaCha20 key schedules once before benchmarking */
    if (EVP_EncryptInit_ex(gmac_ctx, EVP_aes_256_gcm(), NULL, aes_key, NULL) != 1 ||
        EVP_EncryptInit_ex(gcm_enc_ctx, EVP_aes_256_gcm(), NULL, aes_key, NULL) != 1 ||
        EVP_DecryptInit_ex(gcm_dec_ctx, EVP_aes_256_gcm(), NULL, aes_key, NULL) != 1 ||
        EVP_EncryptInit_ex(cc_enc_ctx, EVP_chacha20_poly1305(), NULL, cc_key, NULL) != 1 ||
        EVP_DecryptInit_ex(cc_dec_ctx, EVP_chacha20_poly1305(), NULL, cc_key, NULL) != 1 ||
        EVP_EncryptInit_ex(pq_enc_ctx, EVP_chacha20(), NULL, pq_key, NULL) != 1 ||
        EVP_DecryptInit_ex(pq_dec_ctx, EVP_chacha20(), NULL, pq_key, NULL) != 1) {
        die_msg("OpenSSL cipher init failed");
    }

    /* =========================================================================
     * 0. Correctness & Security Self-Checks Across EVERY Primitive
     * ========================================================================= */
    {
        qkd_v3_u128_t tag_v3 = {0, 0};
        qkd_u128_t tag_v2 = {0, 0};
        uint32_t rec_len = 0;
        uint8_t rec_real = 0, rec_nh = 0, rec_ttl = 0;
        size_t enc_bits = 0, dec_bits = 0;

        /* Check 1: v3 vs v2 MAC bit-for-bit parity when edge_id=0, hop_idx=0 */
        qkd_v3_u128_t m_v3 = qkd_v3_horner4_m127_mesh_aad_bytes120(
            11, 0, 0, 77, msg_real, cap_bytes, r127_v3, pad127_v3
        );
        qkd_u128_t m_v2 = qkd_horner4_m127_mac_aad_bytes120(
            11, 77, msg_real, cap_bytes, r127_v2, pad127_v2
        );
        if (m_v3.lo != m_v2.lo || m_v3.hi != m_v2.hi) row.all_checks_passed = 0;

        /* Check 2: v3 mesh hop encrypt/decrypt (real + 1-bit chaff) */
        enc_bits = qkd_v3_mesh_hop_encrypt_ct(
            wire, &tag_v3, 7, 42, 3, 101, msg_real, cap_bytes, 1, 19, 5, cap_bytes,
            qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
        );
        int ok = qkd_v3_mesh_hop_decrypt_ct(
            out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 3, 101, wire, tag_v3, cap_bytes, qkd_hdr, qkd_body, r127_v3, pad127_v3
        );
        if (!ok || rec_real != 1 || rec_nh != 19 || rec_ttl != 5 || rec_len != cap_bytes ||
            memcmp(out_msg, msg_real, cap_bytes) != 0 || enc_bits != 32ULL + 8ULL * (size_t)cap_bytes ||
            dec_bits != enc_bits) {
            row.all_checks_passed = 0;
        }

        /* Check 3: v2 elastic encrypt/decrypt roundtrip */
        size_t enc_v2 = qkd_elastic_v2_encrypt_ct(
            wire, &tag_v2, 7, 101, msg_real, cap_bytes, 1, cap_bytes,
            qkd_hdr, qkd_body, qrng, r127_v2, pad127_v2
        );
        int ok_v2 = qkd_elastic_v2_decrypt_ct(
            out_msg, &rec_len, &rec_real, &dec_bits, 7, 101, wire, tag_v2, cap_bytes,
            qkd_hdr, qkd_body, r127_v2, pad127_v2
        );
        if (!ok_v2 || rec_real != 1 || rec_len != cap_bytes ||
            memcmp(out_msg, msg_real, cap_bytes) != 0 || enc_v2 != 24ULL + 8ULL * (size_t)cap_bytes ||
            dec_bits != enc_v2) {
            row.all_checks_passed = 0;
        }

        /* Check 4: OpenSSL Poly1305 produces deterministic 16-byte tag */
        uint8_t ptag1[16] = {0}, ptag2[16] = {0};
        size_t ptaglen = 0;
        if (EVP_MAC_init(poly_ctx, poly_key, 32, NULL) != 1 ||
            EVP_MAC_update(poly_ctx, wire, wire_len) != 1 ||
            EVP_MAC_final(poly_ctx, ptag1, &ptaglen, sizeof(ptag1)) != 1 ||
            ptaglen != 16) {
            row.all_checks_passed = 0;
        }
        if (EVP_MAC_init(poly_ctx, poly_key, 32, NULL) != 1 ||
            EVP_MAC_update(poly_ctx, wire, wire_len) != 1 ||
            EVP_MAC_final(poly_ctx, ptag2, &ptaglen, sizeof(ptag2)) != 1 ||
            memcmp(ptag1, ptag2, 16) != 0) {
            row.all_checks_passed = 0;
        }

        /* Check 5: OpenSSL AES-256-GMAC (AAD-only GCM) */
        uint8_t iv12[12], tag16[16], dummy_fin[16];
        int outl = 0, finl = 0;
        set_nonce12(iv12, 1);
        if (EVP_EncryptInit_ex(gmac_ctx, NULL, NULL, NULL, iv12) != 1 ||
            EVP_EncryptUpdate(gmac_ctx, NULL, &outl, wire, (int)wire_len) != 1 ||
            EVP_EncryptFinal_ex(gmac_ctx, dummy_fin, &finl) != 1 ||
            EVP_CIPHER_CTX_ctrl(gmac_ctx, EVP_CTRL_GCM_GET_TAG, 16, tag16) != 1) {
            row.all_checks_passed = 0;
        }

        /* Check 6: OpenSSL AES-256-GCM full encrypt+auth, decrypt+verify, and tamper reject */
        set_nonce12(iv12, 2);
        if (EVP_EncryptInit_ex(gcm_enc_ctx, NULL, NULL, NULL, iv12) != 1 ||
            EVP_EncryptUpdate(gcm_enc_ctx, NULL, &outl, aad16, 16) != 1 ||
            EVP_EncryptUpdate(gcm_enc_ctx, ct_buf, &outl, msg_real, (int)cap_bytes) != 1 ||
            EVP_EncryptFinal_ex(gcm_enc_ctx, ct_buf + outl, &finl) != 1 ||
            EVP_CIPHER_CTX_ctrl(gcm_enc_ctx, EVP_CTRL_GCM_GET_TAG, 16, tag16) != 1) {
            row.all_checks_passed = 0;
        }
        if (EVP_DecryptInit_ex(gcm_dec_ctx, NULL, NULL, NULL, iv12) != 1 ||
            EVP_DecryptUpdate(gcm_dec_ctx, NULL, &outl, aad16, 16) != 1 ||
            EVP_DecryptUpdate(gcm_dec_ctx, pt_buf, &outl, ct_buf, (int)cap_bytes) != 1 ||
            EVP_CIPHER_CTX_ctrl(gcm_dec_ctx, EVP_CTRL_GCM_SET_TAG, 16, tag16) != 1 ||
            EVP_DecryptFinal_ex(gcm_dec_ctx, pt_buf + outl, &finl) != 1 ||
            memcmp(pt_buf, msg_real, cap_bytes) != 0) {
            row.all_checks_passed = 0;
        }
        tag16[0] ^= 0x01;
        if (EVP_DecryptInit_ex(gcm_dec_ctx, NULL, NULL, NULL, iv12) != 1 ||
            EVP_DecryptUpdate(gcm_dec_ctx, NULL, &outl, aad16, 16) != 1 ||
            EVP_DecryptUpdate(gcm_dec_ctx, pt_buf, &outl, ct_buf, (int)cap_bytes) != 1 ||
            EVP_CIPHER_CTX_ctrl(gcm_dec_ctx, EVP_CTRL_GCM_SET_TAG, 16, tag16) != 1 ||
            EVP_DecryptFinal_ex(gcm_dec_ctx, pt_buf + outl, &finl) == 1) {
            row.all_checks_passed = 0;
        }

        /* Check 7: OpenSSL ChaCha20-Poly1305 full encrypt+auth, decrypt+verify, and tamper reject */
        set_nonce12(iv12, 3);
        if (EVP_EncryptInit_ex(cc_enc_ctx, NULL, NULL, NULL, iv12) != 1 ||
            EVP_EncryptUpdate(cc_enc_ctx, NULL, &outl, aad16, 16) != 1 ||
            EVP_EncryptUpdate(cc_enc_ctx, ct_buf, &outl, msg_real, (int)cap_bytes) != 1 ||
            EVP_EncryptFinal_ex(cc_enc_ctx, ct_buf + outl, &finl) != 1 ||
            EVP_CIPHER_CTX_ctrl(cc_enc_ctx, EVP_CTRL_AEAD_GET_TAG, 16, tag16) != 1) {
            row.all_checks_passed = 0;
        }
        if (EVP_DecryptInit_ex(cc_dec_ctx, NULL, NULL, NULL, iv12) != 1 ||
            EVP_DecryptUpdate(cc_dec_ctx, NULL, &outl, aad16, 16) != 1 ||
            EVP_DecryptUpdate(cc_dec_ctx, pt_buf, &outl, ct_buf, (int)cap_bytes) != 1 ||
            EVP_CIPHER_CTX_ctrl(cc_dec_ctx, EVP_CTRL_AEAD_SET_TAG, 16, tag16) != 1 ||
            EVP_DecryptFinal_ex(cc_dec_ctx, pt_buf + outl, &finl) != 1 ||
            memcmp(pt_buf, msg_real, cap_bytes) != 0) {
            row.all_checks_passed = 0;
        }
        tag16[0] ^= 0x80;
        if (EVP_DecryptInit_ex(cc_dec_ctx, NULL, NULL, NULL, iv12) != 1 ||
            EVP_DecryptUpdate(cc_dec_ctx, NULL, &outl, aad16, 16) != 1 ||
            EVP_DecryptUpdate(cc_dec_ctx, pt_buf, &outl, ct_buf, (int)cap_bytes) != 1 ||
            EVP_CIPHER_CTX_ctrl(cc_dec_ctx, EVP_CTRL_AEAD_SET_TAG, 16, tag16) != 1 ||
            EVP_DecryptFinal_ex(cc_dec_ctx, pt_buf + outl, &finl) == 1) {
            row.all_checks_passed = 0;
        }

        /* Check 8: PQ-Hybrid Dual-Fallback Overlay masking FULL (wire || tag16)
         * so even total QKD+QRNG+MAC-key compromise cannot distinguish chaff vs real! */
        uint8_t iv16[16];
        qkd_v3_u128_t tag_rec = {0, 0};
        set_chacha_iv16(iv16, 555);
        enc_bits = qkd_v3_mesh_hop_encrypt_ct(
            wire, &tag_v3, 7, 42, 3, 555, msg_real, cap_bytes, 1, 19, 5, cap_bytes,
            qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
        );
        memcpy(wire + wire_len, &tag_v3.lo, 8);
        memcpy(wire + wire_len + 8, &tag_v3.hi, 8);
        if (EVP_EncryptInit_ex(pq_enc_ctx, NULL, NULL, NULL, iv16) != 1 ||
            EVP_EncryptUpdate(pq_enc_ctx, wire_hyb, &outl, wire, (int)hyb_frame_len) != 1 ||
            (size_t)outl != hyb_frame_len ||
            memcmp(wire_hyb, wire, wire_len) == 0 ||
            memcmp(wire_hyb + wire_len, wire + wire_len, 16) == 0) {
            row.all_checks_passed = 0;
        }
        if (EVP_DecryptInit_ex(pq_dec_ctx, NULL, NULL, NULL, iv16) != 1 ||
            EVP_DecryptUpdate(pq_dec_ctx, wire_unhyb, &outl, wire_hyb, (int)hyb_frame_len) != 1 ||
            (size_t)outl != hyb_frame_len ||
            memcmp(wire_unhyb, wire, hyb_frame_len) != 0) {
            row.all_checks_passed = 0;
        }
        memcpy(&tag_rec.lo, wire_unhyb + wire_len, 8);
        memcpy(&tag_rec.hi, wire_unhyb + wire_len + 8, 8);
        ok = qkd_v3_mesh_hop_decrypt_ct(
            out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 3, 555, wire_unhyb, tag_rec, cap_bytes, qkd_hdr, qkd_body, r127_v3, pad127_v3
        );
        if (!ok || rec_real != 1 || rec_len != cap_bytes || memcmp(out_msg, msg_real, cap_bytes) != 0) {
            row.all_checks_passed = 0;
        }
        /* Tampering 1 bit in masked tag must be rejected after un-XOR! */
        wire_hyb[wire_len] ^= 0x01U;
        (void)EVP_DecryptInit_ex(pq_dec_ctx, NULL, NULL, NULL, iv16);
        (void)EVP_DecryptUpdate(pq_dec_ctx, wire_unhyb, &outl, wire_hyb, (int)hyb_frame_len);
        memcpy(&tag_rec.lo, wire_unhyb + wire_len, 8);
        memcpy(&tag_rec.hi, wire_unhyb + wire_len + 8, 8);
        if (qkd_v3_mesh_hop_decrypt_ct(
                out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
                7, 42, 3, 555, wire_unhyb, tag_rec, cap_bytes, qkd_hdr, qkd_body, r127_v3, pad127_v3) != 0) {
            row.all_checks_passed = 0;
        }

        /* PQ-Hybrid on 1-bit CHAFF: must still consume strictly 1 shared QKD enc bit (+0 extra)! */
        set_chacha_iv16(iv16, 556);
        size_t chaff_bits = qkd_v3_mesh_hop_encrypt_ct(
            wire, &tag_v3, 7, 42, 3, 556, msg_zero, 0, 0, 0, 0, cap_bytes,
            qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
        );
        memcpy(wire + wire_len, &tag_v3.lo, 8);
        memcpy(wire + wire_len + 8, &tag_v3.hi, 8);
        if (EVP_EncryptInit_ex(pq_enc_ctx, NULL, NULL, NULL, iv16) != 1 ||
            EVP_EncryptUpdate(pq_enc_ctx, wire_hyb, &outl, wire, (int)hyb_frame_len) != 1 ||
            EVP_DecryptInit_ex(pq_dec_ctx, NULL, NULL, NULL, iv16) != 1 ||
            EVP_DecryptUpdate(pq_dec_ctx, wire_unhyb, &outl, wire_hyb, (int)hyb_frame_len) != 1) {
            row.all_checks_passed = 0;
        }
        memcpy(&tag_rec.lo, wire_unhyb + wire_len, 8);
        memcpy(&tag_rec.hi, wire_unhyb + wire_len + 8, 8);
        ok = qkd_v3_mesh_hop_decrypt_ct(
            out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 3, 556, wire_unhyb, tag_rec, cap_bytes, qkd_hdr, qkd_body, r127_v3, pad127_v3
        );
        if (!ok || rec_real != 0 || rec_len != 0 || chaff_bits != 1 || dec_bits != 1) {
            row.all_checks_passed = 0;
        }
        row.pq_hybrid_extra_qkd_bits_chaff = (int)(chaff_bits - 1U);
    }

    /* Populate `wire` once for MAC-only benchmarks */
    {
        qkd_v3_u128_t init_tag = {0, 0};
        qkd_v3_mesh_hop_encrypt_ct(
            wire, &init_tag, 7, 42, 3, 0, msg_real, cap_bytes, 1, 19, 5, cap_bytes,
            qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
        );
    }

    const size_t warmup = (iters / 20U) > 64U ? (iters / 20U) : 64U;
    volatile uint64_t sink = 0;
    uint64_t t0 = 0, t1 = 0;
    uint64_t dts[3];

    /* =========================================================================
     * (a) Lean-emitted `qkd_v3_horner4_m127_mesh_aad_bytes120` (IT F_{2^127-1} MAC)
     * ========================================================================= */
    for (size_t i = 0; i < warmup; ++i) {
        qkd_v3_u128_t tg = qkd_v3_horner4_m127_mesh_aad_bytes120(
            7, 42, 3, i, wire, wire_len, r127_v3, pad127_v3
        );
        sink ^= tg.lo;
    }
    for (int tr = 0; tr < 3; ++tr) {
        t0 = now_ns();
        for (size_t i = 0; i < iters; ++i) {
            qkd_v3_u128_t tg = qkd_v3_horner4_m127_mesh_aad_bytes120(
                7, 42, 3, i, wire, wire_len, r127_v3, pad127_v3
            );
            sink ^= tg.lo;
        }
        t1 = now_ns();
        dts[tr] = t1 - t0;
    }
    {
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.lean_v3_m127_mesh_aad_mac_gbps = ((double)iters * (double)wire_len * 8.0) / (double)dt;
        row.lean_v3_m127_mesh_aad_mac_us   = (double)dt / (double)iters / 1000.0;
    }

    /* =========================================================================
     * (b) Hand-written v2 `qkd_horner4_m127_mac_aad_bytes120` (barrier ablation!)
     * ========================================================================= */
    for (size_t i = 0; i < warmup; ++i) {
        qkd_u128_t tg = qkd_horner4_m127_mac_aad_bytes120(
            7, i, wire, wire_len, r127_v2, pad127_v2
        );
        sink ^= tg.lo;
    }
    for (int tr = 0; tr < 3; ++tr) {
        t0 = now_ns();
        for (size_t i = 0; i < iters; ++i) {
            qkd_u128_t tg = qkd_horner4_m127_mac_aad_bytes120(
                7, i, wire, wire_len, r127_v2, pad127_v2
            );
            sink ^= tg.lo;
        }
        t1 = now_ns();
        dts[tr] = t1 - t0;
    }
    {
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.handwritten_v2_m127_aad_mac_gbps = ((double)iters * (double)wire_len * 8.0) / (double)dt;
        row.handwritten_v2_m127_aad_mac_us   = (double)dt / (double)iters / 1000.0;
    }
    row.barrier_codegen_mac_overhead_pct =
        (row.handwritten_v2_m127_aad_mac_gbps - row.lean_v3_m127_mesh_aad_mac_gbps) /
        row.handwritten_v2_m127_aad_mac_gbps * 100.0;

    /* =========================================================================
     * (c) OpenSSL 3 `Poly1305` (EVP_MAC Poly1305)
     * ========================================================================= */
    {
        uint8_t ptag[16];
        size_t ptaglen = 0;
        for (size_t i = 0; i < warmup; ++i) {
            poly_key[0] = (uint8_t)i;
            (void)EVP_MAC_init(poly_ctx, poly_key, 32, NULL);
            (void)EVP_MAC_update(poly_ctx, wire, wire_len);
            (void)EVP_MAC_final(poly_ctx, ptag, &ptaglen, sizeof(ptag));
            sink ^= ptag[0];
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                poly_key[0] = (uint8_t)i;
                (void)EVP_MAC_init(poly_ctx, poly_key, 32, NULL);
                (void)EVP_MAC_update(poly_ctx, wire, wire_len);
                (void)EVP_MAC_final(poly_ctx, ptag, &ptaglen, sizeof(ptag));
                sink ^= ptag[0];
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.openssl_poly1305_mac_gbps = ((double)iters * (double)wire_len * 8.0) / (double)dt;
        row.openssl_poly1305_mac_us   = (double)dt / (double)iters / 1000.0;
    }

    /* =========================================================================
     * (d) OpenSSL 3 `AES-256-GMAC` (AAD-only AES-256-GCM, pre-expanded key)
     * ========================================================================= */
    {
        uint8_t iv12[12], tag16[16], finbuf[16];
        int outl = 0, finl = 0;
        for (size_t i = 0; i < warmup; ++i) {
            set_nonce12(iv12, i);
            (void)EVP_EncryptInit_ex(gmac_ctx, NULL, NULL, NULL, iv12);
            (void)EVP_EncryptUpdate(gmac_ctx, NULL, &outl, wire, (int)wire_len);
            (void)EVP_EncryptFinal_ex(gmac_ctx, finbuf, &finl);
            (void)EVP_CIPHER_CTX_ctrl(gmac_ctx, EVP_CTRL_GCM_GET_TAG, 16, tag16);
            sink ^= tag16[0];
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                set_nonce12(iv12, i);
                (void)EVP_EncryptInit_ex(gmac_ctx, NULL, NULL, NULL, iv12);
                (void)EVP_EncryptUpdate(gmac_ctx, NULL, &outl, wire, (int)wire_len);
                (void)EVP_EncryptFinal_ex(gmac_ctx, finbuf, &finl);
                (void)EVP_CIPHER_CTX_ctrl(gmac_ctx, EVP_CTRL_GCM_GET_TAG, 16, tag16);
                sink ^= tag16[0];
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.openssl_aes256_gmac_gbps = ((double)iters * (double)wire_len * 8.0) / (double)dt;
        row.openssl_aes256_gmac_us   = (double)dt / (double)iters / 1000.0;
    }

    /* =========================================================================
     * (e1) Lean-emitted `qkd_v3_mesh_hop_encrypt_ct` (Encrypt+Auth & Round-Trip)
     * ========================================================================= */
    {
        qkd_v3_u128_t tag = {0, 0};
        for (size_t i = 0; i < warmup; ++i) {
            uint8_t is_r = (uint8_t)((i % 10U) == 0U);
            size_t cons = qkd_v3_mesh_hop_encrypt_ct(
                wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
            );
            sink ^= tag.lo ^ cons;
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                uint8_t is_r = (uint8_t)((i % 10U) == 0U);
                size_t cons = qkd_v3_mesh_hop_encrypt_ct(
                    wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                    is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
                );
                sink ^= tag.lo ^ cons;
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.lean_v3_mesh_hop_encrypt_auth_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)dt;
        row.lean_v3_mesh_hop_encrypt_auth_us   = (double)dt / (double)iters / 1000.0;

        uint32_t rec_len = 0;
        uint8_t rec_real = 0, rec_nh = 0, rec_ttl = 0;
        size_t dec_bits = 0;
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                uint8_t is_r = (uint8_t)((i % 10U) == 0U);
                qkd_v3_mesh_hop_encrypt_ct(
                    wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                    is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
                );
                int ok = qkd_v3_mesh_hop_decrypt_ct(
                    out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
                    7, 42, 3, i, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127_v3, pad127_v3
                );
                sink ^= (uint64_t)ok ^ dec_bits;
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        dt = median3_u64(dts[0], dts[1], dts[2]);
        row.lean_v3_mesh_hop_roundtrip_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)dt;
        row.lean_v3_mesh_hop_roundtrip_us   = (double)dt / (double)iters / 1000.0;
    }

    /* =========================================================================
     * (e2) Hand-written v2 `qkd_elastic_v2_encrypt_ct` (Encrypt+Auth ablation)
     * ========================================================================= */
    {
        qkd_u128_t tag = {0, 0};
        for (size_t i = 0; i < warmup; ++i) {
            uint8_t is_r = (uint8_t)((i % 10U) == 0U);
            size_t cons = qkd_elastic_v2_encrypt_ct(
                wire, &tag, 7, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                is_r, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v2, pad127_v2
            );
            sink ^= tag.lo ^ cons;
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                uint8_t is_r = (uint8_t)((i % 10U) == 0U);
                size_t cons = qkd_elastic_v2_encrypt_ct(
                    wire, &tag, 7, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                    is_r, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v2, pad127_v2
                );
                sink ^= tag.lo ^ cons;
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.handwritten_v2_elastic_encrypt_auth_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)dt;
        row.handwritten_v2_elastic_encrypt_auth_us   = (double)dt / (double)iters / 1000.0;
        row.barrier_codegen_encrypt_overhead_pct =
            (row.handwritten_v2_elastic_encrypt_auth_gbps - row.lean_v3_mesh_hop_encrypt_auth_gbps) /
            row.handwritten_v2_elastic_encrypt_auth_gbps * 100.0;
    }

    /* =========================================================================
     * (e3) OpenSSL 3 `AES-256-GCM` full encrypt+auth (pre-expanded key, 16B AAD)
     * ========================================================================= */
    {
        uint8_t iv12[12], tag16[16];
        int outl = 0, finl = 0;
        for (size_t i = 0; i < warmup; ++i) {
            set_nonce12(iv12, i);
            (void)EVP_EncryptInit_ex(gcm_enc_ctx, NULL, NULL, NULL, iv12);
            (void)EVP_EncryptUpdate(gcm_enc_ctx, NULL, &outl, aad16, 16);
            (void)EVP_EncryptUpdate(gcm_enc_ctx, ct_buf, &outl, msg_real, (int)cap_bytes);
            (void)EVP_EncryptFinal_ex(gcm_enc_ctx, ct_buf + outl, &finl);
            (void)EVP_CIPHER_CTX_ctrl(gcm_enc_ctx, EVP_CTRL_GCM_GET_TAG, 16, tag16);
            sink ^= tag16[0] ^ ct_buf[0];
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                set_nonce12(iv12, i);
                (void)EVP_EncryptInit_ex(gcm_enc_ctx, NULL, NULL, NULL, iv12);
                (void)EVP_EncryptUpdate(gcm_enc_ctx, NULL, &outl, aad16, 16);
                (void)EVP_EncryptUpdate(gcm_enc_ctx, ct_buf, &outl, msg_real, (int)cap_bytes);
                (void)EVP_EncryptFinal_ex(gcm_enc_ctx, ct_buf + outl, &finl);
                (void)EVP_CIPHER_CTX_ctrl(gcm_enc_ctx, EVP_CTRL_GCM_GET_TAG, 16, tag16);
                sink ^= tag16[0] ^ ct_buf[0];
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.openssl_aes256_gcm_encrypt_auth_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)dt;
        row.openssl_aes256_gcm_encrypt_auth_us   = (double)dt / (double)iters / 1000.0;
    }

    /* =========================================================================
     * (e4) OpenSSL 3 `ChaCha20-Poly1305` full encrypt+auth (16B AAD)
     * ========================================================================= */
    {
        uint8_t iv12[12], tag16[16];
        int outl = 0, finl = 0;
        for (size_t i = 0; i < warmup; ++i) {
            set_nonce12(iv12, i);
            (void)EVP_EncryptInit_ex(cc_enc_ctx, NULL, NULL, NULL, iv12);
            (void)EVP_EncryptUpdate(cc_enc_ctx, NULL, &outl, aad16, 16);
            (void)EVP_EncryptUpdate(cc_enc_ctx, ct_buf, &outl, msg_real, (int)cap_bytes);
            (void)EVP_EncryptFinal_ex(cc_enc_ctx, ct_buf + outl, &finl);
            (void)EVP_CIPHER_CTX_ctrl(cc_enc_ctx, EVP_CTRL_AEAD_GET_TAG, 16, tag16);
            sink ^= tag16[0] ^ ct_buf[0];
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                set_nonce12(iv12, i);
                (void)EVP_EncryptInit_ex(cc_enc_ctx, NULL, NULL, NULL, iv12);
                (void)EVP_EncryptUpdate(cc_enc_ctx, NULL, &outl, aad16, 16);
                (void)EVP_EncryptUpdate(cc_enc_ctx, ct_buf, &outl, msg_real, (int)cap_bytes);
                (void)EVP_EncryptFinal_ex(cc_enc_ctx, ct_buf + outl, &finl);
                (void)EVP_CIPHER_CTX_ctrl(cc_enc_ctx, EVP_CTRL_AEAD_GET_TAG, 16, tag16);
                sink ^= tag16[0] ^ ct_buf[0];
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.openssl_chacha20_poly1305_encrypt_auth_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)dt;
        row.openssl_chacha20_poly1305_encrypt_auth_us   = (double)dt / (double)iters / 1000.0;
    }

    /* =========================================================================
     * (f) PQ-Hybrid Dual-Fallback Overlay (`wire_hybrid = wire_elastic ^ ChaCha20`)
     * ========================================================================= */
    {
        uint8_t iv16[16];
        int outl = 0;
        qkd_v3_u128_t tag = {0, 0};

        /* Standalone OpenSSL ChaCha20 stream XOR over wire_len (for exact composition clarity) */
        for (size_t i = 0; i < warmup; ++i) {
            set_chacha_iv16(iv16, i);
            (void)EVP_EncryptInit_ex(pq_enc_ctx, NULL, NULL, NULL, iv16);
            (void)EVP_EncryptUpdate(pq_enc_ctx, wire_hyb, &outl, wire, (int)wire_len);
            sink ^= wire_hyb[0];
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                set_chacha_iv16(iv16, i);
                (void)EVP_EncryptInit_ex(pq_enc_ctx, NULL, NULL, NULL, iv16);
                (void)EVP_EncryptUpdate(pq_enc_ctx, wire_hyb, &outl, wire, (int)wire_len);
                sink ^= wire_hyb[0];
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        uint64_t dt = median3_u64(dts[0], dts[1], dts[2]);
        row.openssl_chacha20_stream_gbps = ((double)iters * (double)wire_len * 8.0) / (double)dt;
        row.openssl_chacha20_stream_us   = (double)dt / (double)iters / 1000.0;

        for (size_t i = 0; i < warmup; ++i) {
            uint8_t is_r = (uint8_t)((i % 10U) == 0U);
            size_t cons = qkd_v3_mesh_hop_encrypt_ct(
                wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
            );
            memcpy(wire + wire_len, &tag.lo, 8);
            memcpy(wire + wire_len + 8, &tag.hi, 8);
            set_chacha_iv16(iv16, i);
            (void)EVP_EncryptInit_ex(pq_enc_ctx, NULL, NULL, NULL, iv16);
            (void)EVP_EncryptUpdate(pq_enc_ctx, wire_hyb, &outl, wire, (int)hyb_frame_len);
            sink ^= cons ^ wire_hyb[0] ^ wire_hyb[wire_len];
        }
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                uint8_t is_r = (uint8_t)((i % 10U) == 0U);
                size_t cons = qkd_v3_mesh_hop_encrypt_ct(
                    wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                    is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
                );
                memcpy(wire + wire_len, &tag.lo, 8);
                memcpy(wire + wire_len + 8, &tag.hi, 8);
                set_chacha_iv16(iv16, i);
                (void)EVP_EncryptInit_ex(pq_enc_ctx, NULL, NULL, NULL, iv16);
                (void)EVP_EncryptUpdate(pq_enc_ctx, wire_hyb, &outl, wire, (int)hyb_frame_len);
                sink ^= cons ^ wire_hyb[0] ^ wire_hyb[wire_len];
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        dt = median3_u64(dts[0], dts[1], dts[2]);
        row.pq_hybrid_encrypt_auth_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)dt;
        row.pq_hybrid_encrypt_auth_us   = (double)dt / (double)iters / 1000.0;
        row.pq_hybrid_encrypt_overhead_pct =
            (row.lean_v3_mesh_hop_encrypt_auth_gbps - row.pq_hybrid_encrypt_auth_gbps) /
            row.lean_v3_mesh_hop_encrypt_auth_gbps * 100.0;
        row.pq_hybrid_added_latency_us =
            row.pq_hybrid_encrypt_auth_us - row.lean_v3_mesh_hop_encrypt_auth_us;

        /* Full PQ-Hybrid roundtrip: v3 encrypt -> ChaCha20 XOR (wire||tag) -> un-XOR -> v3 decrypt */
        uint32_t rec_len = 0;
        uint8_t rec_real = 0, rec_nh = 0, rec_ttl = 0;
        size_t dec_bits = 0;
        qkd_v3_u128_t tag_rec = {0, 0};
        for (int tr = 0; tr < 3; ++tr) {
            t0 = now_ns();
            for (size_t i = 0; i < iters; ++i) {
                uint8_t is_r = (uint8_t)((i % 10U) == 0U);
                qkd_v3_mesh_hop_encrypt_ct(
                    wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
                    is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127_v3, pad127_v3
                );
                memcpy(wire + wire_len, &tag.lo, 8);
                memcpy(wire + wire_len + 8, &tag.hi, 8);
                set_chacha_iv16(iv16, i);
                (void)EVP_EncryptInit_ex(pq_enc_ctx, NULL, NULL, NULL, iv16);
                (void)EVP_EncryptUpdate(pq_enc_ctx, wire_hyb, &outl, wire, (int)hyb_frame_len);
                (void)EVP_DecryptInit_ex(pq_dec_ctx, NULL, NULL, NULL, iv16);
                (void)EVP_DecryptUpdate(pq_dec_ctx, wire_unhyb, &outl, wire_hyb, (int)hyb_frame_len);
                memcpy(&tag_rec.lo, wire_unhyb + wire_len, 8);
                memcpy(&tag_rec.hi, wire_unhyb + wire_len + 8, 8);
                int ok = qkd_v3_mesh_hop_decrypt_ct(
                    out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
                    7, 42, 3, i, wire_unhyb, tag_rec, cap_bytes, qkd_hdr, qkd_body, r127_v3, pad127_v3
                );
                sink ^= (uint64_t)ok ^ dec_bits;
            }
            t1 = now_ns();
            dts[tr] = t1 - t0;
        }
        dt = median3_u64(dts[0], dts[1], dts[2]);
        row.pq_hybrid_roundtrip_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)dt;
        row.pq_hybrid_roundtrip_us   = (double)dt / (double)iters / 1000.0;
    }

    row.sink_guard = (uint64_t)(sink & 0ULL);

    EVP_MAC_CTX_free(poly_ctx);
    EVP_CIPHER_CTX_free(gmac_ctx);
    EVP_CIPHER_CTX_free(gcm_enc_ctx);
    EVP_CIPHER_CTX_free(gcm_dec_ctx);
    EVP_CIPHER_CTX_free(cc_enc_ctx);
    EVP_CIPHER_CTX_free(cc_dec_ctx);
    EVP_CIPHER_CTX_free(pq_enc_ctx);
    EVP_CIPHER_CTX_free(pq_dec_ctx);

    free(msg_real); free(msg_zero); free(out_msg);
    free(wire); free(wire_hyb); free(wire_unhyb);
    free(ct_buf); free(pt_buf); free(qkd_body); free(qrng);

    return row;
}

static void print_row_json(const baseline_row_t *r, int is_last) {
    printf("    {\n");
    printf("      \"payload_bytes\": %u,\n", r->payload_bytes);
    printf("      \"wire_bytes\": %u,\n", r->payload_bytes + 4U);
    printf("      \"iterations\": %zu,\n", r->iterations);
    printf("      \"all_checks_passed\": %s,\n", r->all_checks_passed ? "true" : "false");
    printf("      \"pq_hybrid_extra_qkd_bits_chaff\": %d,\n", r->pq_hybrid_extra_qkd_bits_chaff);
    printf("      \"lean_v3_m127_mesh_aad_mac_gbps\": %.2f,\n", r->lean_v3_m127_mesh_aad_mac_gbps);
    printf("      \"lean_v3_m127_mesh_aad_mac_us\": %.4f,\n", r->lean_v3_m127_mesh_aad_mac_us);
    printf("      \"handwritten_v2_m127_aad_mac_gbps\": %.2f,\n", r->handwritten_v2_m127_aad_mac_gbps);
    printf("      \"handwritten_v2_m127_aad_mac_us\": %.4f,\n", r->handwritten_v2_m127_aad_mac_us);
    printf("      \"barrier_codegen_mac_overhead_pct\": %.2f,\n", r->barrier_codegen_mac_overhead_pct);
    printf("      \"openssl_poly1305_mac_gbps\": %.2f,\n", r->openssl_poly1305_mac_gbps);
    printf("      \"openssl_poly1305_mac_us\": %.4f,\n", r->openssl_poly1305_mac_us);
    printf("      \"openssl_aes256_gmac_gbps\": %.2f,\n", r->openssl_aes256_gmac_gbps);
    printf("      \"openssl_aes256_gmac_us\": %.4f,\n", r->openssl_aes256_gmac_us);
    printf("      \"lean_v3_mesh_hop_encrypt_auth_gbps\": %.2f,\n", r->lean_v3_mesh_hop_encrypt_auth_gbps);
    printf("      \"lean_v3_mesh_hop_encrypt_auth_us\": %.4f,\n", r->lean_v3_mesh_hop_encrypt_auth_us);
    printf("      \"lean_v3_mesh_hop_roundtrip_gbps\": %.2f,\n", r->lean_v3_mesh_hop_roundtrip_gbps);
    printf("      \"lean_v3_mesh_hop_roundtrip_us\": %.4f,\n", r->lean_v3_mesh_hop_roundtrip_us);
    printf("      \"handwritten_v2_elastic_encrypt_auth_gbps\": %.2f,\n", r->handwritten_v2_elastic_encrypt_auth_gbps);
    printf("      \"handwritten_v2_elastic_encrypt_auth_us\": %.4f,\n", r->handwritten_v2_elastic_encrypt_auth_us);
    printf("      \"barrier_codegen_encrypt_overhead_pct\": %.2f,\n", r->barrier_codegen_encrypt_overhead_pct);
    printf("      \"openssl_aes256_gcm_encrypt_auth_gbps\": %.2f,\n", r->openssl_aes256_gcm_encrypt_auth_gbps);
    printf("      \"openssl_aes256_gcm_encrypt_auth_us\": %.4f,\n", r->openssl_aes256_gcm_encrypt_auth_us);
    printf("      \"openssl_chacha20_poly1305_encrypt_auth_gbps\": %.2f,\n", r->openssl_chacha20_poly1305_encrypt_auth_gbps);
    printf("      \"openssl_chacha20_poly1305_encrypt_auth_us\": %.4f,\n", r->openssl_chacha20_poly1305_encrypt_auth_us);
    printf("      \"openssl_chacha20_stream_gbps\": %.2f,\n", r->openssl_chacha20_stream_gbps);
    printf("      \"openssl_chacha20_stream_us\": %.4f,\n", r->openssl_chacha20_stream_us);
    printf("      \"pq_hybrid_encrypt_auth_gbps\": %.2f,\n", r->pq_hybrid_encrypt_auth_gbps);
    printf("      \"pq_hybrid_encrypt_auth_us\": %.4f,\n", r->pq_hybrid_encrypt_auth_us);
    printf("      \"pq_hybrid_roundtrip_gbps\": %.2f,\n", r->pq_hybrid_roundtrip_gbps);
    printf("      \"pq_hybrid_roundtrip_us\": %.4f,\n", r->pq_hybrid_roundtrip_us);
    printf("      \"pq_hybrid_encrypt_overhead_pct\": %.2f,\n", r->pq_hybrid_encrypt_overhead_pct);
    printf("      \"pq_hybrid_added_latency_us\": %.4f,\n", r->pq_hybrid_added_latency_us);
    printf("      \"sink_guard\": %llu\n", (unsigned long long)r->sink_guard);
    printf("    }%s\n", is_last ? "" : ",");
}

int main(void) {
    EVP_MAC *poly_mac_alg = EVP_MAC_fetch(NULL, "POLY1305", NULL);
    if (!poly_mac_alg) {
        die_msg("EVP_MAC_fetch(POLY1305) failed");
    }

    const uint32_t sizes[5] = {64U, 512U, 4096U, 16384U, 65536U};
    const size_t iters[5]   = {150000U, 80000U, 25000U, 8000U, 3000U};
    baseline_row_t rows[5];
    int all_ok = 1;

    for (int idx = 0; idx < 5; ++idx) {
        rows[idx] = run_size_benchmark(sizes[idx], iters[idx], poly_mac_alg);
        if (!rows[idx].all_checks_passed || rows[idx].pq_hybrid_extra_qkd_bits_chaff != 0) {
            all_ok = 0;
        }
    }

    c11_latency_dist_t rt4k = measure_c11_4kb_roundtrip_dist();

    printf("{\n");
    printf("  \"benchmark\": \"VerifiedQKD v4 Single-Core External Crypto Baselines, Barrier Ablation & PQ-Hybrid Overlay\",\n");
    printf("  \"timing_methodology\": \"median-of-3 timed trials per primitive after warmup\",\n");
    printf("  \"openssl_version\": \"%s\",\n", OpenSSL_version(OPENSSL_VERSION));
    printf("  \"pq_hybrid_overlay_semantics\": \"frame_hybrid = (wire_elastic || tag_m127) ^ ChaCha20(k_pq, nonce); 0 extra QKD bits\",\n");
    printf("  \"all_primitives_verified\": %s,\n", all_ok ? "true" : "false");
    printf("  \"c11_4kb_roundtrip_latency_us\": {\n");
    printf("    \"samples\": %zu,\n", rt4k.samples);
    printf("    \"batch_size\": %zu,\n", rt4k.batch_size);
    printf("    \"median_us\": %.4f,\n", rt4k.median_us);
    printf("    \"mean_us\": %.4f,\n", rt4k.mean_us);
    printf("    \"p95_us\": %.4f,\n", rt4k.p95_us);
    printf("    \"min_us\": %.4f,\n", rt4k.min_us);
    printf("    \"max_us\": %.4f,\n", rt4k.max_us);
    printf("    \"sink_guard\": %llu\n", (unsigned long long)rt4k.sink_guard);
    printf("  },\n");
    printf("  \"results\": [\n");
    for (int idx = 0; idx < 5; ++idx) {
        print_row_json(&rows[idx], idx == 4);
    }
    printf("  ]\n");
    printf("}\n");

    EVP_MAC_free(poly_mac_alg);
    return all_ok ? 0 : 1;
}
