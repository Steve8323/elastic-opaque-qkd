/*
 * bench_v3.c — Differential Verification, Multi-Gbps Throughput Benchmarks &
 *              Dudect Constant-Time Welch t-Test for Lean-Generated VerifiedQKD v3 Kernel
 */

#include "verified_qkd_v3.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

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

static __uint128_t ref_m127_add(__uint128_t a, __uint128_t b) {
    const __uint128_t M127 = (((__uint128_t)1U) << 127) - 1U;
    __uint128_t s = a + b;
    return (s >= M127) ? (s - M127) : s;
}

static __uint128_t ref_m127_mul_bitbybit(__uint128_t a, __uint128_t b) {
    const __uint128_t M127 = (((__uint128_t)1U) << 127) - 1U;
    __uint128_t res = 0;
    __uint128_t cur = a % M127;
    __uint128_t mult = b % M127;
    for (int bit = 0; bit < 127; ++bit) {
        if ((mult >> bit) & 1U) res = ref_m127_add(res, cur);
        cur = ref_m127_add(cur, cur);
    }
    return res;
}

static qkd_v3_u128_t sample_m127_lt(uint64_t *rng) {
    for (;;) {
        uint64_t lo = xorshift64(rng);
        uint64_t hi = xorshift64(rng) & 0x7FFFFFFFFFFFFFFFULL;
        if (!(lo == 0xFFFFFFFFFFFFFFFFULL && hi == 0x7FFFFFFFFFFFFFFFULL)) {
            qkd_v3_u128_t v = {lo, hi};
            return v;
        }
    }
}

static int verify_generated_kernels(void) {
    uint64_t rng = 0xDEADBEEF1337C0DEULL;
    const __uint128_t M127 = (((__uint128_t)1U) << 127) - 1U;
    const uint64_t M61 = 2305843009213693951ULL;

    /* Boundary values: 0, 1, 2^64-1, 2^64, M127-2, M127-1 */
    qkd_v3_u128_t bounds[6] = {
        {0ULL, 0ULL},
        {1ULL, 0ULL},
        {0xFFFFFFFFFFFFFFFFULL, 0ULL},
        {0ULL, 1ULL},
        {0xFFFFFFFFFFFFFFFDULL, 0x7FFFFFFFFFFFFFFFULL},
        {0xFFFFFFFFFFFFFFFEULL, 0x7FFFFFFFFFFFFFFFULL}
    };

    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            __uint128_t a = (((__uint128_t)bounds[i].hi) << 64) | bounds[i].lo;
            __uint128_t b = (((__uint128_t)bounds[j].hi) << 64) | bounds[j].lo;
            qkd_v3_u128_t g_add = qkd_v3_m127_add(bounds[i], bounds[j]);
            __uint128_t e_add = ref_m127_add(a, b);
            if (g_add.lo != (uint64_t)e_add || g_add.hi != (uint64_t)(e_add >> 64)) return 0;

            qkd_v3_u128_t g_mul = qkd_v3_m127_mul(bounds[i], bounds[j]);
            __uint128_t e_mul = ref_m127_mul_bitbybit(a, b);
            if (g_mul.lo != (uint64_t)e_mul || g_mul.hi != (uint64_t)(e_mul >> 64)) return 0;

            for (int k = 0; k < 6; ++k) {
                __uint128_t w = (((__uint128_t)bounds[k].hi) << 64) | bounds[k].lo;
                qkd_v3_u128_t g_fma = qkd_v3_m127_fma(bounds[k], bounds[i], bounds[j]);
                __uint128_t e_fma = ref_m127_add(w, e_mul);
                if (g_fma.lo != (uint64_t)e_fma || g_fma.hi != (uint64_t)(e_fma >> 64)) return 0;
            }
        }
    }

    /* 1,000 randomized M127 FMA & M61 FMA checks */
    for (int t = 0; t < 1000; ++t) {
        qkd_v3_u128_t w = sample_m127_lt(&rng);
        qkd_v3_u128_t r = sample_m127_lt(&rng);
        qkd_v3_u128_t a = sample_m127_lt(&rng);
        qkd_v3_u128_t g = qkd_v3_m127_fma(w, r, a);
        __uint128_t ww = (((__uint128_t)w.hi) << 64) | w.lo;
        __uint128_t rr = (((__uint128_t)r.hi) << 64) | r.lo;
        __uint128_t aa = (((__uint128_t)a.hi) << 64) | a.lo;
        __uint128_t exp = ref_m127_add(ww, ref_m127_mul_bitbybit(rr, aa));
        if (g.lo != (uint64_t)exp || g.hi != (uint64_t)(exp >> 64)) return 0;
        if (((((__uint128_t)g.hi) << 64) | g.lo) >= M127) return 0;

        uint64_t w61 = xorshift64(&rng) % M61;
        uint64_t r61 = xorshift64(&rng) % M61;
        uint64_t a61 = xorshift64(&rng) % M61;
        uint64_t g61 = qkd_v3_m61_fma(w61, r61, a61);
        uint64_t e61 = (uint64_t)(((__uint128_t)w61 + (__uint128_t)r61 * (__uint128_t)a61) % M61);
        if (g61 != e61) return 0;
    }
    return 1;
}

static void benchmark_size(uint32_t cap_bytes, size_t iters) {
    uint64_t rng = 0x123456789ABCDEF0ULL ^ cap_bytes;
    uint8_t *msg_real = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *msg_zero = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *out_msg  = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *wire     = (uint8_t *)calloc(cap_bytes + 4, 1);
    uint8_t *qkd_body = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *qrng     = (uint8_t *)calloc(cap_bytes + 4, 1);
    uint8_t qkd_hdr[4] = {0x5A, 0xA5, 0x3C, 0xC3};

    for (size_t i = 0; i < cap_bytes; ++i) {
        msg_real[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
        qkd_body[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    }
    for (size_t i = 0; i < cap_bytes + 4; ++i) {
        qrng[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    }

    qkd_v3_u128_t r127   = {0x13579BDF2468ACE1ULL, 0x2468ACE113579BDFULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_v3_u128_t pad127 = {0xFEDCBA9876543210ULL, 0x1122334455667788ULL & 0x7FFFFFFFFFFFFFFFULL};

    qkd_v3_u128_t tag = {0, 0};
    uint32_t rec_len = 0;
    uint8_t rec_real = 0, rec_nh = 0, rec_ttl = 0;
    size_t enc_bits = 0, dec_bits = 0;
    int all_ok = 1;

    /* Real mesh hop roundtrip + AAD tamper rejection (epoch, edge, hop, seq, 1-bit wire) */
    enc_bits = qkd_v3_mesh_hop_encrypt_ct(
        wire, &tag, 7, 42, 3, 101, msg_real, cap_bytes, 1, 19, 5, cap_bytes,
        qkd_hdr, qkd_body, qrng, r127, pad127
    );
    int ok1 = qkd_v3_mesh_hop_decrypt_ct(
        out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
        7, 42, 3, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127
    );
    if (!ok1 || rec_real != 1 || rec_nh != 19 || rec_ttl != 5 || rec_len != cap_bytes ||
        memcmp(out_msg, msg_real, cap_bytes) != 0 || enc_bits != dec_bits ||
        enc_bits != 32ULL + 8ULL * (size_t)cap_bytes) {
        all_ok = 0;
    }

    /* Cross-epoch / cross-edge / cross-hop / replay / 1-bit tamper MUST reject */
    if (qkd_v3_mesh_hop_decrypt_ct(out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            8, 42, 3, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127) != 0) all_ok = 0;
    if (qkd_v3_mesh_hop_decrypt_ct(out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 43, 3, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127) != 0) all_ok = 0;
    if (qkd_v3_mesh_hop_decrypt_ct(out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 4, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127) != 0) all_ok = 0;
    if (qkd_v3_mesh_hop_decrypt_ct(out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 3, 102, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127) != 0) all_ok = 0;
    wire[cap_bytes + 3] ^= 0x80;
    if (qkd_v3_mesh_hop_decrypt_ct(out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 3, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127) != 0) all_ok = 0;
    wire[cap_bytes + 3] ^= 0x80;

    /* Chaff mesh hop: consumes ONLY 1 enc bit! */
    enc_bits = qkd_v3_mesh_hop_encrypt_ct(
        wire, &tag, 7, 42, 3, 102, msg_zero, 0, 0, 99, 7, cap_bytes,
        qkd_hdr, qkd_body, qrng, r127, pad127
    );
    int ok2 = qkd_v3_mesh_hop_decrypt_ct(
        out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
        7, 42, 3, 102, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127
    );
    if (!ok2 || rec_real != 0 || rec_nh != 0 || rec_ttl != 0 || rec_len != 0 ||
        enc_bits != 1 || dec_bits != 1) {
        all_ok = 0;
    }

    volatile uint64_t sink = 0;

    /* 1. Verified Lean-Generated 4-Way ILP M127 Mesh-AAD MAC */
    uint64_t t0 = now_ns();
    for (size_t i = 0; i < iters; ++i) {
        qkd_v3_u128_t tg = qkd_v3_horner4_m127_mesh_aad_bytes120(
            7, 42, 3, i, wire, (size_t)cap_bytes + 4, r127, pad127
        );
        sink ^= tg.lo;
    }
    uint64_t t1 = now_ns();
    double mac_gbps = ((double)iters * (double)(cap_bytes + 4) * 8.0) / (double)(t1 - t0);

    /* 2. Verified Lean-Generated v3 Mesh Hop Encrypt (10% real / 90% 1-bit chaff) */
    t0 = now_ns();
    for (size_t i = 0; i < iters; ++i) {
        uint8_t is_r = (uint8_t)((i % 10) == 0);
        size_t cons = qkd_v3_mesh_hop_encrypt_ct(
            wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
            is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127
        );
        sink ^= tag.lo ^ cons;
    }
    t1 = now_ns();
    double enc_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)(t1 - t0);

    /* 3. Full v3 Mesh Hop Round-Trip (Enc + M127 Mesh AAD + Verify + Dec) */
    t0 = now_ns();
    for (size_t i = 0; i < iters; ++i) {
        uint8_t is_r = (uint8_t)((i % 10) == 0);
        qkd_v3_mesh_hop_encrypt_ct(
            wire, &tag, 7, 42, 3, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0,
            is_r, 19, 5, cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127
        );
        int ok = qkd_v3_mesh_hop_decrypt_ct(
            out_msg, &rec_len, &rec_real, &rec_nh, &rec_ttl, &dec_bits,
            7, 42, 3, i, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127
        );
        sink ^= (uint64_t)ok ^ dec_bits;
    }
    t1 = now_ns();
    double rt_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)(t1 - t0);
    double rt_us   = (double)(t1 - t0) / (double)iters / 1000.0;

    printf("    {\n");
    printf("      \"payload_bytes\": %u,\n", cap_bytes);
    printf("      \"iterations\": %zu,\n", iters);
    printf("      \"all_mesh_security_checks_passed\": %s,\n", all_ok ? "true" : "false");
    printf("      \"gen_m127_4way_mesh_aad_mac_gbps\": %.2f,\n", mac_gbps);
    printf("      \"gen_v3_mesh_hop_encrypt_gbps\": %.2f,\n", enc_gbps);
    printf("      \"gen_v3_mesh_hop_roundtrip_gbps\": %.2f,\n", rt_gbps);
    printf("      \"gen_v3_mesh_hop_roundtrip_us\": %.3f,\n", rt_us);
    printf("      \"sink_guard\": %llu\n", (unsigned long long)(sink & 0ULL));
    printf("    }");

    free(msg_real); free(msg_zero); free(out_msg);
    free(wire); free(qkd_body); free(qrng);
}

static void dudect_mesh_hop_audit(uint32_t cap_bytes, size_t samples, size_t batch) {
    uint64_t rng = 0xCAFEBABE20261205ULL ^ cap_bytes;
    uint8_t *msg_real = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *msg_zero = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *out_msg  = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *wire     = (uint8_t *)calloc(cap_bytes + 4, 1);
    uint8_t *qkd_body = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *qrng     = (uint8_t *)calloc(cap_bytes + 4, 1);
    uint8_t qkd_hdr[4] = {0x33, 0xCC, 0x77, 0xAA};

    for (size_t i = 0; i < cap_bytes; ++i) {
        msg_real[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
        qkd_body[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    }
    for (size_t i = 0; i < cap_bytes + 4; ++i) qrng[i] = (uint8_t)(xorshift64(&rng) & 0xFF);

    qkd_v3_u128_t r127   = {0x13579BDF2468ACE1ULL, 0x2468ACE113579BDFULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_v3_u128_t pad127 = {0xFEDCBA9876543210ULL, 0x1122334455667788ULL & 0x7FFFFFFFFFFFFFFFULL};

    double *t_real  = (double *)malloc(samples * sizeof(double));
    double *t_chaff = (double *)malloc(samples * sizeof(double));
    size_t n_real = 0, n_chaff = 0;
    volatile uint64_t guard = 0;

    for (size_t s = 0; s < samples * 2; ++s) {
        int cls = (int)(xorshift64(&rng) & 1ULL);
        if (cls == 0 && n_real >= samples) cls = 1;
        if (cls == 1 && n_chaff >= samples) cls = 0;

        uint64_t t0 = now_ns();
        for (size_t b = 0; b < batch; ++b) {
            qkd_v3_u128_t tag = {0, 0};
            uint32_t rlen = 0;
            uint8_t rreal = 0, rnh = 0, rttl = 0;
            size_t dec_bits = 0;
            if (cls == 0) {
                qkd_v3_mesh_hop_encrypt_ct(
                    wire, &tag, 9, 77, 2, s * batch + b, msg_real, cap_bytes, 1, 11, 4, cap_bytes,
                    qkd_hdr, qkd_body, qrng, r127, pad127
                );
            } else {
                qkd_v3_mesh_hop_encrypt_ct(
                    wire, &tag, 9, 77, 2, s * batch + b, msg_zero, 0, 0, 0, 0, cap_bytes,
                    qkd_hdr, qkd_body, qrng, r127, pad127
                );
            }
            int ok = qkd_v3_mesh_hop_decrypt_ct(
                out_msg, &rlen, &rreal, &rnh, &rttl, &dec_bits,
                9, 77, 2, s * batch + b, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127
            );
            guard ^= tag.lo ^ (uint64_t)ok ^ dec_bits;
        }
        uint64_t t1 = now_ns();
        double dt = (double)(t1 - t0) / (double)batch;
        if (cls == 0) t_real[n_real++] = dt;
        else t_chaff[n_chaff++] = dt;
    }

    size_t drop = samples / 20;
    double m1 = 0, m2 = 0, v1 = 0, v2 = 0;
    size_t cnt = samples - drop;
    for (size_t i = drop; i < samples; ++i) { m1 += t_real[i]; m2 += t_chaff[i]; }
    m1 /= (double)cnt; m2 /= (double)cnt;
    for (size_t i = drop; i < samples; ++i) {
        double d1 = t_real[i] - m1, d2 = t_chaff[i] - m2;
        v1 += d1 * d1; v2 += d2 * d2;
    }
    v1 /= (double)(cnt - 1); v2 /= (double)(cnt - 1);
    double welch_t = (m1 - m2) / sqrt(v1 / (double)cnt + v2 / (double)cnt + 1e-18);
    double diff_pct = fabs(m1 - m2) / ((m1 + m2) * 0.5) * 100.0;

    printf("  \"dudect_v3_mesh_hop_%ub\": {\n", cap_bytes);
    printf("    \"samples_per_class\": %zu,\n", cnt);
    printf("    \"frames_per_class\": %zu,\n", cnt * batch);
    printf("    \"mean_real_ns\": %.2f,\n", m1);
    printf("    \"mean_chaff_1bit_ns\": %.2f,\n", m2);
    printf("    \"diff_pct\": %.3f,\n", diff_pct);
    printf("    \"welch_t_stat\": %.3f,\n", welch_t);
    printf("    \"passed_abs_t_lt_4_5\": %s,\n", fabs(welch_t) < 4.5 ? "true" : "false");
    printf("    \"guard\": %llu\n", (unsigned long long)(guard & 0ULL));
    printf("  }");

    free(t_real); free(t_chaff);
    free(msg_real); free(msg_zero); free(out_msg);
    free(wire); free(qkd_body); free(qrng);
}

static void dudect_mesh_decrypt_tag_audit(uint32_t cap_bytes, size_t samples, size_t batch) {
    uint64_t rng = 0xDEADBEEF20261205ULL ^ cap_bytes;
    uint8_t *msg_real = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *out_msg  = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *wire     = (uint8_t *)calloc(cap_bytes + 4, 1);
    uint8_t *qkd_body = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *qrng     = (uint8_t *)calloc(cap_bytes + 4, 1);
    uint8_t qkd_hdr[4] = {0x33, 0xCC, 0x77, 0xAA};
    for (size_t i = 0; i < cap_bytes; ++i) {
        msg_real[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
        qkd_body[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    }
    for (size_t i = 0; i < cap_bytes + 4; ++i) qrng[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    qkd_v3_u128_t r127   = {0x13579BDF2468ACE1ULL, 0x2468ACE113579BDFULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_v3_u128_t pad127 = {0xFEDCBA9876543210ULL, 0x1122334455667788ULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_v3_u128_t valid_tag = {0, 0};
    qkd_v3_mesh_hop_encrypt_ct(
        wire, &valid_tag, 9, 77, 2, 123, msg_real, cap_bytes / 2, 1, 11, 4, cap_bytes,
        qkd_hdr, qkd_body, qrng, r127, pad127
    );
    qkd_v3_u128_t bad_tag = {valid_tag.lo ^ 1ULL, valid_tag.hi};

    double *t_ok  = (double *)malloc(samples * sizeof(double));
    double *t_bad = (double *)malloc(samples * sizeof(double));
    size_t n_ok = 0, n_bad = 0;
    volatile uint64_t guard = 0;

    for (size_t s = 0; s < samples * 2; ++s) {
        int cls = (int)(xorshift64(&rng) & 1ULL);
        if (cls == 0 && n_ok >= samples) cls = 1;
        if (cls == 1 && n_bad >= samples) cls = 0;
        qkd_v3_u128_t use_tag = (cls == 0) ? valid_tag : bad_tag;

        uint64_t t0 = now_ns();
        for (size_t b = 0; b < batch; ++b) {
            uint32_t rlen = 0;
            uint8_t rreal = 0, rnh = 0, rttl = 0;
            size_t dec_bits = 0;
            int ok = qkd_v3_mesh_hop_decrypt_ct(
                out_msg, &rlen, &rreal, &rnh, &rttl, &dec_bits,
                9, 77, 2, 123, wire, use_tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127
            );
            guard ^= (uint64_t)ok ^ dec_bits ^ rlen;
        }
        uint64_t t1 = now_ns();
        double dt = (double)(t1 - t0) / (double)batch;
        if (cls == 0) t_ok[n_ok++] = dt;
        else t_bad[n_bad++] = dt;
    }

    size_t drop = samples / 20;
    double m1 = 0, m2 = 0, v1 = 0, v2 = 0;
    size_t cnt = samples - drop;
    for (size_t i = drop; i < samples; ++i) { m1 += t_ok[i]; m2 += t_bad[i]; }
    m1 /= (double)cnt; m2 /= (double)cnt;
    for (size_t i = drop; i < samples; ++i) {
        double d1 = t_ok[i] - m1, d2 = t_bad[i] - m2;
        v1 += d1 * d1; v2 += d2 * d2;
    }
    v1 /= (double)(cnt - 1); v2 /= (double)(cnt - 1);
    double welch_t = (m1 - m2) / sqrt(v1 / (double)cnt + v2 / (double)cnt + 1e-18);
    double diff_pct = fabs(m1 - m2) / ((m1 + m2) * 0.5) * 100.0;

    printf("  \"dudect_v3_mesh_decrypt_tag_ok_vs_bad_%ub\": {\n", cap_bytes);
    printf("    \"samples_per_class\": %zu,\n", cnt);
    printf("    \"frames_per_class\": %zu,\n", cnt * batch);
    printf("    \"mean_valid_tag_ns\": %.2f,\n", m1);
    printf("    \"mean_invalid_tag_ns\": %.2f,\n", m2);
    printf("    \"diff_pct\": %.3f,\n", diff_pct);
    printf("    \"welch_t_stat\": %.3f,\n", welch_t);
    printf("    \"passed_abs_t_lt_4_5\": %s,\n", fabs(welch_t) < 4.5 ? "true" : "false");
    printf("    \"guard\": %llu\n", (unsigned long long)(guard & 0ULL));
    printf("  }");

    free(t_ok); free(t_bad);
    free(msg_real); free(out_msg); free(wire); free(qkd_body); free(qrng);
}

int main(void) {
    int kernels_ok = verify_generated_kernels();
    printf("{\n");
    printf("  \"lean_generated_m127_m61_kernels_verified\": %s,\n", kernels_ok ? "true" : "false");
    printf("  \"verified_v3_mesh_benchmarks\": [\n");
    benchmark_size(64, 200000);   printf(",\n");
    benchmark_size(512, 100000);  printf(",\n");
    benchmark_size(4096, 30000);  printf(",\n");
    benchmark_size(16384, 10000); printf(",\n");
    benchmark_size(65536, 4000);  printf("\n");
    printf("  ],\n");
    dudect_mesh_hop_audit(4096, 4000, 40);
    printf(",\n");
    dudect_mesh_decrypt_tag_audit(4096, 4000, 40);
    printf("\n}\n");
    return kernels_ok ? 0 : 1;
}
