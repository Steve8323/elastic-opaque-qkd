/*
 * bench_qkd.c — Differential Verification, Multi-Gbps Throughput Benchmark &
 *               Dudect Constant-Time Welch t-Test for Verified ElasticOpaque-QKD v2
 */

#include "elastic_qkd.h"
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

/* Reference serial Horner over F_{2^61-1} matching CompactOpaque.polyMac */
static uint64_t ref_serial_m61_mac(const uint64_t *words, size_t k, uint64_t r, uint64_t pad) {
    __uint128_t acc = 0;
    for (size_t i = k; i > 0; --i) {
        acc = ((__uint128_t)words[i - 1] + (__uint128_t)r * acc) % QKD_MERSENNE_61;
    }
    __uint128_t h = ((__uint128_t)r * acc) % QKD_MERSENNE_61;
    return (uint64_t)((h + pad) % QKD_MERSENNE_61);
}

/* Exact 256-bit schoolbook reference mod (2^127 - 1) for differential verification */
static __uint128_t ref_m127_add(__uint128_t a, __uint128_t b) {
    const __uint128_t M127 = (((__uint128_t)1U) << 127) - 1U;
    __uint128_t s = a + b;
    return (s >= M127) ? (s - M127) : s;
}

/* Shift-and-add bit-by-bit reference modular multiply mod (2^127-1) — completely independent
 * algorithm from our 4-mul zero-division Mersenne FMA! */
static __uint128_t ref_m127_mul_bitbybit(__uint128_t a, __uint128_t b) {
    const __uint128_t M127 = (((__uint128_t)1U) << 127) - 1U;
    __uint128_t res = 0;
    __uint128_t cur = a % M127;
    __uint128_t mult = b % M127;
    for (int bit = 0; bit < 127; ++bit) {
        if ((mult >> bit) & 1U) {
            res = ref_m127_add(res, cur);
        }
        cur = ref_m127_add(cur, cur);
    }
    return res;
}

static qkd_u128_t ref_serial_m127_aad_mac(
    uint64_t epoch_id, uint64_t slot_seq,
    const qkd_u128_t *words, size_t k, qkd_u128_t r_in, qkd_u128_t pad_in
) {
    __uint128_t r = (((__uint128_t)r_in.hi) << 64) | r_in.lo;
    __uint128_t pad = (((__uint128_t)pad_in.hi) << 64) | pad_in.lo;
    __uint128_t acc = 0;
    for (size_t i = k; i > 0; --i) {
        __uint128_t w = (((__uint128_t)words[i - 1].hi) << 64) | words[i - 1].lo;
        acc = ref_m127_add(w, ref_m127_mul_bitbybit(r, acc));
    }
    acc = ref_m127_add((__uint128_t)slot_seq, ref_m127_mul_bitbybit(r, acc));
    acc = ref_m127_add((__uint128_t)epoch_id, ref_m127_mul_bitbybit(r, acc));
    __uint128_t h = ref_m127_mul_bitbybit(r, acc);
    __uint128_t tag = ref_m127_add(h, pad);
    qkd_u128_t out = {(uint64_t)tag, (uint64_t)(tag >> 64)};
    return out;
}

static qkd_u128_t sample_m127_lt(uint64_t *rng) {
    for (;;) {
        uint64_t lo = xorshift64(rng);
        uint64_t hi = xorshift64(rng) & 0x7FFFFFFFFFFFFFFFULL;
        /* Strictly < 2^127 - 1 (reject 0x7FFF...FFFF, 0xFFFF...FFFF) */
        if (!(lo == 0xFFFFFFFFFFFFFFFFULL && hi == 0x7FFFFFFFFFFFFFFFULL)) {
            qkd_u128_t v = {lo, hi};
            return v;
        }
    }
}

static int verify_all_horner_differential(void) {
    uint64_t rng = 0xDEADBEEFCAFEBABEULL;
    uint64_t words61[601];
    qkd_u128_t words127[601];

    uint64_t r61 = (xorshift64(&rng) % (QKD_MERSENNE_61 - 2)) + 1;
    uint64_t pad61 = xorshift64(&rng) % QKD_MERSENNE_61;
    qkd_u128_t r127 = sample_m127_lt(&rng);
    qkd_u128_t pad127 = sample_m127_lt(&rng);

    /* First verify qkd_mersenne127_fma against independent bit-by-bit modular arithmetic
     * on 500 random triples INCLUDING exact boundary w = r = acc = M127 - 1! */
    qkd_u128_t m127_max = {0xFFFFFFFFFFFFFFFEULL, 0x7FFFFFFFFFFFFFFFULL};
    {
        qkd_u128_t got_b = qkd_mersenne127_fma(m127_max, m127_max, m127_max);
        __uint128_t mm = (((__uint128_t)m127_max.hi) << 64) | m127_max.lo;
        __uint128_t exp_b = ref_m127_add(mm, ref_m127_mul_bitbybit(mm, mm));
        if (got_b.lo != (uint64_t)exp_b || got_b.hi != (uint64_t)(exp_b >> 64)) {
            fprintf(stderr, "M127 FMA BOUNDARY MISMATCH!\n");
            return 0;
        }
        for (int t = 0; t < 500; ++t) {
            qkd_u128_t w = sample_m127_lt(&rng), rv = sample_m127_lt(&rng), av = sample_m127_lt(&rng);
            qkd_u128_t got = qkd_mersenne127_fma(w, rv, av);
            __uint128_t ww = (((__uint128_t)w.hi) << 64) | w.lo;
            __uint128_t rr = (((__uint128_t)rv.hi) << 64) | rv.lo;
            __uint128_t aa = (((__uint128_t)av.hi) << 64) | av.lo;
            __uint128_t exp = ref_m127_add(ww, ref_m127_mul_bitbybit(rr, aa));
            if (got.lo != (uint64_t)exp || got.hi != (uint64_t)(exp >> 64)) {
                fprintf(stderr, "M127 FMA RANDOM MISMATCH at t=%d!\n", t);
                return 0;
            }
        }
    }

    for (size_t i = 0; i < 601; ++i) {
        words61[i] = xorshift64(&rng) & ((1ULL << 60) - 1ULL);
        words127[i].lo = xorshift64(&rng);
        words127[i].hi = xorshift64(&rng) & ((1ULL << 56) - 1ULL);
    }

    /* Check ALL 601 lengths (k = 0..600) for M61 4-way, M61 8-way, AND M127 4-way AAD! */
    for (size_t k = 0; k <= 600; ++k) {
        uint64_t ref61 = ref_serial_m61_mac(words61, k, r61, pad61);
        uint64_t h4 = qkd_horner4_mac_words(words61, k, r61, pad61);
        uint64_t h8 = qkd_horner8_mac_words(words61, k, r61, pad61);
        if (ref61 != h4 || ref61 != h8) {
            fprintf(stderr, "M61 MISMATCH at k=%zu: ref=%llu h4=%llu h8=%llu\n",
                    k, (unsigned long long)ref61, (unsigned long long)h4, (unsigned long long)h8);
            return 0;
        }
        uint64_t ep = 42 + k;
        uint64_t sq = 10000 + k * 7;
        qkd_u128_t ref127 = ref_serial_m127_aad_mac(ep, sq, words127, k, r127, pad127);
        qkd_u128_t got127 = qkd_horner4_m127_mac_aad_words(ep, sq, words127, k, r127, pad127);
        if (ref127.lo != got127.lo || ref127.hi != got127.hi) {
            fprintf(stderr, "M127 MISMATCH at k=%zu!\n", k);
            return 0;
        }
    }
    return 1;
}

static void benchmark_size(uint32_t cap_bytes, size_t iters) {
    uint64_t rng = 0x123456789ABCDEF0ULL ^ cap_bytes;
    uint8_t *msg_real = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *msg_zero = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *out_msg  = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *wire     = (uint8_t *)calloc(cap_bytes + 3, 1);
    uint8_t *qkd_body = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *qrng     = (uint8_t *)calloc(cap_bytes + 3, 1);
    uint8_t qkd_hdr[3] = {0x5A, 0xA5, 0x3C};

    for (size_t i = 0; i < cap_bytes; ++i) {
        msg_real[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
        qkd_body[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    }
    for (size_t i = 0; i < cap_bytes + 3; ++i) {
        qrng[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    }

    uint64_t r61 = 0x13579BDF2468ACE1ULL & QKD_MERSENNE_61;
    uint64_t pad61 = 0x0FEDCBA987654321ULL & QKD_MERSENNE_61;
    qkd_u128_t r127 = {0x13579BDF2468ACE1ULL, 0x2468ACE113579BDFULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_u128_t pad127 = {0xFEDCBA9876543210ULL, 0x1122334455667788ULL & 0x7FFFFFFFFFFFFFFFULL};

    /* Correctness check: Real full, Real 2B, Chaff, Replay reject, Reorder reject, 1-bit tamper reject */
    qkd_u128_t tag = {0, 0};
    uint32_t rec_len = 0;
    uint8_t rec_real = 0;
    size_t enc_bits = 0, dec_bits = 0;
    int all_ok = 1;

    enc_bits = qkd_elastic_v2_encrypt_ct(wire, &tag, 7, 101, msg_real, cap_bytes, 1, cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127);
    int ok1 = qkd_elastic_v2_decrypt_ct(out_msg, &rec_len, &rec_real, &dec_bits, 7, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127);
    if (!ok1 || rec_real != 1 || rec_len != cap_bytes || memcmp(out_msg, msg_real, cap_bytes) != 0 || enc_bits != dec_bits) all_ok = 0;

    /* Replay/Reorder check: different seq (102) or different epoch (8) MUST reject! */
    int bad_seq = qkd_elastic_v2_decrypt_ct(out_msg, &rec_len, &rec_real, &dec_bits, 7, 102, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127);
    int bad_ep  = qkd_elastic_v2_decrypt_ct(out_msg, &rec_len, &rec_real, &dec_bits, 8, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127);
    if (bad_seq != 0 || bad_ep != 0) all_ok = 0;

    /* 1-bit tamper check on local-QRNG/wire body MUST reject! */
    wire[cap_bytes] ^= 0x01;
    int bad_tamper = qkd_elastic_v2_decrypt_ct(out_msg, &rec_len, &rec_real, &dec_bits, 7, 101, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127);
    wire[cap_bytes] ^= 0x01;
    if (bad_tamper != 0) all_ok = 0;

    /* Chaff check: consumes ONLY 1 enc bit! */
    enc_bits = qkd_elastic_v2_encrypt_ct(wire, &tag, 7, 102, msg_zero, 0, 0, cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127);
    int ok2 = qkd_elastic_v2_decrypt_ct(out_msg, &rec_len, &rec_real, &dec_bits, 7, 102, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127);
    if (!ok2 || rec_real != 0 || rec_len != 0 || enc_bits != 1 || dec_bits != 1) all_ok = 0;

    /* 1. Benchmark 8-way ILP Mersenne-61 Poly-MAC */
    volatile uint64_t sink = 0;
    uint64_t t0 = now_ns();
    for (size_t i = 0; i < iters; ++i) {
        sink ^= qkd_horner8_mac_bytes56(wire, (size_t)cap_bytes + 3, r61, pad61 + i);
    }
    uint64_t t1 = now_ns();
    double m61_8way_gbps = ((double)iters * (double)(cap_bytes + 3) * 8.0) / (double)(t1 - t0);

    /* 2. Benchmark 4-way ILP Mersenne-127 AAD Poly-MAC (< 2^-118 security!) */
    t0 = now_ns();
    for (size_t i = 0; i < iters; ++i) {
        qkd_u128_t tg = qkd_horner4_m127_mac_aad_bytes120(7, i, wire, (size_t)cap_bytes + 3, r127, pad127);
        sink ^= tg.lo;
    }
    t1 = now_ns();
    double m127_4way_gbps = ((double)iters * (double)(cap_bytes + 3) * 8.0) / (double)(t1 - t0);

    /* 3. Benchmark Constant-Time ElasticOpaque v2 Encrypt + M127 AAD MAC */
    t0 = now_ns();
    for (size_t i = 0; i < iters; ++i) {
        uint8_t is_r = (uint8_t)((i % 10) == 0);
        size_t consumed = qkd_elastic_v2_encrypt_ct(
            wire, &tag, 7, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0, is_r,
            cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127
        );
        sink ^= tag.lo ^ consumed;
    }
    t1 = now_ns();
    double enc_v2_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)(t1 - t0);

    /* 4. Benchmark Full Constant-Time v2 Round-Trip (Enc+M127+Verify+Dec) */
    t0 = now_ns();
    for (size_t i = 0; i < iters; ++i) {
        uint8_t is_r = (uint8_t)((i % 10) == 0);
        qkd_elastic_v2_encrypt_ct(
            wire, &tag, 7, i, is_r ? msg_real : msg_zero, is_r ? cap_bytes : 0, is_r,
            cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127
        );
        int ok = qkd_elastic_v2_decrypt_ct(
            out_msg, &rec_len, &rec_real, &dec_bits, 7, i, wire, tag,
            cap_bytes, qkd_hdr, qkd_body, r127, pad127
        );
        sink ^= (uint64_t)ok ^ dec_bits;
    }
    t1 = now_ns();
    double rt_v2_gbps = ((double)iters * (double)cap_bytes * 8.0) / (double)(t1 - t0);
    double rt_v2_us = (double)(t1 - t0) / (double)iters / 1000.0;

    /* Idle chaff key reduction vs CompactOpaque (with 127-bit M127 MAC!) */
    double compact_idle_bits = (double)cap_bytes * 8.0 + 1.0 + 127.0;
    double elastic_idle_bits = 1.0 + 127.0;
    double idle_factor = compact_idle_bits / elastic_idle_bits;
    double saved_10pct = (1.0 - (0.1 * ((double)cap_bytes * 8.0 + 24.0 + 127.0) + 0.9 * 128.0) / compact_idle_bits) * 100.0;

    printf("    {\n");
    printf("      \"payload_bytes\": %u,\n", cap_bytes);
    printf("      \"iterations\": %zu,\n", iters);
    printf("      \"all_security_checks_passed\": %s,\n", all_ok ? "true" : "false");
    printf("      \"m61_8way_mac_gbps\": %.2f,\n", m61_8way_gbps);
    printf("      \"m127_4way_aad_mac_gbps\": %.2f,\n", m127_4way_gbps);
    printf("      \"v2_m127_encrypt_gbps\": %.2f,\n", enc_v2_gbps);
    printf("      \"v2_m127_roundtrip_gbps\": %.2f,\n", rt_v2_gbps);
    printf("      \"v2_m127_roundtrip_us\": %.3f,\n", rt_v2_us);
    printf("      \"idle_chaff_key_reduction_x\": %.1f,\n", idle_factor);
    printf("      \"qkd_key_saved_10pct_duty_pct\": %.2f,\n", saved_10pct);
    printf("      \"sink_guard\": %llu\n", (unsigned long long)(sink & 0ULL));
    printf("    }");

    free(msg_real); free(msg_zero); free(out_msg);
    free(wire); free(qkd_body); free(qrng);
}

static void constant_time_welch_audit(uint32_t cap_bytes, size_t samples, size_t batch) {
    uint64_t rng = 0xCAFEBABE1337C0DEULL ^ cap_bytes;
    uint8_t *msg_real = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *msg_zero = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *out_msg  = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *wire     = (uint8_t *)calloc(cap_bytes + 3, 1);
    uint8_t *qkd_body = (uint8_t *)calloc(cap_bytes, 1);
    uint8_t *qrng     = (uint8_t *)calloc(cap_bytes + 3, 1);
    uint8_t qkd_hdr[3] = {0x33, 0xCC, 0x77};

    for (size_t i = 0; i < cap_bytes; ++i) {
        msg_real[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
        qkd_body[i] = (uint8_t)(xorshift64(&rng) & 0xFF);
    }
    for (size_t i = 0; i < cap_bytes + 3; ++i) qrng[i] = (uint8_t)(xorshift64(&rng) & 0xFF);

    qkd_u128_t r127 = {0x13579BDF2468ACE1ULL, 0x2468ACE113579BDFULL & 0x7FFFFFFFFFFFFFFFULL};
    qkd_u128_t pad127 = {0xFEDCBA9876543210ULL, 0x1122334455667788ULL & 0x7FFFFFFFFFFFFFFFULL};

    double *t_real = (double *)malloc(samples * sizeof(double));
    double *t_chaff = (double *)malloc(samples * sizeof(double));
    size_t n_real = 0, n_chaff = 0;
    volatile uint64_t guard = 0;

    for (size_t s = 0; s < samples * 2; ++s) {
        int cls = (int)(xorshift64(&rng) & 1ULL);
        if (cls == 0 && n_real >= samples) cls = 1;
        if (cls == 1 && n_chaff >= samples) cls = 0;

        uint64_t t0 = now_ns();
        for (size_t b = 0; b < batch; ++b) {
            qkd_u128_t tag = {0, 0};
            uint32_t rlen = 0;
            uint8_t rreal = 0;
            size_t dec_bits = 0;
            if (cls == 0) {
                qkd_elastic_v2_encrypt_ct(wire, &tag, 9, s * batch + b, msg_real, cap_bytes, 1, cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127);
            } else {
                qkd_elastic_v2_encrypt_ct(wire, &tag, 9, s * batch + b, msg_zero, 0, 0, cap_bytes, qkd_hdr, qkd_body, qrng, r127, pad127);
            }
            int ok = qkd_elastic_v2_decrypt_ct(out_msg, &rlen, &rreal, &dec_bits, 9, s * batch + b, wire, tag, cap_bytes, qkd_hdr, qkd_body, r127, pad127);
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

    printf("  \"constant_time_audit_v2_m127_%ub\": {\n", cap_bytes);
    printf("    \"samples_per_class\": %zu,\n", cnt);
    printf("    \"frames_per_class\": %zu,\n", cnt * batch);
    printf("    \"mean_real_ns\": %.2f,\n", m1);
    printf("    \"mean_chaff_1bit_ns\": %.2f,\n", m2);
    printf("    \"diff_pct\": %.3f,\n", diff_pct);
    printf("    \"welch_t_stat\": %.3f,\n", welch_t);
    printf("    \"guard\": %llu\n", (unsigned long long)(guard & 0ULL));
    printf("  }");

    free(t_real); free(t_chaff);
    free(msg_real); free(msg_zero); free(out_msg);
    free(wire); free(qkd_body); free(qrng);
}

static void benchmark_postproc(void) {
    uint64_t rng = 0x9988776655443322ULL;
    size_t n = 4096;
    uint8_t *alice = (uint8_t *)malloc(n);
    uint8_t *bob0  = (uint8_t *)malloc(n);
    uint8_t *bob   = (uint8_t *)malloc(n);
    /* Pseudorandom 2% QBER errors (82 randomly shuffled positions in 4096 bits, 5 rounds!) */
    size_t idx_perm[4096];
    for (size_t i = 0; i < n; ++i) {
        alice[i] = (uint8_t)(xorshift64(&rng) & 1U);
        bob0[i] = alice[i];
        idx_perm[i] = i;
    }
    for (size_t i = 0; i < 82; ++i) {
        size_t j = i + (size_t)(xorshift64(&rng) % (n - i));
        size_t tmp = idx_perm[i]; idx_perm[i] = idx_perm[j]; idx_perm[j] = tmp;
        bob0[idx_perm[i]] ^= 1U;
    }
    size_t resid = 999, leak = 0;
    size_t iters = 1000;
    uint64_t t0 = now_ns();
    for (size_t k = 0; k < iters; ++k) {
        memcpy(bob, bob0, n);
        leak = qkd_cascade_reconcile_c(alice, bob, n, 5, 16, &resid);
    }
    uint64_t t1 = now_ns();
    double cascade_us = (double)(t1 - t0) / (double)iters / 1000.0;

    size_t n_in = 4096, m_out = 2048;
    uint64_t sifted[64], seed[128], out[32];
    for (size_t i = 0; i < 64; ++i) sifted[i] = xorshift64(&rng);
    for (size_t i = 0; i < 128; ++i) seed[i] = xorshift64(&rng);
    t0 = now_ns();
    for (size_t k = 0; k < iters; ++k) {
        qkd_toeplitz_pa_u64(out, sifted, seed, n_in, m_out);
    }
    t1 = now_ns();
    double pa_us = (double)(t1 - t0) / (double)iters / 1000.0;
    double pa_mbps = (double)n_in / pa_us;

    printf("  \"cascade_4096b_2pct\": {\"residual_errors\": %zu, \"leaked_bits\": %zu, \"elapsed_us\": %.2f},\n",
           resid, leak, cascade_us);
    printf("  \"toeplitz_pa_4096_to_2048\": {\"elapsed_us\": %.2f, \"throughput_mbps\": %.2f},\n",
           pa_us, pa_mbps);

    free(alice); free(bob0); free(bob);
}

int main(void) {
    int diff_ok = verify_all_horner_differential();
    printf("{\n");
    printf("  \"differential_m61_4way_8way_and_m127_aad_verified\": %s,\n", diff_ok ? "true" : "false");
    benchmark_postproc();
    printf("  \"elastic_opaque_v2_benchmarks\": [\n");
    benchmark_size(64, 200000);   printf(",\n");
    benchmark_size(512, 100000);  printf(",\n");
    benchmark_size(4096, 30000);  printf(",\n");
    benchmark_size(16384, 10000); printf(",\n");
    benchmark_size(65536, 4000);  printf("\n");
    printf("  ],\n");
    constant_time_welch_audit(4096, 4000, 40);
    printf("\n}\n");
    return diff_ok ? 0 : 1;
}
