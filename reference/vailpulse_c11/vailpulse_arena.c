/*
 * vailpulse_arena.c — Self-Contained ISO C11 Reference Benchmark (`0` malloc/free calls)
 * ======================================================================================
 * Reproduces the freestanding-style ISO C11 empirical measurements for Note 0006 (VAILPULSE):
 *   1. True compile-time `64 B`-aligned static arena (`G_STATIC_ARENA`, `0` heap allocations
 *      at startup or runtime) STE ternary QAT step across the exact 3-layer 1,044,480-trit
 *      architecture (`4080 -> 240 -> 204 -> 80`: `979,200 + 48,960 + 16,320 = 1,044,480`
 *      ternary parameters, batch B = 24, 32 timed steps).
 *   2. Symmetric bit-level framing & wire-efficiency benchmark across 2,000 messages (`seq_id` +
 *      payload + 16-bit CRC-16-CCITT, identical 2.5% channel corruption schedule across 64-frame batches):
 *        - Unresynchronized length-header stream (`8`-bit length + `48`-bit CRC frame = `55.98` bits/frame,
 *          sequential parser without resync marker: `57.40%` delivery, `22` batch desync resets).
 *        - 1-bit sliding `0x7E` + length-header + CRC-16 baseline (`63.98` bits/frame, advancing `sp += 1u`
 *          on any CRC/length mismatch so no valid subsequent frame is ever skipped: `97.60%` delivery).
 *        - Headerless Mersenne `1 : 3 : 7` pulse-gap stream (`7`-zero inter-frame delimiter strictly
 *          forbidden inside valid payloads; achieves the same `97.60%` single-frame fault isolation without a
 *          length header, at an explicit `2.42x` baseband pulse-slot expansion [`154.68` slots/frame]).
 *   3. Single-wire serial line antipodal `(d + 5) mod 10` thermometer digit coding (`0.80` vs
 *      `3.30` intra-character serial bit transitions/digit = `75.76%` reduction).
 *   4. Fuel-bounded recursive Adaptive Computation Time (`K_god <= 20`) early-exit loop.
 *
 * Build & Run (Linux / macOS / Windows MinGW or Clang):
 *   cc -std=c11 -O3 -Wall -Wextra -Werror reference/vailpulse_c11/vailpulse_arena.c -lm -o vailpulse_arena && ./vailpulse_arena
 * Build & Run (Windows MSVC):
 *   cl /O2 /std:c11 reference\vailpulse_c11\vailpulse_arena.c && vailpulse_arena.exe
 */

#if defined(_WIN32)
#define _CRT_SECURE_NO_WARNINGS
#include <windows.h>
#define VP_RESTRICT __restrict
#else
#define _POSIX_C_SOURCE 200809L
#include <time.h>
#define VP_RESTRICT restrict
#endif

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* Exact 3-layer 1,044,480-parameter ternary network matching Notes 0002, 0005 & 0006:
 *   W1: 240 x 4080 =   979,200
 *   W2: 204 x  240 =    48,960
 *   W3:  80 x  204 =    16,320
 *   Total          = 1,044,480 ternary weights (208,896 packed bytes + 64 B header = 208,960 B) */
#define D_IN          4080
#define D_H1          240
#define D_H2          204
#define D_OUT         80
#define N_W1          (D_H1 * D_IN)
#define N_W2          (D_H2 * D_H1)
#define N_W3          (D_OUT * D_H2)
#define N_PARAMS      (N_W1 + N_W2 + N_W3) /* 1,044,480 ternary parameters */
#define SHARD_SAMPLES 96
#define BATCH_SIZE    24
#define MAX_GOD_DEPTH 20
#define MAX_BITBUF    524288

/* Static 64-byte cache-line-aligned zero-malloc arena (0 heap allocations anywhere in binary) */
#define ARENA_BYTES   (N_PARAMS * sizeof(float) * 2u + N_PARAMS + \
                       SHARD_SAMPLES * D_IN * sizeof(float) + SHARD_SAMPLES * sizeof(int32_t) + 4096u)

#if defined(_MSC_VER)
static __declspec(align(64)) uint8_t G_STATIC_ARENA[ARENA_BYTES];
#else
static _Alignas(64) uint8_t G_STATIC_ARENA[ARENA_BYTES];
#endif

static uint8_t G_STREAM_MERSENNE[MAX_BITBUF];
static uint8_t G_STREAM_SYNC7E[MAX_BITBUF];
static uint8_t G_STREAM_RAWLEN[MAX_BITBUF];

/* 64-byte cache-line-aligned C11 binary wire header (16 B header + 48 B valence block = 64 B) */
typedef struct {
    uint32_t magic_tag;
    uint32_t epoch_step;
    uint16_t payload_bytes; /* <= 1,232 B UDP payload => <= 1,280 B IPv6 minimum MTU (zero fragmentation) */
    uint8_t  hybrid_mode;   /* 0 = Vail 1/5/9-bit pulse stream, 1 = Pack5 1.60 b/w block */
    uint8_t  act_depth;     /* 1..20 */
    uint32_t crc32_guard;
    uint8_t  valence_block[48];
} VailPulseCacheLineFrame64;

static uint64_t monotonic_us(void) {
#if defined(_WIN32)
    static LARGE_INTEGER freq = {0};
    LARGE_INTEGER cnt;
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (uint64_t)((cnt.QuadPart * 1000000ULL) / (uint64_t)freq.QuadPart);
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000ULL + (uint64_t)(ts.tv_nsec / 1000ULL);
#endif
}

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint16_t crc16_ccitt(const uint8_t *bytes, size_t len) {
    uint16_t crc = 0xFFFFu;
    for (size_t i = 0; i < len; ++i) {
        crc ^= (uint16_t)((uint16_t)bytes[i] << 8);
        for (int b = 0; b < 8; ++b) {
            crc = (crc & 0x8000u) ? (uint16_t)((crc << 1) ^ 0x1021u) : (uint16_t)(crc << 1);
        }
    }
    return crc;
}

static void build_msg_packet6(uint16_t seq_id, uint16_t payload_word, uint8_t out6[6]) {
    out6[0] = (uint8_t)(seq_id & 0xFFu);
    out6[1] = (uint8_t)(seq_id >> 8);
    out6[2] = (uint8_t)(payload_word & 0xFFu);
    out6[3] = (uint8_t)(payload_word >> 8);
    uint16_t crc = crc16_ccitt(out6, 4u);
    out6[4] = (uint8_t)(crc & 0xFFu);
    out6[5] = (uint8_t)(crc >> 8);
}

/* Encodes a 48-bit (6-byte) packet (`seq_id || payload || crc16`) as `1` (dit) / `111` (dah) pulses
 * separated by `0` intra-byte and `000` inter-byte gaps; max internal zero run is 3 (< 7). */
static size_t encode_mersenne_packet48(const uint8_t pkt6[6], uint8_t *dst, size_t pos) {
    for (int i = 0; i < 48; ++i) {
        if (i > 0) {
            int gap = ((i & 7) == 0) ? 3 : 1;
            for (int g = 0; g < gap; ++g) dst[pos++] = 0u;
        }
        uint8_t bit = (uint8_t)((pkt6[i >> 3] >> (i & 7)) & 1u);
        int ones = bit ? 3 : 1;
        for (int p = 0; p < ones; ++p) dst[pos++] = 1u;
    }
    return pos;
}

static int decode_mersenne_packet48(const uint8_t *buf, size_t start, size_t end, uint16_t *out_seq, uint16_t *out_pay) {
    uint8_t pkt6[6] = {0, 0, 0, 0, 0, 0};
    int bit_idx = 0;
    size_t i = start;
    while (i < end && buf[i] == 0u) i++;
    while (i < end) {
        size_t ones = 0u;
        while (i < end && buf[i] == 1u) { ones++; i++; }
        if (bit_idx >= 48) return 0;
        if (ones == 3u) {
            pkt6[bit_idx >> 3] |= (uint8_t)(1u << (bit_idx & 7));
        } else if (ones != 1u) {
            return 0;
        }
        bit_idx++;
        size_t zeros = 0u;
        while (i < end && buf[i] == 0u) { zeros++; i++; }
        if (i < end && zeros != 1u && zeros != 3u) return 0;
    }
    if (bit_idx != 48) return 0;
    uint16_t got_crc = (uint16_t)pkt6[4] | ((uint16_t)pkt6[5] << 8);
    if (got_crc != crc16_ccitt(pkt6, 4u)) return 0;
    *out_seq = (uint16_t)pkt6[0] | ((uint16_t)pkt6[1] << 8);
    *out_pay = (uint16_t)pkt6[2] | ((uint16_t)pkt6[3] << 8);
    return 1;
}

static void push_byte_bits(uint8_t b, uint8_t *dst, size_t *pos) {
    for (int k = 0; k < 8; ++k) dst[(*pos)++] = (uint8_t)((b >> k) & 1u);
}

static uint8_t read_byte_bits(const uint8_t *src, size_t pos) {
    uint8_t v = 0u;
    for (int k = 0; k < 8; ++k) v |= (uint8_t)(src[pos + (size_t)k] << k);
    return v;
}

typedef struct {
    int    raw_len_ok;
    int    raw_len_resets;
    int    sliding_7e_ok;
    int    mersenne_137_ok;
    double raw_len_bits_per_frame;
    double sliding_7e_bits_per_frame;
    double mersenne_slots_per_frame;
} FramingBenchReport;

/* Fair symmetric framing & wire-cost benchmark across 2,000 messages (2.5% identical corruption schedule):
 *   1) `G_STREAM_RAWLEN`   : 8-bit length + 48-bit CRC-16 packet (55.98 bits/frame), sequential parser without resync marker.
 *   2) `G_STREAM_SYNC7E`   : `0x7E` + 8-bit length + 48-bit CRC-16 packet (63.98 bits/frame), 1-bit sliding resync (`sp += 1u`).
 *   3) `G_STREAM_MERSENNE` : Headerless Mersenne `1:3:7` OOK pulse-gap stream (154.68 pulse-slots/frame = 2.42x vs 63.98 bits). */
static void benchmark_framing_modes(FramingBenchReport *rep) {
    uint64_t rng = 4913ULL;
    int raw_ok = 0, raw_resets = 0, sync7e_ok = 0, mersenne_ok = 0;
    size_t tot_raw_bits = 0u, tot_7e_bits = 0u, tot_m_slots = 0u;
    uint16_t exp_payload[64];

    for (int b0 = 0; b0 < 2000; b0 += 64) {
        int lim = (2000 - b0 < 64) ? (2000 - b0) : 64;
        size_t m_len = 0u, s_len = 0u, r_len = 0u;

        for (int m = 0; m < lim; ++m) {
            uint16_t seq = (uint16_t)(b0 + m);
            /* Unbiased deterministic telemetry payload (no forced 0x7E byte) */
            uint16_t pay = (uint16_t)(seq * 251u + 0x3Du);
            exp_payload[m] = pay;
            uint8_t pkt6[6];
            build_msg_packet6(seq, pay, pkt6);

            int corrupt = ((splitmix64(&rng) % 10000ULL) < 250ULL); /* identical 2.5% schedule */

            /* Stream A: Headerless Mersenne 1:3:7 stream + 7-zero inter-frame delimiter */
            size_t m_start = m_len;
            m_len = encode_mersenne_packet48(pkt6, G_STREAM_MERSENNE, m_len);
            if (corrupt && m_len > m_start + 8u) {
                G_STREAM_MERSENNE[m_start + 2u] ^= 1u;
                G_STREAM_MERSENNE[m_start + 5u] ^= 1u;
                m_len -= 1u; /* 1-bit clock slip inside corrupted frame */
            }
            for (int z = 0; z < 7; ++z) G_STREAM_MERSENNE[m_len++] = 0u;

            /* Stream B: `0x7E` sync flag + `uint8_t` bit-length (48) + 48-bit CRC-protected payload */
            size_t s_start = s_len;
            push_byte_bits(0x7Eu, G_STREAM_SYNC7E, &s_len);
            push_byte_bits(48u, G_STREAM_SYNC7E, &s_len);
            for (int bi = 0; bi < 6; ++bi) push_byte_bits(pkt6[bi], G_STREAM_SYNC7E, &s_len);
            if (corrupt && s_len > s_start + 16u) {
                G_STREAM_SYNC7E[s_start + 9u] ^= 1u;
                G_STREAM_SYNC7E[s_start + 14u] ^= 1u;
                s_len -= 1u;
            }

            /* Stream C: Unresynchronized `uint8_t` bit-length (48) + 48-bit CRC-protected payload */
            size_t r_start = r_len;
            push_byte_bits(48u, G_STREAM_RAWLEN, &r_len);
            for (int bi = 0; bi < 6; ++bi) push_byte_bits(pkt6[bi], G_STREAM_RAWLEN, &r_len);
            if (corrupt && r_len > r_start + 8u) {
                G_STREAM_RAWLEN[r_start + 1u] ^= 1u;
                G_STREAM_RAWLEN[r_start + 6u] ^= 1u;
                r_len -= 1u;
            }
        }
        tot_m_slots += m_len;
        tot_7e_bits += s_len;
        tot_raw_bits += r_len;

        /* Receiver A: Mersenne 1:3:7 parser scanning for `>= 7` consecutive zero slots */
        int seen_m[64] = {0};
        size_t seg_start = 0u, zrun = 0u;
        for (size_t i = 0; i <= m_len; ++i) {
            uint8_t bit = (i < m_len) ? G_STREAM_MERSENNE[i] : 1u;
            if (bit == 0u) {
                zrun++;
            } else {
                if (zrun >= 7u) {
                    size_t seg_end = i - zrun;
                    uint16_t dec_seq = 0u, dec_pay = 0u;
                    if (seg_end > seg_start && decode_mersenne_packet48(G_STREAM_MERSENNE, seg_start, seg_end, &dec_seq, &dec_pay)) {
                        int idx = (int)dec_seq - b0;
                        if (idx >= 0 && idx < lim && !seen_m[idx] && exp_payload[idx] == dec_pay) {
                            seen_m[idx] = 1;
                            mersenne_ok++;
                        }
                    }
                    seg_start = i;
                }
                zrun = 0u;
            }
        }

        /* Receiver B: True 1-bit sliding `0x7E` + length-byte + CRC-16-CCITT parser (`sp += 1u` on mismatch) */
        int seen_s[64] = {0};
        size_t sp = 0u;
        while (sp + 16u <= s_len) {
            if (read_byte_bits(G_STREAM_SYNC7E, sp) != 0x7Eu) {
                sp += 1u;
                continue;
            }
            size_t flen = (size_t)read_byte_bits(G_STREAM_SYNC7E, sp + 8u);
            if (flen == 48u && sp + 16u + flen <= s_len) {
                uint8_t cand6[6];
                for (int bi = 0; bi < 6; ++bi) cand6[bi] = read_byte_bits(G_STREAM_SYNC7E, sp + 16u + (size_t)(bi * 8));
                uint16_t got_crc = (uint16_t)cand6[4] | ((uint16_t)cand6[5] << 8);
                if (got_crc == crc16_ccitt(cand6, 4u)) {
                    uint16_t dec_seq = (uint16_t)cand6[0] | ((uint16_t)cand6[1] << 8);
                    uint16_t dec_pay = (uint16_t)cand6[2] | ((uint16_t)cand6[3] << 8);
                    int idx = (int)dec_seq - b0;
                    if (idx >= 0 && idx < lim && !seen_s[idx] && exp_payload[idx] == dec_pay) {
                        seen_s[idx] = 1;
                        sync7e_ok++;
                    }
                    sp += 16u + flen;
                    continue;
                }
            }
            /* Advance strictly 1 bit on CRC or length failure so no subsequent 0x7E frame is skipped */
            sp += 1u;
        }

        /* Receiver C: Sequential length-header parser without sync marker (aborts batch on desync) */
        int seen_r[64] = {0};
        size_t rp = 0u;
        int batch_aborted = 0;
        while (rp + 8u <= r_len) {
            size_t flen = (size_t)read_byte_bits(G_STREAM_RAWLEN, rp);
            if (flen != 48u || rp + 8u + flen > r_len) {
                batch_aborted = 1;
                break;
            }
            uint8_t cand6[6];
            for (int bi = 0; bi < 6; ++bi) cand6[bi] = read_byte_bits(G_STREAM_RAWLEN, rp + 8u + (size_t)(bi * 8));
            uint16_t got_crc = (uint16_t)cand6[4] | ((uint16_t)cand6[5] << 8);
            if (got_crc != crc16_ccitt(cand6, 4u)) {
                batch_aborted = 1;
                break;
            }
            uint16_t dec_seq = (uint16_t)cand6[0] | ((uint16_t)cand6[1] << 8);
            uint16_t dec_pay = (uint16_t)cand6[2] | ((uint16_t)cand6[3] << 8);
            int idx = (int)dec_seq - b0;
            if (idx >= 0 && idx < lim && !seen_r[idx] && exp_payload[idx] == dec_pay) {
                seen_r[idx] = 1;
                raw_ok++;
            }
            rp += 8u + flen;
        }
        if (batch_aborted) raw_resets++;
    }
    rep->raw_len_ok = raw_ok;
    rep->raw_len_resets = raw_resets;
    rep->sliding_7e_ok = sync7e_ok;
    rep->mersenne_137_ok = mersenne_ok;
    rep->raw_len_bits_per_frame = (double)tot_raw_bits / 2000.0;
    rep->sliding_7e_bits_per_frame = (double)tot_7e_bits / 2000.0;
    rep->mersenne_slots_per_frame = (double)tot_m_slots / 2000.0;
}

static void quantize_ternary_layer(const float * VP_RESTRICT w_lat, int8_t * VP_RESTRICT w_trit, size_t n) {
    double s = 0.0;
    for (size_t i = 0; i < n; ++i) s += fabs((double)w_lat[i]);
    float thr = (float)(0.42 * (s / (double)n));
    for (size_t i = 0; i < n; ++i) {
        float v = w_lat[i];
        w_trit[i] = (v > thr) ? 1 : ((v < -thr) ? -1 : 0);
    }
}

static void run_qat_arena_step(
    const float * VP_RESTRICT w_lat,
    int8_t * VP_RESTRICT w_trit,
    float * VP_RESTRICT grad,
    const float * VP_RESTRICT shard_x,
    const int32_t * VP_RESTRICT shard_y,
    int step_idx
) {
    quantize_ternary_layer(w_lat, w_trit, N_W1);
    quantize_ternary_layer(w_lat + N_W1, w_trit + N_W1, N_W2);
    quantize_ternary_layer(w_lat + N_W1 + N_W2, w_trit + N_W1 + N_W2, N_W3);
    memset(grad, 0, N_PARAMS * sizeof(float));

    const int8_t * VP_RESTRICT w1 = w_trit;
    const int8_t * VP_RESTRICT w2 = w_trit + N_W1;
    const int8_t * VP_RESTRICT w3 = w_trit + N_W1 + N_W2;
    float * VP_RESTRICT gw1 = grad;
    float * VP_RESTRICT gw2 = grad + N_W1;
    float * VP_RESTRICT gw3 = grad + N_W1 + N_W2;

    int start_s = (step_idx * BATCH_SIZE) % SHARD_SAMPLES;
    const float inv_b = 1.0f / (float)BATCH_SIZE;
    const float scale1 = 1.0f / 64.0f;
    const float scale2 = 1.0f / 16.0f;

    for (int b = 0; b < BATCH_SIZE; ++b) {
        int s = (start_s + b) % SHARD_SAMPLES;
        const float * VP_RESTRICT x = shard_x + (size_t)s * D_IN;
        float h1[D_H1];
        for (int i = 0; i < D_H1; ++i) {
            const int8_t * VP_RESTRICT r1 = w1 + (size_t)i * D_IN;
            float acc = 0.0f;
            for (int j = 0; j < D_IN; ++j) acc += (float)r1[j] * x[j];
            h1[i] = (acc > 0.0f) ? (acc * scale1) : 0.0f;
        }
        float h2[D_H2];
        for (int i = 0; i < D_H2; ++i) {
            const int8_t * VP_RESTRICT r2 = w2 + (size_t)i * D_H1;
            float acc = 0.0f;
            for (int j = 0; j < D_H1; ++j) acc += (float)r2[j] * h1[j];
            h2[i] = (acc > 0.0f) ? (acc * scale2) : 0.0f;
        }
        float logits[D_OUT];
        float max_l = -1e30f;
        for (int c = 0; c < D_OUT; ++c) {
            const int8_t * VP_RESTRICT r3 = w3 + (size_t)c * D_H2;
            float z = 0.0f;
            for (int i = 0; i < D_H2; ++i) z += (float)r3[i] * h2[i];
            logits[c] = z;
            if (z > max_l) max_l = z;
        }
        float probs[D_OUT], sum_e = 0.0f;
        for (int c = 0; c < D_OUT; ++c) {
            probs[c] = expf(logits[c] - max_l);
            sum_e += probs[c];
        }
        float dh2[D_H2];
        memset(dh2, 0, sizeof(dh2));
        int gold = shard_y[s];
        for (int c = 0; c < D_OUT; ++c) {
            float dz = ((probs[c] / sum_e) - ((c == gold) ? 1.0f : 0.0f)) * inv_b;
            float * VP_RESTRICT gw3_r = gw3 + (size_t)c * D_H2;
            const int8_t * VP_RESTRICT r3 = w3 + (size_t)c * D_H2;
            for (int i = 0; i < D_H2; ++i) {
                gw3_r[i] += dz * h2[i];
                dh2[i] += dz * (float)r3[i];
            }
        }
        float dh1[D_H1];
        memset(dh1, 0, sizeof(dh1));
        for (int i = 0; i < D_H2; ++i) {
            if (h2[i] <= 0.0f) continue;
            float dpre2 = dh2[i] * scale2;
            float * VP_RESTRICT gw2_r = gw2 + (size_t)i * D_H1;
            const int8_t * VP_RESTRICT r2 = w2 + (size_t)i * D_H1;
            for (int j = 0; j < D_H1; ++j) {
                gw2_r[j] += dpre2 * h1[j];
                dh1[j] += dpre2 * (float)r2[j];
            }
        }
        for (int i = 0; i < D_H1; ++i) {
            if (h1[i] <= 0.0f) continue;
            float dpre1 = dh1[i] * scale1;
            float * VP_RESTRICT gw1_r = gw1 + (size_t)i * D_IN;
            for (int j = 0; j < D_IN; ++j) gw1_r[j] += dpre1 * x[j];
        }
    }
}

static uint32_t run_act_loop_recursive(uint32_t extra_fuel, uint32_t score, uint32_t tau) {
    if (extra_fuel == 0 || score < tau) return 1u;
    uint32_t next_score = score / 2u;
    return 1u + run_act_loop_recursive(extra_fuel - 1u, next_score, tau);
}

int main(void) {
    if (sizeof(VailPulseCacheLineFrame64) != 64u || ((uintptr_t)G_STATIC_ARENA & 63u) != 0u || N_PARAMS != 1044480) {
        fprintf(stderr, "Cache-line alignment or 1,044,480 parameter invariant failed!\n");
        return 1;
    }

    /* 1. Fair bit-level framing & wire-cost comparison (unresynced len vs 1-bit sliding 0x7E vs Mersenne 1:3:7) */
    FramingBenchReport fb = {0, 0, 0, 0, 0.0, 0.0, 0.0};
    benchmark_framing_modes(&fb);

    /* 2. Single-wire serial line thermometer transitions (0..9): 8 vs 33 in 8-bit ASCII (-75.76%) */
    static const char *DIG5[10] = {
        "-----", ".----", "..---", "...--", "....-",
        ".....", "-....", "--...", "---..", "----."
    };
    int ascii_tr = 0, morse_tr = 0;
    for (int d = 0; d < 10; ++d) {
        unsigned char ch = (unsigned char)('0' + d);
        for (int b = 0; b < 7; ++b) {
            if (((ch >> b) & 1u) != ((ch >> (b + 1)) & 1u)) ascii_tr++;
        }
        for (int k = 0; k < 4; ++k) {
            if (DIG5[d][k] != DIG5[d][k + 1]) morse_tr++;
        }
    }

    /* 3. Recursive ACT bound check (1 <= passes <= 20) */
    uint32_t easy_passes = run_act_loop_recursive(MAX_GOD_DEPTH - 1u, 3u, 10u);
    uint32_t deep_passes = run_act_loop_recursive(MAX_GOD_DEPTH - 1u, 1000000000u, 1u);
    if (easy_passes != 1u || deep_passes > MAX_GOD_DEPTH) return 2;

    /* 4. Static 64-byte-aligned Zero-Malloc Arena STE Ternary QAT step benchmark (1,044,480 trits) */
    memset(G_STATIC_ARENA, 0, sizeof(G_STATIC_ARENA));
    float *w_lat = (float *)(void *)G_STATIC_ARENA;
    float *grad = w_lat + N_PARAMS;
    float *shard_x = grad + N_PARAMS;
    int32_t *shard_y = (int32_t *)(void *)(shard_x + SHARD_SAMPLES * D_IN);
    int8_t *w_trit = (int8_t *)(void *)(shard_y + SHARD_SAMPLES);

    uint64_t w_rng = 0x54524954433131ULL;
    for (size_t i = 0; i < N_PARAMS; ++i) {
        float u = (float)((splitmix64(&w_rng) >> 40) & 0xFFFFFFu) / 16777216.0f;
        w_lat[i] = (u * 2.0f - 1.0f) * ((i < N_W1) ? 0.06f : 0.11f);
    }
    for (int i = 0; i < SHARD_SAMPLES * D_IN; ++i) shard_x[i] = 0.05f;
    for (int s = 0; s < SHARD_SAMPLES; ++s) shard_y[s] = s % D_OUT;

    run_qat_arena_step(w_lat, w_trit, grad, shard_x, shard_y, 0); /* warmup */
    uint64_t t0 = monotonic_us();
    for (int step = 0; step < 32; ++step) {
        run_qat_arena_step(w_lat, w_trit, grad, shard_x, shard_y, step);
    }
    uint64_t elapsed_us = monotonic_us() - t0;
    volatile float sink = grad[0];
    (void)sink;

    printf("{\"c11_frame_bytes\":%zu,\"zero_malloc\":true,\"params\":%d,\"steps\":32,\"total_us\":%llu,\"us_per_step\":%.2f,"
           "\"raw_len_no_resync_delivery_pct\":%.2f,\"raw_len_batch_resets\":%d,\"raw_len_bits_per_frame\":%.2f,"
           "\"sliding_0x7e_crc16_delivery_pct\":%.2f,\"sliding_0x7e_bits_per_frame\":%.2f,"
           "\"mersenne_137_crc16_delivery_pct\":%.2f,\"mersenne_137_slots_per_frame\":%.2f,"
           "\"mersenne_vs_0x7e_wire_cost_x\":%.2f,"
           "\"serial_thermometer_reduction_pct\":%.2f,\"act_easy_passes\":%u,\"act_max_passes\":%u}\n",
           sizeof(VailPulseCacheLineFrame64), N_PARAMS,
           (unsigned long long)elapsed_us, (double)elapsed_us / 32.0,
           100.0 * (double)fb.raw_len_ok / 2000.0, fb.raw_len_resets, fb.raw_len_bits_per_frame,
           100.0 * (double)fb.sliding_7e_ok / 2000.0, fb.sliding_7e_bits_per_frame,
           100.0 * (double)fb.mersenne_137_ok / 2000.0, fb.mersenne_slots_per_frame,
           fb.mersenne_slots_per_frame / fb.sliding_7e_bits_per_frame,
           100.0 * (double)(ascii_tr - morse_tr) / (double)ascii_tr,
           easy_passes, deep_passes);
    return 0;
}
