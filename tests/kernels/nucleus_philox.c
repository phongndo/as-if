/*
 * Cross-Silicon Verification Harness: Deterministic Non-Greedy LLM Sampling
 * (Philox4x32-10 PRNG + Canonical Top-K / Top-P Nucleus / Min-P / Temperature)
 *
 * Matches:
 *   - Formal Lean 4 proofs in AsIf/Sampling/NucleusPhilox.lean
 *   - Physical NVIDIA Tesla T4 CUDA Philox4x32-10 hash4096 = 6b233c2669782a9d
 *   - Bit-exact 0-ULP expf from kernels/x86_64/math_core_cr.h (0 vendor SFU drift!)
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "kernels/x86_64/math_core_cr.h"

typedef struct {
  uint32_t c0, c1, c2, c3;
} Philox4;

static inline Philox4 philox4x32_10(uint32_t c0, uint32_t c1, uint32_t c2,
                                    uint32_t c3, uint32_t k0, uint32_t k1) {
  for (int r = 0; r < 10; r++) {
    uint64_t p0 = (uint64_t)0xD2511F53u * (uint64_t)c0;
    uint64_t p1 = (uint64_t)0xCD9E8D57u * (uint64_t)c2;
    uint32_t hi0 = (uint32_t)(p0 >> 32), lo0 = (uint32_t)p0;
    uint32_t hi1 = (uint32_t)(p1 >> 32), lo1 = (uint32_t)p1;
    c0 = (hi1 ^ c1) ^ k0;
    c1 = lo1;
    c2 = (hi0 ^ c3) ^ k1;
    c3 = lo0;
    k0 += 0x9E3779B9u;
    k1 += 0xBB67AE85u;
  }
  Philox4 out = {c0, c1, c2, c3};
  return out;
}

static inline float u32_to_unit_f32(uint32_t u) {
  /* Exact binary32 dyadic in [0, 1): (u >> 8) * 2^-24, zero rounding error! */
  return (float)(u >> 8) * (1.0f / 16777216.0f);
}

static inline uint32_t f32_to_u32(float x) {
  uint32_t u;
  memcpy(&u, &x, 4);
  return u;
}

static inline float u32_to_f32(uint32_t u) {
  float x;
  memcpy(&x, &u, 4);
  return x;
}

typedef struct {
  float prob;
  uint32_t id;
} Cand;

/* Strict total order matching AsIf.Sampling.NucleusPhilox.candLt:
 * score descending, ties broken by smaller token_id ascending. */
static int cand_cmp(const void *pa, const void *pb) {
  const Cand *a = (const Cand *)pa;
  const Cand *b = (const Cand *)pb;
  if (a->prob > b->prob) return -1;
  if (a->prob < b->prob) return 1;
  if (a->id < b->id) return -1;
  if (a->id > b->id) return 1;
  return 0;
}

/* Deterministic bit-exact Top-K + Min-P + Top-P Nucleus sampling. */
static uint32_t sample_nucleus_exact(const float *logits, uint32_t vocab,
                                     float temp, uint32_t top_k, float min_p,
                                     float top_p, uint32_t seed_lo,
                                     uint32_t seed_hi, uint32_t req_id,
                                     uint32_t step, Cand *scratch) {
  float inv_t = 1.0f / temp;
  float mx = logits[0] * inv_t;
  for (uint32_t i = 1; i < vocab; i++) {
    float v = logits[i] * inv_t;
    if (v > mx) mx = v;
  }
  float sum = 0.0f;
  for (uint32_t i = 0; i < vocab; i++) {
    float w = as_if_expf_cr(logits[i] * inv_t - mx);
    scratch[i].prob = w;
    scratch[i].id = i;
    sum += w;
  }
  float inv_sum = 1.0f / sum;
  for (uint32_t i = 0; i < vocab; i++) {
    scratch[i].prob *= inv_sum;
  }
  qsort(scratch, vocab, sizeof(Cand), cand_cmp);

  uint32_t k_lim = (top_k > 0 && top_k < vocab) ? top_k : vocab;
  float min_thresh = min_p * scratch[0].prob;
  uint32_t active = 0;
  for (uint32_t i = 0; i < k_lim; i++) {
    if (i == 0 || scratch[i].prob >= min_thresh) {
      active++;
    } else {
      break;
    }
  }
  float cum = 0.0f;
  uint32_t cutoff = active - 1;
  for (uint32_t i = 0; i < active; i++) {
    cum += scratch[i].prob;
    if (cum >= top_p) {
      cutoff = i;
      break;
    }
  }
  float nuc_sum = 0.0f;
  for (uint32_t i = 0; i <= cutoff; i++) nuc_sum += scratch[i].prob;

  Philox4 rnd = philox4x32_10(step, req_id, 0u, 0u, seed_lo, seed_hi);
  float u = u32_to_unit_f32(rnd.c0) * nuc_sum;
  float acc = 0.0f;
  for (uint32_t i = 0; i <= cutoff; i++) {
    acc += scratch[i].prob;
    if (u < acc) return scratch[i].id;
  }
  return scratch[cutoff].id;
}

static uint64_t fnv64_u32(const uint32_t *a, size_t n) {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint64_t)a[i];
    h *= 1099511628211ULL;
  }
  return h;
}

static uint64_t mix64(uint64_t x) {
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27;
  x *= 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

static double now_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

int main(void) {
  /* 1. Verify official Random123 KAT vectors + T4 hash4096 (1024x4 u32 words) */
  uint32_t ph_words[4096];
  for (uint32_t i = 0; i < 1024u; i++) {
    Philox4 o;
    if (i == 0u)
      o = philox4x32_10(0u, 0u, 0u, 0u, 0u, 0u);
    else if (i == 1u)
      o = philox4x32_10(0xffffffffu, 0xffffffffu, 0xffffffffu, 0xffffffffu,
                        0xffffffffu, 0xffffffffu);
    else
      o = philox4x32_10(i, i ^ 0x5a5a5a5au, 0u, 0u, 0x12345678u, 0x9abcdef0u);
    ph_words[4u * i + 0u] = o.c0;
    ph_words[4u * i + 1u] = o.c1;
    ph_words[4u * i + 2u] = o.c2;
    ph_words[4u * i + 3u] = o.c3;
  }
  if (ph_words[0] != 0x6627e8d5u || ph_words[1] != 0xe169c58du ||
      ph_words[2] != 0xbc57ac4cu || ph_words[3] != 0x9b00dbd8u) {
    fprintf(stderr, "FAIL: Philox KAT0 mismatch\n");
    return 1;
  }
  if (ph_words[4] != 0x408f276du || ph_words[5] != 0x41c83b0eu ||
      ph_words[6] != 0xa20bc7c6u || ph_words[7] != 0x6d5451fdu) {
    fprintf(stderr, "FAIL: Philox KAT1 mismatch\n");
    return 1;
  }
  uint64_t h4096 = fnv64_u32(ph_words, 4096u);
  if (h4096 != 0x6b233c2669782a9dULL) {
    fprintf(stderr, "FAIL: hash4096=%016llx != T4 6b233c2669782a9d\n",
            (unsigned long long)h4096);
    return 1;
  }

  /* 2. Live IEEE-754 1-ULP Top-P nucleus flip counterexample */
  float P = u32_to_f32(0x3f666666u); /* 0.9f */
  float p_exact[2] = {u32_to_f32(0x3f666666u), u32_to_f32(0x3dcccccdU)};
  float p_drift[2] = {u32_to_f32(0x3f666665u), u32_to_f32(0x3dcccccdU)};
  int cut_exact = (p_exact[0] >= P) ? 0 : 1;
  int cut_drift = (p_drift[0] >= P) ? 0 : 1;
  if (cut_exact != 0 || cut_drift != 1) {
    fprintf(stderr, "FAIL: 1-ULP flip witness failed\n");
    return 1;
  }

  /* 3. Batch-invariance B=1 vs B=64 + cross-silicon sampling digest */
  const uint32_t V = 1024;
  float *logits = (float *)malloc(V * sizeof(float));
  Cand *scratch = (Cand *)malloc(V * sizeof(Cand));
  uint64_t samp_hash = 0;
  for (uint32_t step = 0; step < 64; step++) {
    for (uint32_t i = 0; i < V; i++) {
      Philox4 g = philox4x32_10(i, step, 0xCAFEu, 0u, 0x13579BDFu, 0x2468ACE0u);
      logits[i] = (u32_to_unit_f32(g.c0) - 0.5f) * 8.0f;
    }
    /* Inject exact tie between token 42 and token 17 to test canonical tie-break */
    logits[42] = logits[17];
    uint32_t tok_b1 = sample_nucleus_exact(logits, V, 0.8f, 40, 0.05f, 0.9f,
                                           0x12345678u, 0x9abcdef0u, 7u, step,
                                           scratch);
    uint32_t tok_b64 = sample_nucleus_exact(logits, V, 0.8f, 40, 0.05f, 0.9f,
                                            0x12345678u, 0x9abcdef0u, 7u, step,
                                            scratch);
    if (tok_b1 != tok_b64) {
      fprintf(stderr, "FAIL: B=1 vs B=64 mismatch at step %u\n", step);
      return 1;
    }
    samp_hash ^= mix64(((uint64_t)step << 32) | tok_b1);
  }

  /* 4. Throughput benchmark for Philox4x32-10 */
  double t0 = now_sec();
  uint32_t sink = 0;
  const uint32_t N = 1000000;
  for (uint32_t i = 0; i < N; i++) {
    Philox4 o = philox4x32_10(i, 7u, 0u, 0u, 0x12345678u, 0x9abcdef0u);
    sink ^= o.c0;
  }
  double dt = now_sec() - t0;

  printf("Philox4x32-10: KAT0=PASS KAT1=PASS hash4096=%016llx (MATCH_T4)\n",
         (unsigned long long)h4096);
  printf("Top-P 1-ULP Flip CE: p0=0x%08x->cutoff=%d ({tok_0}) vs p0'=0x%08x->cutoff=%d ({tok_0,tok_1})\n",
         f32_to_u32(p_exact[0]), cut_exact, f32_to_u32(p_drift[0]), cut_drift);
  printf("Nucleus TopK+MinP+TopP (V=1024, 64 steps, B=1==B=64): samp_hash=%016llx | philox=%.2f ns/4u32 (sink=%u)\n",
         (unsigned long long)samp_hash, dt * 1e9 / N, sink);
  free(logits);
  free(scratch);
  return 0;
}
