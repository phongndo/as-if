// Cubic coefficients from math/exp2f_data.c, Arm optimized-routines v23.01.
// Copyright (c) 2017-2018, Arm Limited. See LICENSE-MIT.
// SPDX-License-Identifier: MIT
//
// Exercise every subset of five multiply-add contractions. A set bit
// requests two roundings. Compare all results directly with scalar expf.
// Each mask has exactly one bit for the residual, not a per-input choice.
#include "expf_x86.h"
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline __attribute__((always_inline)) __m256i model(__m256 raw,
                                                           unsigned mask) {
  __m512d v = as_if_expf_reduce8(raw);
  __m512d shift = _mm512_set1_pd(0x1.8p52);
  __m512d inv = _mm512_set1_pd(0x1.71547652b82fep5);
  __m512d k = mask & 1 ? v * inv + shift : _mm512_fmadd_pd(v, inv, shift);
  __m512d r =
      mask & 2 ? v * inv - (k - shift) : _mm512_fmsub_pd(v, inv, k - shift);
  __m512d c3 = _mm512_set1_pd(0x1.c6af84b912394p-20);
  __m512d c2 = _mm512_set1_pd(0x1.ebfce50fac4f3p-13);
  __m512d c1 = _mm512_set1_pd(0x1.62e42ff0c52d6p-6);
  __m512d c0 = _mm512_set1_pd(1);
  __m512d a = mask & 4 ? c3 * r + c2 : _mm512_fmadd_pd(c3, r, c2);
  __m512d b = mask & 8 ? c1 * r + c0 : _mm512_fmadd_pd(c1, r, c0);
  __m512d p = mask & 16 ? a * (r * r) + b : _mm512_fmadd_pd(a, r * r, b);
  __m512d y = p * as_if_expf_scale8(k, 5, as_if_expf_t32);
  return _mm256_castps_si256(as_if_expf_finish8(raw, y));
}

static int environment(void) {
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

static uint64_t bound(const char *s) {
  if (!*s || strlen(s) > 9 || strspn(s, "0123456789abcdef") != strlen(s))
    exit(2);
  return strtoull(s, NULL, 16);
}

static int observe(unsigned w, uint32_t base, __m256i host, __m256i y,
                   uint32_t *seen) {
  uint32_t a[8], b[8];
  memcpy(a, &host, sizeof a);
  memcpy(b, &y, sizeof b);
  for (unsigned j = 0; j < 8; ++j) {
    if (!(w >> j & 1))
      continue;
    uint32_t u = base + j;
    if (u == 0x4202422f && a[j] == 0x56fc9f1c && b[j] == 0x56fc9f1b)
      *seen |= 1;
    else if (u == 0xc27c65d9 && a[j] == 0x11fa2993 && b[j] == 0x11fa2992)
      *seen |= 2;
    else {
      fprintf(stderr, "unexpected input %08x host %08x alternate %08x\n", u,
              a[j], b[j]);
      return 1;
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 3 || !environment())
    return 2;
  uint64_t lo = bound(argv[1]), hi = bound(argv[2]);
  if (lo >= hi || hi > UINT64_C(0x100000000) || (lo | hi) % 8)
    return 2;
  uint64_t count = 0;
  uint32_t seen[32] = {0};
  for (uint64_t i = lo; i < hi; i += 8) {
    uint32_t in[8];
    float refs[8];
    for (unsigned j = 0; j < 8; ++j) {
      in[j] = i + j;
      float x;
      memcpy(&x, in + j, sizeof x);
      refs[j] = expf(x);
    }
    __m256 v;
    __m256i host;
    memcpy(&v, in, sizeof v);
    memcpy(&host, refs, sizeof host);
// Spell out constant masks. Clang does not fully unroll the early exits.
#define RUN(mask)                                                              \
  {                                                                            \
    __m256i y = model(v, mask);                                                \
    unsigned w = _mm256_cmpneq_epi32_mask(y, host);                            \
    if (__builtin_expect(w != 0, 0) && observe(w, i, host, y, seen + (mask)))  \
      return 1;                                                                \
  }
#define FOUR(a) RUN(a) RUN(a + 1) RUN(a + 2) RUN(a + 3)
    FOUR(0)
    FOUR(4) FOUR(8) FOUR(12) FOUR(16) FOUR(20) FOUR(24) FOUR(28)
#undef FOUR
#undef RUN
        count += 8;
  }
  uint32_t direct = (lo <= 0x4202422f && 0x4202422f < hi) +
                    2 * (lo <= 0xc27c65d9 && 0xc27c65d9 < hi);
  printf("%" PRIx64 " %" PRIx64 " %" PRIu64, lo, hi, count);
  for (unsigned i = 0; i < 32; ++i) {
    if (seen[i] != ((i & 2) ? direct : 0))
      return 1;
    printf(" %u", seen[i]);
  }
  puts("");
  return !environment() || fflush(stdout) || ferror(stdout);
}
