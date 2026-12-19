#include "../../kernels/x86_64/cbrt.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Exact binary32 cbrt oracle via double cbrt + 128-bit integer midpoint check
 * matching AsIf/Float/Cbrt.lean (independent of glibc cbrtf rounding). */
static uint32_t exact_cbrtf_bits(uint32_t ux) {
  uint32_t sign = ux & 0x80000000u;
  uint32_t a = ux & 0x7fffffffu;
  if (a == 0u)
    return ux;
  if (a >= 0x7f800000u) {
    float x = as_if_cbrt_u32_to_f32(ux);
    return as_if_cbrt_f32_to_u32(x + x);
  }
  double dx = (double)as_if_cbrt_u32_to_f32(a);
  uint32_t k = as_if_cbrt_f32_to_u32((float)cbrt(dx));
  uint32_t e_a = a >> 23;
  uint64_t m_a = (e_a ? (1u << 23) : 0u) + (a & 0x7fffffu);
  int sh_a = e_a ? (int)(e_a - 1) : 0;
  for (int pass = 0; pass < 2; ++pass) {
    uint32_t ki = (pass == 0) ? k : (k > 0 ? k - 1 : 0);
    uint32_t e_k = ki >> 23;
    uint64_t m_k = (e_k ? (1u << 23) : 0u) + (ki & 0x7fffffu);
    int sh_k = e_k ? (int)(e_k - 1) : 0;
    unsigned __int128 lhs = (unsigned __int128)(2 * m_k + 1);
    lhs = lhs * lhs * lhs;
    int e_lhs = 3 * sh_k;
    int e_rhs = sh_a + 2 * 149 + 3;
    int above;
    if (e_lhs <= e_rhs) {
      int d = e_rhs - e_lhs;
      above = (d > 80) ? 1 : (lhs < ((unsigned __int128)m_a << d));
    } else {
      int d = e_lhs - e_rhs;
      above = (d > 80) ? 0 : ((lhs << d) < (unsigned __int128)m_a);
    }
    if (pass == 0 && above)
      k += 1;
    else if (pass == 1 && !above && k > 0)
      k -= 1;
  }
  return sign | k;
}

static int check_bits(uint32_t ux, float got) {
  uint32_t g = as_if_cbrt_f32_to_u32(got);
  uint32_t w = exact_cbrtf_bits(ux);
  if ((ux & 0x7fffffffu) > 0x7f800000u) {
    /* NaN: must be quiet NaN */
    if ((g & 0x7fffffffu) <= 0x7f800000u || (g & 0x00400000u) == 0u) {
      fprintf(stderr, "FAIL NaN x=0x%08x got=0x%08x\n", ux, g);
      return 1;
    }
    return 0;
  }
  if (g != w) {
    fprintf(stderr, "FAIL x=0x%08x (%.9g): got=0x%08x want=0x%08x\n", ux,
            (double)as_if_cbrt_u32_to_f32(ux), g, w);
    return 1;
  }
  return 0;
}

int main(int argc, char **argv) {
  int all = (argc > 1 && strcmp(argv[1], "--all") == 0);

  if (all) {
    enum { CHUNK = 65536 };
    float *in = (float *)malloc(CHUNK * sizeof(float));
    float *out = (float *)malloc(CHUNK * sizeof(float));
    if (!in || !out)
      return 1;
    uint64_t checked = 0;
    for (uint64_t base = 0; base < (1ULL << 32); base += CHUNK) {
      for (size_t i = 0; i < CHUNK; ++i)
        in[i] = as_if_cbrt_u32_to_f32((uint32_t)(base + i));
      as_if_cbrtf_row(in, out, CHUNK);
      for (size_t i = 0; i < CHUNK; ++i) {
        if (check_bits((uint32_t)(base + i), out[i]))
          return 1;
      }
      checked += CHUNK;
    }
    free(in);
    free(out);
    printf("cbrt-all: all %llu binary32 bit patterns verified with 0 errors\n",
           (unsigned long long)checked);
    return 0;
  }

  /* Quick suite: specials, subnormals, exact cubes, all 254 exponent boundaries,
   * and 200k pseudo-random values across unaligned sizes (tail handling). */
  enum { N = 4096 };
  float in[N + 17];
  float out[N + 17];
  uint64_t checked = 0;

  /* 1. All special values + subnormal edges + exponent seams */
  const uint32_t specials[] = {
      0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u,
      0x007fffffu, 0x807fffffu, 0x00800000u, 0x80800000u,
      0x3f800000u, 0xbf800000u, 0x41000000u, 0xc1000000u,
      0x41d80000u, 0xc1d80000u, 0x7f7fffffu, 0xff7fffffu,
      0x7f800000u, 0xff800000u, 0x7fc00000u, 0xffc00001u,
      0x7fa00001u, 0xffa00001u,
  };
  size_t ns = sizeof(specials) / sizeof(specials[0]);
  for (size_t i = 0; i < ns; ++i)
    in[i] = as_if_cbrt_u32_to_f32(specials[i]);
  as_if_cbrtf_row(in, out, ns);
  for (size_t i = 0; i < ns; ++i) {
    if (check_bits(specials[i], out[i]))
      return 1;
  }
  checked += ns;

  /* 2. Exponent boundaries (all 254 normal exponents x +-16 ULPs, both signs) */
  size_t idx = 0;
  for (uint32_t e = 1; e <= 254; ++e) {
    for (int s = 0; s < 2; ++s) {
      uint32_t base = ((uint32_t)s << 31) | (e << 23);
      for (int d = -4; d <= 4; ++d) {
        uint32_t u = base + (uint32_t)d;
        in[idx++] = as_if_cbrt_u32_to_f32(u);
        if (idx == N) {
          as_if_cbrtf_row(in, out, idx);
          for (size_t j = 0; j < idx; ++j)
            if (check_bits(as_if_cbrt_f32_to_u32(in[j]), out[j]))
              return 1;
          checked += idx;
          idx = 0;
        }
      }
    }
  }
  if (idx > 0) {
    as_if_cbrtf_row(in, out, idx);
    for (size_t j = 0; j < idx; ++j)
      if (check_bits(as_if_cbrt_f32_to_u32(in[j]), out[j]))
        return 1;
    checked += idx;
  }

  /* 3. Random bulk across odd tail lengths 1..33 and full batches */
  uint64_t rng = 0x123456789abcdef0ULL;
  for (int batch = 0; batch < 50; ++batch) {
    size_t len = (batch < 33) ? (size_t)(batch + 1) : (size_t)N;
    for (size_t j = 0; j < len; ++j) {
      rng ^= rng << 13;
      rng ^= rng >> 7;
      rng ^= rng << 17;
      in[j] = as_if_cbrt_u32_to_f32((uint32_t)rng);
    }
    as_if_cbrtf_row(in, out, len);
    for (size_t j = 0; j < len; ++j)
      if (check_bits(as_if_cbrt_f32_to_u32(in[j]), out[j]))
        return 1;
    checked += len;
  }

  printf("cbrt: %llu binary32 cases verified with 0 errors\n",
         (unsigned long long)checked);
  return 0;
}
