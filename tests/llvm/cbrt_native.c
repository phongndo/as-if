#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef BUILD_KERNELS

int opt_f32_lt_2(float x) { return cbrtf(x) < 2.0f; }
int opt_f32_le_2(float x) { return cbrtf(x) <= 2.0f; }
int opt_f32_gt_2(float x) { return cbrtf(x) > 2.0f; }
int opt_f32_ge_2(float x) { return cbrtf(x) >= 2.0f; }
int opt_f32_eq_2(float x) { return cbrtf(x) == 2.0f; }
int opt_f32_ne_2(float x) { return cbrtf(x) != 2.0f; }
int opt_f32_lt_neg1p5(float x) { return cbrtf(x) < -1.5f; }
int opt_f32_le_neg1p5(float x) { return cbrtf(x) <= -1.5f; }
int opt_f32_gt_neg1p5(float x) { return cbrtf(x) > -1.5f; }
int opt_f32_ge_neg1p5(float x) { return cbrtf(x) >= -1.5f; }
int opt_f32_lt_0(float x) { return cbrtf(x) < 0.0f; }
int opt_f32_le_0(float x) { return cbrtf(x) <= 0.0f; }
int opt_f32_lt_sub(float x) { return cbrtf(x) < 1e-13f; }
int opt_f32_lt_huge(float x) { return cbrtf(x) < 1e20f; }
int opt_f32_lt_neghuge(float x) { return cbrtf(x) < -1e20f; }
int opt_f32_lt_posinf(float x) { return cbrtf(x) < INFINITY; }
int opt_f32_le_neginf(float x) { return cbrtf(x) <= -INFINITY; }
int opt_f32_lt_nan(float x) { return cbrtf(x) < NAN; }

int opt_f64_lt_3(double x) { return cbrt(x) < 3.0; }
int opt_f64_le_3(double x) { return cbrt(x) <= 3.0; }
int opt_f64_gt_3(double x) { return cbrt(x) > 3.0; }
int opt_f64_ge_3(double x) { return cbrt(x) >= 3.0; }
int opt_f64_lt_neg0p5(double x) { return cbrt(x) < -0.5; }
int opt_f64_le_neg0p5(double x) { return cbrt(x) <= -0.5; }
int opt_f64_lt_sub(double x) { return cbrt(x) < 1e-105; }
int opt_f64_lt_huge(double x) { return cbrt(x) < 1e120; }

#else

int opt_f32_lt_2(float);
int opt_f32_le_2(float);
int opt_f32_gt_2(float);
int opt_f32_ge_2(float);
int opt_f32_eq_2(float);
int opt_f32_ne_2(float);
int opt_f32_lt_neg1p5(float);
int opt_f32_le_neg1p5(float);
int opt_f32_gt_neg1p5(float);
int opt_f32_ge_neg1p5(float);
int opt_f32_lt_0(float);
int opt_f32_le_0(float);
int opt_f32_lt_sub(float);
int opt_f32_lt_huge(float);
int opt_f32_lt_neghuge(float);
int opt_f32_lt_posinf(float);
int opt_f32_le_neginf(float);
int opt_f32_lt_nan(float);

int opt_f64_lt_3(double);
int opt_f64_le_3(double);
int opt_f64_gt_3(double);
int opt_f64_ge_3(double);
int opt_f64_lt_neg0p5(double);
int opt_f64_le_neg0p5(double);
int opt_f64_lt_sub(double);
int opt_f64_lt_huge(double);

static float u32_to_f32(uint32_t u) {
  float f;
  memcpy(&f, &u, sizeof(f));
  return f;
}

static uint32_t f32_to_u32(float f) {
  uint32_t u;
  memcpy(&u, &f, sizeof(u));
  return u;
}

static double u64_to_f64(uint64_t u) {
  double d;
  memcpy(&d, &u, sizeof(d));
  return d;
}

static uint64_t f64_to_u64(double d) {
  uint64_t u;
  memcpy(&u, &d, sizeof(u));
  return u;
}

/* Exact binary32 cbrt midpoint oracle via double + 128-bit integer cube
 * (independent of glibc cbrtf rounding). Returns exact RN-even cbrtf(x). */
static float exact_cbrtf(float x) {
  uint32_t ux = f32_to_u32(x);
  uint32_t sign = ux & 0x80000000u;
  uint32_t a = ux & 0x7fffffffu;
  if (a == 0u || a >= 0x7f800000u)
    return x;
  double dx = (double)u32_to_f32(a);
  double r = cbrt(dx); /* binary64 cbrt is accurate to < 1e-15 (>> 24 bits) */
  float cand = (float)r;
  uint32_t k = f32_to_u32(cand);
  /* Verify k is optimal against exact midpoint8 in unsigned __int128. */
  /* Adjust by at most +-1 ULP using exact integer check on (2m+1)^3 vs 8*X*2^(2*149). */
  for (int pass = 0; pass < 2; ++pass) {
    uint32_t e_a = a >> 23;
    uint64_t m_a = (e_a ? (1u << 23) : 0u) + (a & 0x7fffffu);
    int sh_a = e_a ? (int)(e_a - 1) : 0;
    /* Compare midpoint(k) vs a, and midpoint(k-1) vs a */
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
      if (d > 80) {
        above = 1;
      } else {
        unsigned __int128 rhs = (unsigned __int128)m_a << d;
        above = (lhs < rhs);
      }
    } else {
      int d = e_lhs - e_rhs;
      if (d > 80) {
        above = 0;
      } else {
        unsigned __int128 rhs = (unsigned __int128)m_a;
        above = ((lhs << d) < rhs);
      }
    }
    if (pass == 0 && above)
      k += 1;
    else if (pass == 1 && !above && k > 0)
      k -= 1;
  }
  return u32_to_f32(sign | k);
}

static uint64_t rng = 0x55aaff0011223344ULL;
static uint64_t next_u64(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}

static void check_f32_point(float x, uint64_t *checked) {
  float cx = exact_cbrtf(x);
  struct {
    const char *name;
    int got;
    int want;
  } cases[] = {
      {"f32_lt_2", opt_f32_lt_2(x), cx < 2.0f},
      {"f32_le_2", opt_f32_le_2(x), cx <= 2.0f},
      {"f32_gt_2", opt_f32_gt_2(x), cx > 2.0f},
      {"f32_ge_2", opt_f32_ge_2(x), cx >= 2.0f},
      {"f32_eq_2", opt_f32_eq_2(x), cx == 2.0f},
      {"f32_ne_2", opt_f32_ne_2(x), cx != 2.0f},
      {"f32_lt_neg1p5", opt_f32_lt_neg1p5(x), cx < -1.5f},
      {"f32_le_neg1p5", opt_f32_le_neg1p5(x), cx <= -1.5f},
      {"f32_gt_neg1p5", opt_f32_gt_neg1p5(x), cx > -1.5f},
      {"f32_ge_neg1p5", opt_f32_ge_neg1p5(x), cx >= -1.5f},
      {"f32_lt_0", opt_f32_lt_0(x), cx < 0.0f},
      {"f32_le_0", opt_f32_le_0(x), cx <= 0.0f},
      {"f32_lt_sub", opt_f32_lt_sub(x), cx < 1e-13f},
      {"f32_lt_huge", opt_f32_lt_huge(x), cx < 1e20f},
      {"f32_lt_neghuge", opt_f32_lt_neghuge(x), cx < -1e20f},
      {"f32_lt_posinf", opt_f32_lt_posinf(x), cx < INFINITY},
      {"f32_le_neginf", opt_f32_le_neginf(x), cx <= -INFINITY},
      {"f32_lt_nan", opt_f32_lt_nan(x), cx < NAN},
  };
  for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
    if (cases[i].got != cases[i].want) {
      fprintf(stderr, "FAIL %s x=0x%08x (%.9g): got %d want %d (cbrt=0x%08x)\n",
              cases[i].name, f32_to_u32(x), (double)x, cases[i].got,
              cases[i].want, f32_to_u32(cx));
      exit(1);
    }
  }
  *checked += sizeof(cases) / sizeof(cases[0]);
}

/* Exact 256-bit unsigned integer helpers for verifying binary64 cbrt midpoints
 * directly against AsIf/Float/Cbrt.lean (independent of glibc cbrt rounding). */
typedef struct {
  uint64_t w[4];
} u256_t;

static u256_t u256_mul_u64(u256_t a, uint64_t b) {
  u256_t r = {{0, 0, 0, 0}};
  unsigned __int128 carry = 0;
  for (int i = 0; i < 4; ++i) {
    unsigned __int128 p = (unsigned __int128)a.w[i] * b + carry;
    r.w[i] = (uint64_t)p;
    carry = p >> 64;
  }
  return r;
}

static int u256_cmp(u256_t a, u256_t b) {
  for (int i = 3; i >= 0; --i) {
    if (a.w[i] < b.w[i])
      return -1;
    if (a.w[i] > b.w[i])
      return 1;
  }
  return 0;
}

static u256_t u256_shl(u256_t a, int s) {
  u256_t r = {{0, 0, 0, 0}};
  if (s >= 256)
    return r;
  int ws = s / 64;
  int bs = s % 64;
  for (int i = 3; i >= ws; --i) {
    uint64_t v = a.w[i - ws] << bs;
    if (bs && i - ws - 1 >= 0)
      v |= a.w[i - ws - 1] >> (64 - bs);
    r.w[i] = v;
  }
  return r;
}

/* Returns 1 iff midpoint8(k) < 8 * cubeRadicand(a) in binary64. */
static int above_cube_f64(uint64_t a, uint64_t k) {
  uint64_t e_a = a >> 52;
  uint64_t m_a = (e_a ? (1ULL << 52) : 0ULL) + (a & ((1ULL << 52) - 1ULL));
  int sh_a = e_a ? (int)(e_a - 1) : 0;
  uint64_t e_k = k >> 52;
  uint64_t m_k = (e_k ? (1ULL << 52) : 0ULL) + (k & ((1ULL << 52) - 1ULL));
  int sh_k = e_k ? (int)(e_k - 1) : 0;

  uint64_t base = 2 * m_k + 1;
  u256_t lhs = {{base, 0, 0, 0}};
  lhs = u256_mul_u64(lhs, base);
  lhs = u256_mul_u64(lhs, base);
  int e_lhs = 3 * sh_k;
  int e_rhs = sh_a + 2 * 1074 + 3;
  if (e_lhs <= e_rhs) {
    int d = e_rhs - e_lhs;
    if (d > 180)
      return 1;
    u256_t rhs = u256_shl((u256_t){{m_a, 0, 0, 0}}, d);
    return u256_cmp(lhs, rhs) < 0;
  } else {
    int d = e_lhs - e_rhs;
    if (d > 80)
      return 0;
    u256_t lhs_s = u256_shl(lhs, d);
    u256_t rhs = {{m_a, 0, 0, 0}};
    return u256_cmp(lhs_s, rhs) < 0;
  }
}

/* Exact IEEE-754 RN-even binary64 cbrt(x) verified via exact 256-bit midpoints. */
static double exact_cbrt(double x) {
  uint64_t ux = f64_to_u64(x);
  uint64_t sign = ux & 0x8000000000000000ULL;
  uint64_t a = ux & 0x7fffffffffffffffULL;
  if (a == 0ULL || a >= 0x7ff0000000000000ULL)
    return x;
  uint64_t k = f64_to_u64(cbrt(u64_to_f64(a)));
  while (k < 0x7fefffffffffffffULL && above_cube_f64(a, k))
    ++k;
  while (k > 0ULL && !above_cube_f64(a, k - 1))
    --k;
  return u64_to_f64(sign | k);
}

static void check_f64_point(double x, uint64_t *checked) {
  double cx = exact_cbrt(x);
  struct {
    const char *name;
    int got;
    int want;
  } cases[] = {
      {"f64_lt_3", opt_f64_lt_3(x), cx < 3.0},
      {"f64_le_3", opt_f64_le_3(x), cx <= 3.0},
      {"f64_gt_3", opt_f64_gt_3(x), cx > 3.0},
      {"f64_ge_3", opt_f64_ge_3(x), cx >= 3.0},
      {"f64_lt_neg0p5", opt_f64_lt_neg0p5(x), cx < -0.5},
      {"f64_le_neg0p5", opt_f64_le_neg0p5(x), cx <= -0.5},
      {"f64_lt_sub", opt_f64_lt_sub(x), cx < 1e-105},
      {"f64_lt_huge", opt_f64_lt_huge(x), cx < 1e120},
  };
  for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
    if (cases[i].got != cases[i].want) {
      fprintf(stderr, "FAIL %s x=0x%016llx (%.17g): got %d want %d\n",
              cases[i].name, (unsigned long long)f64_to_u64(x), x, cases[i].got,
              cases[i].want);
      exit(1);
    }
  }
  *checked += sizeof(cases) / sizeof(cases[0]);
}

int main(void) {
  uint64_t checked = 0;
  /* Special & boundary f32 values + wide ULP neighborhoods around every cut */
  const uint32_t centers32[] = {
      0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u,
      0x00800000u, 0x80800000u, 0x7f7fffffu, 0xff7fffffu,
      0x7f800000u, 0xff800000u, 0x7fc00000u, 0xffc00001u,
      f32_to_u32(8.0f), f32_to_u32(-3.375f), f32_to_u32(1e-39f),
  };
  for (size_t i = 0; i < sizeof(centers32) / sizeof(centers32[0]); ++i) {
    uint32_t c = centers32[i];
    for (int d = -4096; d <= 4096; ++d) {
      check_f32_point(u32_to_f32(c + (uint32_t)d), &checked);
    }
  }
  for (int i = 0; i < 100000; ++i)
    check_f32_point(u32_to_f32((uint32_t)next_u64()), &checked);

  /* Special & boundary f64 values + neighborhoods around every cut */
  const uint64_t centers64[] = {
      0x0000000000000000ULL, 0x8000000000000000ULL,
      0x0000000000000001ULL, 0x8000000000000001ULL,
      0x0010000000000000ULL, 0x8010000000000000ULL,
      0x7fefffffffffffffULL, 0xffefffffffffffffULL,
      0x7ff0000000000000ULL, 0xfff0000000000000ULL,
      0x7ff8000000000000ULL, 0xfff8000000000001ULL,
      f64_to_u64(27.0), f64_to_u64(-0.125), f64_to_u64(1e-315),
  };
  for (size_t i = 0; i < sizeof(centers64) / sizeof(centers64[0]); ++i) {
    uint64_t c = centers64[i];
    for (int d = -2048; d <= 2048; ++d) {
      check_f64_point(u64_to_f64(c + (uint64_t)(int64_t)d), &checked);
    }
  }
  for (int i = 0; i < 50000; ++i)
    check_f64_point(u64_to_f64(next_u64()), &checked);

  printf("cbrt-native: %llu comparisons verified with 0 mismatches\n",
         (unsigned long long)checked);
  return 0;
}
#endif
