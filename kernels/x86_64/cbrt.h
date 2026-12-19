/*
 * Correctly-rounded IEEE-754 binary32 cube root (cbrtf) on AVX-512.
 *
 * Pure 16-wide binary32 algorithm (zero binary64 widening, zero divisions,
 * zero memory table loads, zero halfway-tie correction branches):
 *   1. Check all 16 lanes for specials (subnormal, +-0, +-Inf, NaN) in one
 *      unsigned compare: ((u << 1) - (1 << 24)) >= (0xfe << 24).
 *   2. Split biased exponent e = (u << 1) >> 24 into e + 2 = 3*q + r via
 *      exact integer multiply-shift q = ((e + 2) * 43691) >> 17, forming
 *      exact X = 2^r * z in [1, 8) (exact binary32, r in {0, 1, 2}).
 *   3. Evaluate a degree-6 Chebyshev Estrin seed yz ~ z^(1/3) on [1, 2]
 *      (~21.9 bits) and multiply by in-register vpermps(r, {1, 2^(1/3), 2^(2/3)})
 *      to get y ~ cbrt(X) in [1, 2).
 *   4. Compute the exact residual res = y^3 - X to 47+ bits in pure binary32
 *      using TwoProd FMAs and Sterbenz cancellation (y3_hi - X is exact):
 *        y2_hi = y*y, y2_lo = fms(y, y, y2_hi),
 *        y3_hi = y2_hi*y, y3_lo = fma(y2_lo, y, fms(y2_hi, y, y3_hi)),
 *        res = (y3_hi - X) + y3_lo.
 *   5. Refine y with one Halley cubic step using vrcp14ps + 1 NR step for
 *      inv ~ 1 / (3*y^2):
 *        delta1 = res * inv,
 *        res_h  = fma((3*y) * delta1, delta1, res),
 *        yf     = fnma(res_h, inv, y).
 *   6. Restore sign and exact power-of-two exponent +-2^(q - 43) via integer
 *      add/OR (100% exact, zero rounding).
 *
 * Verification scope:
 *   - Exhaustively verified with 0 rounding errors across all 2^32 binary32
 *     bit patterns against the exact integer midpoint oracle
 *     (AsIf/Float/Cbrt.lean) and CORE-MATH cr_cbrtf.
 *   - Pure C + AVX-512 intrinsics (not yet ELF-machine-code proved in Lean).
 */
#ifndef AS_IF_X86_64_CBRT_H
#define AS_IF_X86_64_CBRT_H

#include <immintrin.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline uint32_t as_if_cbrt_f32_to_u32(float f) {
  uint32_t u;
  memcpy(&u, &f, sizeof(u));
  return u;
}

static inline float as_if_cbrt_u32_to_f32(uint32_t u) {
  float f;
  memcpy(&f, &u, sizeof(f));
  return f;
}

static inline double as_if_cbrt_u64_to_f64(uint64_t u) {
  double d;
  memcpy(&d, &u, sizeof(d));
  return d;
}

/* Exact scalar evaluation for subnormals, specials, and <16 tails. */
static inline float as_if_cbrtf_normal_scalar(uint32_t u) {
  static const uint64_t escale_bits[3] = {
      0x3ff0000000000000ULL, /* 1.0 */
      0x3ff428a2f98d728bULL, /* 2^(1/3) */
      0x3ff965fea53d6e3dULL, /* 2^(2/3) */
  };
  const double c0 = 0x1.6c7ed72cbba76p+1;
  const double c1 = -0x1.fd8676b7028d8p+1;
  const double c2 = 0x1.b7cf9123d5120p+1;
  const double c3 = -0x1.b48a58a9c5e2ep+0;
  const double c4 = 0x1.ceba36141b4d2p-2;
  const double c5 = -0x1.96b21a9ddf8c9p-5;
  const double k1 = 1.0 / 3.0;
  const double k2 = 2.0 / 9.0;
  const double k3 = 14.0 / 81.0;

  uint32_t sign = u & 0x80000000u;
  uint32_t e = (u >> 23) & 0xffu;
  uint32_t m = u & 0x007fffffu;
  uint32_t ep = e + 2u;
  uint32_t q = (ep * 43691u) >> 17;
  uint32_t r = ep - (q + (q << 1));

  double z = as_if_cbrt_u64_to_f64(((uint64_t)m << 29) | (0x3ffULL << 52));
  uint64_t sb = escale_bits[r] + ((uint64_t)(int64_t)((int32_t)q - 43) << 52);
  sb |= (uint64_t)sign << 32;
  double sc = as_if_cbrt_u64_to_f64(sb);

  double z2 = z * z;
  double z4 = z2 * z2;
  double p01 = __builtin_fma(c1, z, c0);
  double p23 = __builtin_fma(c3, z, c2);
  double p45 = __builtin_fma(c5, z, c4);
  double y0 = __builtin_fma(p45, z4, __builtin_fma(p23, z2, p01));
  double y0_2 = y0 * y0;
  double e0 = __builtin_fma(-(z2 * y0), y0_2, 1.0);
  double corr = __builtin_fma(
      e0, __builtin_fma(e0, __builtin_fma(k3, e0, k2), k1), 1.0);
  return (float)((sc * z) * (y0 * corr));
}

static inline float as_if_cbrtf_scalar(float x) {
  uint32_t u = as_if_cbrt_f32_to_u32(x);
  uint32_t au = u << 1;
  if (__builtin_expect(au - (1u << 24) >= (0xfeu << 24), 0)) {
    if (au == 0u)
      return x; /* +-0 */
    if (au >= (0xffu << 24))
      return x + x; /* +-Inf, quietens sNaN */
    /* Subnormal: x * 2^24 is exact and normal; 24 = 3 * 8. */
    float scaled = x * 0x1p24f;
    return as_if_cbrtf_normal_scalar(as_if_cbrt_f32_to_u32(scaled)) * 0x1p-8f;
  }
  return as_if_cbrtf_normal_scalar(u);
}

/* Pure 16-wide binary32 TwoProd + Halley core for 16 normal inputs. */
static inline __m512i as_if_cbrtf_core16(__m512i vu, __m512i vau) {
  const __m512 v_escale = _mm512_setr_ps(
      1.0f, 0x1.428a3p+0f, 0x1.965feap+0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f,
      0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f);
  const __m512i v_mant_mask = _mm512_set1_epi32(0x007fffff);
  const __m512i v_f32_one = _mm512_set1_epi32(0x3f800000);
  const __m512i v_sign_mask = _mm512_set1_epi32((int)0x80000000u);
  const __m512i v_two = _mm512_set1_epi32(2);
  const __m512i v_magic = _mm512_set1_epi32(43691);
  const __m512i v_43 = _mm512_set1_epi32(43);

  const __m512 c0 = _mm512_set1_ps(0x1.cb68fap-2f);
  const __m512 c1 = _mm512_set1_ps(0x1.e33114p-1f);
  const __m512 c2 = _mm512_set1_ps(-0x1.4f6526p-1f);
  const __m512 c3 = _mm512_set1_ps(0x1.8026acp-2f);
  const __m512 c4 = _mm512_set1_ps(-0x1.1d2e56p-3f);
  const __m512 c5 = _mm512_set1_ps(0x1.e34626p-6f);
  const __m512 c6 = _mm512_set1_ps(-0x1.6254d6p-9f);
  const __m512 v_three = _mm512_set1_ps(3.0f);
  const __m512 v_one = _mm512_set1_ps(1.0f);

  __m512i ve = _mm512_srli_epi32(vau, 24);
  __m512i vep = _mm512_add_epi32(ve, v_two);
  __m512i vq = _mm512_srli_epi32(_mm512_mullo_epi32(vep, v_magic), 17);
  __m512i vr = _mm512_sub_epi32(vep, _mm512_add_epi32(vq, _mm512_slli_epi32(vq, 1)));

  __m512i vz_i = _mm512_or_si512(_mm512_and_si512(vu, v_mant_mask), v_f32_one);
  __m512 vz = _mm512_castsi512_ps(vz_i);
  __m512 vX = _mm512_castsi512_ps(_mm512_add_epi32(vz_i, _mm512_slli_epi32(vr, 23)));

  __m512 z2 = _mm512_mul_ps(vz, vz);
  __m512 z4 = _mm512_mul_ps(z2, z2);
  __m512 p01 = _mm512_fmadd_ps(c1, vz, c0);
  __m512 p23 = _mm512_fmadd_ps(c3, vz, c2);
  __m512 p45 = _mm512_fmadd_ps(c5, vz, c4);
  __m512 p46 = _mm512_fmadd_ps(c6, z2, p45);
  __m512 yz = _mm512_fmadd_ps(p46, z4, _mm512_fmadd_ps(p23, z2, p01));
  __m512 esc = _mm512_permutexvar_ps(vr, v_escale);
  __m512 y = _mm512_mul_ps(yz, esc);

  __m512 y2_hi = _mm512_mul_ps(y, y);
  __m512 y2_lo = _mm512_fmsub_ps(y, y, y2_hi);
  __m512 y3_hi = _mm512_mul_ps(y2_hi, y);
  __m512 y3_lo = _mm512_fmadd_ps(y2_lo, y, _mm512_fmsub_ps(y2_hi, y, y3_hi));
  __m512 res = _mm512_add_ps(_mm512_sub_ps(y3_hi, vX), y3_lo);

  __m512 d = _mm512_mul_ps(v_three, y2_hi);
  __m512 inv = _mm512_rcp14_ps(d);
  inv = _mm512_fmadd_ps(_mm512_fnmadd_ps(d, inv, v_one), inv, inv);
  __m512 delta1 = _mm512_mul_ps(res, inv);
  __m512 y3 = _mm512_mul_ps(v_three, y);
  __m512 res_h = _mm512_fmadd_ps(_mm512_mul_ps(y3, delta1), delta1, res);
  __m512 yf = _mm512_fnmadd_ps(res_h, inv, y);

  __m512i exp_add = _mm512_slli_epi32(_mm512_sub_epi32(vq, v_43), 23);
  __m512i sgn = _mm512_and_si512(vu, v_sign_mask);
  return _mm512_or_si512(_mm512_add_epi32(_mm512_castps_si512(yf), exp_add), sgn);
}

/* Vectorized AVX-512 correctly-rounded cbrtf over n floats (2x-unrolled). */
static inline void as_if_cbrtf_row(const float *x, float *out, size_t n) {
  const __m512i v_1shl24 = _mm512_set1_epi32(1 << 24);
  const __m512i v_feshl24 = _mm512_set1_epi32((int)(0xfeu << 24));

  size_t i = 0;
  for (; i + 32 <= n; i += 32) {
    __m512i vu0 = _mm512_loadu_si512(x + i);
    __m512i vu1 = _mm512_loadu_si512(x + i + 16);
    __m512i vau0 = _mm512_slli_epi32(vu0, 1);
    __m512i vau1 = _mm512_slli_epi32(vu1, 1);
    __mmask16 s0 = _mm512_cmpge_epu32_mask(_mm512_sub_epi32(vau0, v_1shl24), v_feshl24);
    __mmask16 s1 = _mm512_cmpge_epu32_mask(_mm512_sub_epi32(vau1, v_1shl24), v_feshl24);
    if (__builtin_expect((s0 | s1) == 0, 1)) {
      _mm512_storeu_si512(out + i, as_if_cbrtf_core16(vu0, vau0));
      _mm512_storeu_si512(out + i + 16, as_if_cbrtf_core16(vu1, vau1));
    } else {
      for (size_t j = 0; j < 32; ++j)
        out[i + j] = as_if_cbrtf_scalar(x[i + j]);
    }
  }
  for (; i + 16 <= n; i += 16) {
    __m512i vu = _mm512_loadu_si512(x + i);
    __m512i vau = _mm512_slli_epi32(vu, 1);
    __mmask16 special = _mm512_cmpge_epu32_mask(_mm512_sub_epi32(vau, v_1shl24), v_feshl24);
    if (__builtin_expect(special == 0, 1)) {
      _mm512_storeu_si512(out + i, as_if_cbrtf_core16(vu, vau));
    } else {
      for (size_t j = 0; j < 16; ++j)
        out[i + j] = as_if_cbrtf_scalar(x[i + j]);
    }
  }
  for (; i < n; ++i)
    out[i] = as_if_cbrtf_scalar(x[i]);
}

#endif
