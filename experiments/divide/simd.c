/* Matched, masked AVX-512 controls. For the guarded residual, test each
 * active group; use the original division in groups with a tiny divisor.
 * Signed NaNs, zero divisors, infinities and partial groups are permitted. */
#include "plan.h"
#include "promote.h"
#include <immintrin.h>
#include <stdint.h>

enum op { original, floor_only, guarded };

void simd_row32(const float *, const float *, uint8_t *, size_t, double);
void simd_row64(const double *, const double *, uint8_t *, size_t, double);

static inline void store8(uint8_t *out, __mmask8 active, __mmask8 pred) {
    _mm_mask_storeu_epi8(out, active, _mm_maskz_set1_epi8(pred, 1));
}

static inline void loop32(const float *restrict a, const float *restrict b,
                          uint8_t *restrict out, size_t n, double t, enum op op) {
    uint64_t bits = __builtin_bit_cast(uint64_t, t);
    struct div_plan p = {0};
    uint32_t c = promote_floor(bits);
    if (op != original && (!promote_range(bits) || (op == guarded && !plan32(c, &p)))) {
        simd_row32(a, b, out, n, t);
        return;
    }
    __m512 threshold = _mm512_set1_ps(__builtin_bit_cast(float, c));
    __m512i sign = _mm512_set1_epi32(INT32_MIN);
    __m512i cut = _mm512_set1_epi32((int32_t)p.cut);
    __m512i delta = _mm512_set1_epi32((int32_t)(p.k << 23));
    for (size_t i = 0; i < n; i += 16) {
        __mmask16 active = n-i >= 16 ? 0xffff : (1u << (n-i))-1;
        __m512 x = _mm512_maskz_loadu_ps(active, a+i);
        __m512 y = _mm512_maskz_loadu_ps(active, b+i);
        __m512i v = _mm512_andnot_si512(sign, _mm512_castps_si512(y));
        __mmask16 keep;
        if (op == guarded && !_mm512_mask_cmplt_epu32_mask(active, v, cut)) {
            __m512 u = _mm512_castsi512_ps(_mm512_xor_si512(
                _mm512_castps_si512(x), _mm512_and_si512(sign, _mm512_castps_si512(y))));
            __m512 z = _mm512_fnmadd_ps(threshold, _mm512_castsi512_ps(v), u);
            __m512 lo = _mm512_castsi512_ps(_mm512_sub_epi32(v, delta));
            keep = _mm512_cmp_ps_mask(z, lo, _CMP_GT_OQ);
        } else {
            __m512 q = _mm512_div_ps(x, y);
            if (op == original) {
                __m512d threshold64 = _mm512_set1_pd(t);
                __m512d lo = _mm512_cvtps_pd(_mm512_castps512_ps256(q));
                __m512d hi = _mm512_cvtps_pd(_mm512_extractf32x8_ps(q, 1));
                keep = _mm512_cmp_pd_mask(lo, threshold64, _CMP_GT_OQ) |
                      (_mm512_cmp_pd_mask(hi, threshold64, _CMP_GT_OQ) << 8);
            } else keep = _mm512_cmp_ps_mask(q, threshold, _CMP_GT_OQ);
        }
        _mm_mask_storeu_epi8(out+i, active, _mm_maskz_set1_epi8(keep, 1));
    }
}

static inline void loop64(const double *restrict a, const double *restrict b,
                          uint8_t *restrict out, size_t n, double t, enum op op) {
    struct div_plan p = {0};
    if (op == guarded && !plan64(__builtin_bit_cast(uint64_t, t), &p)) {
        simd_row64(a, b, out, n, t);
        return;
    }
    __m512d threshold = _mm512_set1_pd(t);
    __m512i sign = _mm512_set1_epi64(INT64_MIN);
    __m512i cut = _mm512_set1_epi64((int64_t)p.cut);
    __m512i delta = _mm512_set1_epi64((int64_t)((uint64_t)p.k << 52));
    for (size_t i = 0; i < n; i += 8) {
        __mmask8 active = n-i >= 8 ? 0xff : (1u << (n-i))-1;
        __m512d x = _mm512_maskz_loadu_pd(active, a+i);
        __m512d y = _mm512_maskz_loadu_pd(active, b+i);
        __m512i v = _mm512_andnot_si512(sign, _mm512_castpd_si512(y));
        __mmask8 keep;
        if (op == guarded && !_mm512_mask_cmplt_epu64_mask(active, v, cut)) {
            __m512d u = _mm512_castsi512_pd(_mm512_xor_si512(
                _mm512_castpd_si512(x), _mm512_and_si512(sign, _mm512_castpd_si512(y))));
            __m512d z = _mm512_fnmadd_pd(threshold, _mm512_castsi512_pd(v), u);
            __m512d lo = _mm512_castsi512_pd(_mm512_sub_epi64(v, delta));
            keep = _mm512_cmp_pd_mask(z, lo, _CMP_GT_OQ);
        } else {
            keep = _mm512_cmp_pd_mask(_mm512_div_pd(x, y), threshold, _CMP_GT_OQ);
        }
        store8(out+i, active, keep);
    }
}

#define INSTANCE(w,t,label,method)                                              \
    void label##_row##w(const t *restrict a, const t *restrict b,               \
                        uint8_t *restrict dest, size_t n, double threshold) {   \
        loop##w(a, b, dest, n, threshold, method);                              \
    }

INSTANCE(32, float, simd, original)
INSTANCE(32, float, floored, floor_only)
INSTANCE(32, float, group, guarded)
INSTANCE(64, double, simd, original)
INSTANCE(64, double, group, guarded)
