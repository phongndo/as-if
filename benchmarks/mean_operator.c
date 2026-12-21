#include "mean_bench.h"
#include "square_mean.h"

#if defined(TILE8) || defined(TILE16)
// Competing ordered implementation. The inner recurrence is still
// left-to-right in each row. Transpose inputs in registers to expose
// independent rows to the packed add instructions.
#define EACH _Pragma("clang loop unroll(full)")
typedef __m256 H;
typedef __m512 V;
typedef __m512d D;
#define MEAN_INLINE static inline __attribute__((always_inline))

#if defined(TILE8)
MEAN_INLINE void tr8(H v[8], const float *x, size_t n) {
    H r[8];
    EACH for (unsigned i = 0; i < 8; i += 4) {
        H a = _mm256_loadu_ps(x + n * i), b = _mm256_loadu_ps(x + n * (i + 1)),
          c = _mm256_loadu_ps(x + n * (i + 2)), d = _mm256_loadu_ps(x + n * (i + 3));
        H l = _mm256_unpacklo_ps(a, b), h = _mm256_unpackhi_ps(a, b);
        H ll = _mm256_unpacklo_ps(c, d), hh = _mm256_unpackhi_ps(c, d);
        r[i] = _mm256_shuffle_ps(l, ll, 0x44);
        r[i + 1] = _mm256_shuffle_ps(l, ll, 0xee);
        r[i + 2] = _mm256_shuffle_ps(h, hh, 0x44);
        r[i + 3] = _mm256_shuffle_ps(h, hh, 0xee);
    }
    EACH for (int i = 0; i < 4; i++) {
        v[i] = _mm256_permute2f128_ps(r[i], r[i + 4], 0x20);
        v[i + 4] = _mm256_permute2f128_ps(r[i], r[i + 4], 0x31);
    }
}
#else
MEAN_INLINE void transpose(V v[16], const float *x, size_t n) {
    V r[16];
    EACH for (int i = 0; i < 16; i += 4) {
        V a = _mm512_loadu_ps(x + n * i), b = _mm512_loadu_ps(x + n * (i + 1)),
          c = _mm512_loadu_ps(x + n * (i + 2)), d = _mm512_loadu_ps(x + n * (i + 3));
        V l = _mm512_unpacklo_ps(a, b), h = _mm512_unpackhi_ps(a, b);
        V ll = _mm512_unpacklo_ps(c, d), hh = _mm512_unpackhi_ps(c, d);
        r[i] = _mm512_shuffle_ps(l, ll, 0x44);
        r[i + 1] = _mm512_shuffle_ps(l, ll, 0xee);
        r[i + 2] = _mm512_shuffle_ps(h, hh, 0x44);
        r[i + 3] = _mm512_shuffle_ps(h, hh, 0xee);
    }
    EACH for (int i = 0; i < 4; i++) {
        V a = _mm512_shuffle_f32x4(r[i], r[i + 4], 0x44),
          b = _mm512_shuffle_f32x4(r[i + 8], r[i + 12], 0x44);
        V c = _mm512_shuffle_f32x4(r[i], r[i + 4], 0xee),
          d = _mm512_shuffle_f32x4(r[i + 8], r[i + 12], 0xee);
        v[i] = _mm512_shuffle_f32x4(a, b, 0x88);
        v[i + 4] = _mm512_shuffle_f32x4(a, b, 0xdd);
        v[i + 8] = _mm512_shuffle_f32x4(c, d, 0x88);
        v[i + 12] = _mm512_shuffle_f32x4(c, d, 0xdd);
    }
}
#endif

MEAN_INLINE H scales(D s, size_t n, float eps) {
    H q = _mm512_cvtpd_ps(_mm512_div_pd(s, _mm512_set1_pd((double)n)));
    return _mm256_div_ps(_mm256_set1_ps(1.0f), _mm256_sqrt_ps(_mm256_add_ps(q, _mm256_set1_ps(eps))));
}

MEAN_INLINE void tile(const float *restrict x, float *restrict y, size_t n, float eps, unsigned k) {
    D s[2] = {0};
    size_t i = 0;
#if defined(TILE8)
    for (; n - i >= 8; i += 8) {
        EACH for (unsigned j = 0; j < k; ++j) {
            H v[8];
            tr8(v, x + 8 * j * n + i, n);
            EACH for (unsigned h = 0; h < 8; h++) s[j] =
                _mm512_add_pd(s[j], _mm512_cvtps_pd(_mm256_mul_ps(v[h], v[h])));
        }
    }
#else
    for (; n - i >= 16; i += 16) {
        V v[16];
        transpose(v, x + i, n);
        EACH for (unsigned h = 0; h < 16; h++) {
            V q = _mm512_mul_ps(v[h], v[h]);
            s[0] = _mm512_add_pd(s[0], _mm512_cvtps_pd(_mm512_castps512_ps256(q)));
            s[1] = _mm512_add_pd(s[1], _mm512_cvtps_pd(_mm512_extractf32x8_ps(q, 1)));
        }
    }
#endif
    double sums[16];
    float a[16];
    EACH for (unsigned j = 0; j < k; j++) _mm512_storeu_pd(sums + 8 * j, s[j]);
    for (; i < n; i++) {
        for (unsigned row = 0; row < 8 * k; row++) {
            float v = x[row * n + i];
            sums[row] += (double)(v * v);
        }
    }
    EACH for (unsigned j = 0; j < k; j++)
        _mm256_storeu_ps(a + 8 * j, scales(_mm512_loadu_pd(sums + 8 * j), n, eps));
    for (unsigned row = 0; row < 8 * k; row++)
        for (size_t h = 0; h < n; h++)
            y[row * n + h] = x[row * n + h] * a[row];
}

MEAN_INLINE void pairs(const float *restrict x, float *restrict y, size_t n, float eps) {
    double a = 0, b = 0;
    for (size_t i = 0; i < n; i++) {
        a += (double)(x[i] * x[i]);
        b += (double)(x[n + i] * x[n + i]);
    }
    as_if_mean_apply(x, y, n, (float)(a / n), eps);
    as_if_mean_apply(x + n, y + n, n, (float)(b / n), eps);
}
#endif

__attribute__((noinline, aligned(64))) void ARM(const struct ggml_compute_params *p,
                                                struct ggml_tensor *dst) {
    (void)p;
    const float *restrict x = dst->src[0]->data;
    float *restrict y = dst->data;
    uint32_t n = dst->ne[0], m = dst->ne[1];
    float eps;
    memcpy(&eps, dst->op_params, 4);
#if defined(TILE8) || defined(TILE16)
    for (; m >= 16; m -= 16, x += 16 * n, y += 16 * n)
        tile(x, y, n, eps, 2);
#if defined(TILE8)
    if (m >= 8) {
        tile(x, y, n, eps, 1);
        m -= 8;
        x += 8 * n;
        y += 8 * n;
    }
#endif
    for (; m >= 2; m -= 2, x += 2 * n, y += 2 * n)
        pairs(x, y, n, eps);
#endif
    for (; m; m--, x += n, y += n) {
#ifdef GUARDED
        as_if_rms_ordered(x, y, n, eps);
#else
        as_if_mean_apply(x, y, n, as_if_mean_serial(x, n), eps);
#endif
    }
}

#ifdef GUARDED
size_t accepted(const float *x, size_t n, size_t m) {
    size_t k = 0;
    for (; m; m--, x += n)
        k += as_if_mean_reduce(x, n).accepted;
    return k;
}
#endif
