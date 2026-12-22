// Handwritten integer kernels. They have no guard, so they return the serial
// float result only while the total stays below 2^24.
#include <immintrin.h>
#include <stdint.h>

#define LOAD(p) _mm512_cvtepi8_epi16(_mm256_loadu_si256((const void *)(p)))

double square_i_hand_v5(const uint8_t *x, const uint8_t *y, uint32_t n, double z) {
    const int8_t *a = (const int8_t *)x, *b = (const int8_t *)y;
    __m512i s = _mm512_setzero_si512(), t = s;
    uint32_t i = 0;
    (void)z;
    for (; n - i >= 64; i += 64) {
        __m512i d = _mm512_sub_epi16(LOAD(a + i), LOAD(b + i));
        __m512i e = _mm512_sub_epi16(LOAD(a + i + 32), LOAD(b + i + 32));
        s = _mm512_dpwssd_epi32(s, d, d);
        t = _mm512_dpwssd_epi32(t, e, e);
    }
    int32_t r = _mm512_reduce_add_epi32(_mm512_add_epi32(s, t));
    for (; i < n; ++i) r += (a[i] - b[i]) * (a[i] - b[i]);
    return (float)r;
}

double dot_i_hand_v5(const uint8_t *x, const uint8_t *y, uint32_t n, double z) {
    const int8_t *a = (const int8_t *)x, *b = (const int8_t *)y;
    const __m512i high = _mm512_set1_epi8(-128);
    __m512i s = _mm512_setzero_si512(), t = s;
    uint32_t i = 0;
    (void)z;
    for (; n - i >= 64; i += 64) {
        __m512i v = _mm512_loadu_si512(a + i), w = _mm512_loadu_si512(b + i);
        s = _mm512_dpbusd_epi32(s, _mm512_xor_si512(v, high), w);
        t = _mm512_dpbusd_epi32(t, high, w);
    }
    int32_t r = _mm512_reduce_add_epi32(_mm512_sub_epi32(s, t));
    for (; i < n; ++i) r += a[i] * b[i];
    return (float)r;
}
