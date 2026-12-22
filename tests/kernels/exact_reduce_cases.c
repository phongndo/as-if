// Loops whose floating-point sums add integers. Compiled with and without the
// ExactReduce pass. F names each copy.
#include <math.h>
#include <stddef.h>
#include <stdint.h>

#define ARGS const uint8_t *a, const uint8_t *b, uint32_t n, double z
#define EACH for (uint32_t i = 0; i < n; ++i)
#define I8(p) ((const int8_t *)(const void *)(p))
// The arrays end at a guard page, so wide elements need not be aligned.
typedef int16_t __attribute__((aligned(1))) short1;
typedef int32_t __attribute__((aligned(1))) int1;
#define I16(p) ((const short1 *)(const void *)(p))
#define I32(p) ((const int1 *)(const void *)(p))

double F(sum_d)(ARGS) { double s = 0; EACH s += a[i]; return s; }
double F(sum_f)(ARGS) { float s = 0; EACH s += a[i]; return s; }
double F(from)(ARGS) { double s = z; EACH s += a[i]; return s; }
double F(from_f)(ARGS) { float s = (float)z; EACH s += a[i]; return s; }
double F(minus_zero)(ARGS) { float s = (float)z; EACH s += -(float)(a[i] & 1); return s; }
double F(square_d)(ARGS) { double s = 0; EACH { double d = (double)a[i] - b[i]; s += d * d; } return s; }
double F(square_f)(ARGS) { float s = 0; EACH { float d = (float)a[i] - b[i]; s += d * d; } return s; }
double F(power)(ARGS) { double s = 0; n /= 2; EACH s += (double)I16(a)[i] * I16(a)[i]; return s; }
double F(words)(ARGS) { double s = 0; n /= 4; EACH s += I32(a)[i]; return s; }
double F(square_i)(ARGS) { float s = 0; EACH { float d = I8(a)[i] - I8(b)[i]; s += d * d; } return s; }
double F(dot_f)(ARGS) { float s = 0; EACH s += (float)I8(a)[i] * (float)I8(b)[i]; return s; }
double F(dot_i)(ARGS) { float s = 0; EACH s += I8(a)[i] * I8(b)[i]; return s; }
double F(less)(ARGS) { float s = 0; EACH s -= (float)a[i] * (float)b[i]; return s; }
double F(count_d)(ARGS) { double s = 0; EACH if (a[i] > b[i]) s += 1.0; return s; }
double F(count_f)(ARGS) { float s = 0; EACH s += a[i] == b[i] ? 1.0f : 0.0f; return s; }
double F(absolute)(ARGS) { float s = 0; EACH s += fabsf((float)a[i] - (float)b[i]); return s; }
double F(cosine)(ARGS) {
    const int8_t *x = I8(a), *y = I8(b);
    float d = 0, p = 0, q = 0;
    EACH { d += *x * *y; p += *x * *x; q += *y * *y; x++; y++; }
    return d + 3.0 * p + 5.0 * q;
}
double F(moments)(ARGS) {
    double s = 0, t = 0, u = 0;
    EACH { double x = a[i]; s += x; t += x * x; u += x * x * x; }
    return s + 3 * t + 7 * u;
}
double F(rows)(ARGS) {
    double s = 0;
    uint32_t w = 97, h = n / w;
    for (uint32_t y = 0; y < h; ++y)
        for (uint32_t x = 0; x < w; ++x) s += a[y * w + x];
    return s;
}
double F(mixed)(ARGS) { double s = z; EACH s += a[i] * 3.0 - 2.0 * b[i]; return s; }
// A sum of many steps reaches 2^24 and then stops growing.
double F(saturate)(ARGS) { float s = 16777000.0f; EACH s += (float)(a[i] & 3); return s; }
// Products beyond 2^24 whose difference is small. Range analysis must refuse them.
double F(cancel)(ARGS) {
    float s = 0;
    EACH { float t = a[i] * b[i]; s += fabsf(t * 511.0f - t * 509.0f); }
    return s;
}
// Two large terms in one iteration.
double F(twice)(ARGS) {
    float s = 0;
    EACH { s += I8(a)[i] * I8(b)[i]; s += I8(b)[i] * I8(a)[i]; }
    return s;
}
// Loops added after the benchmark sessions, so that the timed objects stay the same.
#ifdef CHECK_ONLY
typedef uint64_t __attribute__((aligned(1))) long1;
// Terms up to 2^53 - 1. A chunk of 4,096 of them does not fit 64 bits.
double F(wide)(ARGS) { double s = 0; n /= 8; EACH s += (double)(((const long1 *)(const void *)a)[i] >> 11); return s; }
#endif
