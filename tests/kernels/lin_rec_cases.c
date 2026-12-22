// Loops with a linear recurrence over words. Compiled with and without the
// LinRec pass. F names each copy. The input p and the output d may overlap in
// any way, so wide elements need not be aligned. n counts elements.
#include <stddef.h>
#include <stdint.h>

#define ARGS const uint8_t *p, uint8_t *d, size_t n, uint64_t s
#define EACH for (size_t i = 0; i < n; ++i)
#define ANY __attribute__((aligned(1), may_alias))
typedef uint8_t ANY u8;
typedef int8_t ANY i8;
typedef uint16_t ANY u16;
typedef uint32_t ANY u32;
typedef uint64_t ANY u64;
#define IN(T) const T *a = (const T *)p; (void)d
#define OUT(T) T *o = (T *)d; (void)p

// Every partial state is stored
#define SCAN(name, T, FIRST, NEXT, LAST) \
    uint64_t F(name)(ARGS) { IN(T); OUT(T); T t = (T)s; EACH { FIRST; NEXT; LAST; } return t; }
SCAN(sum8, u8, , t += a[i], o[i] = t)
SCAN(sum16, u16, , t += a[i], o[i] = t)
SCAN(sum32, u32, , t += a[i], o[i] = t)
SCAN(sum64, u64, , t += a[i], o[i] = t)
SCAN(minus, u32, , t -= a[i], o[i] = t)
SCAN(horner8, u8, , t = t * 31 + a[i], o[i] = t)
SCAN(horner16, u16, , t = t * 31 + a[i], o[i] = t)
SCAN(horner, u32, , t = t * 31 + a[i], o[i] = t)
SCAN(horner64, u64, , t = t * 31 + a[i], o[i] = t)
SCAN(late8, u8, u8 x = a[i], o[i] = t, t += x)
SCAN(late32, u32, u32 x = a[i], o[i] = t, t += x)
// The store comes first, so in place the load sees it
SCAN(first8, u8, , o[i] = t, t += a[i])
SCAN(first32, u32, , o[i] = t, t += a[i])
SCAN(first64, u64, , o[i] = t, t = t * 3 + a[i])
// No input
SCAN(lcg32, u32, , t = t * 1664525u + 1013904223u, o[i] = t)
SCAN(lcg64, u64, , o[i] = t, t = t * 6364136223846793005u + 1442695040888963407u)

uint64_t F(in_place)(ARGS) {
    OUT(u32);
    u32 t = (u32)s;
    EACH { t += o[i]; o[i] = t; }
    return t;
}
// Arrow's DELTA_BINARY_PACKED decoder
uint64_t F(delta)(ARGS) {
    OUT(u32);
    u32 last = (u32)s, least = (u32)(s >> 32);
    EACH { o[i] = least + o[i] + last; last = o[i]; }
    return last;
}
uint64_t F(pointers)(ARGS) {
    IN(u32);
    OUT(u32);
    const u32 *end = a + n;
    u32 t = (u32)s;
    while (a < end) { t += *a++; *o++ = t; }
    return t;
}

// Checksums and hashes
uint64_t F(adler)(ARGS) {
    IN(u8);
    uint32_t x = s & 0xffff, y = s >> 16 & 0xffff;
    EACH { x += a[i]; y += x; }
    return x | (uint64_t)y << 32;
}
#define ONE(i) x += a[i]; y += x;
#define FOUR(i) ONE(i) ONE(i + 1) ONE(i + 2) ONE(i + 3)
uint64_t F(adler16)(ARGS) {
    IN(u8);
    uint64_t x = s & 0xffff, y = s >> 16 & 0xffff;
    while (n >= 16) { FOUR(0) FOUR(4) FOUR(8) FOUR(12) a += 16; n -= 16; }
    while (n--) { x += *a++; y += x; }
    return x ^ y << 24;
}
uint64_t F(fletcher4)(ARGS) {
    IN(u32);
    uint64_t w = s, x = 0, y = 0, z = 0;
    EACH { w += a[i]; x += w; y += x; z += y; }
    return w ^ x * 3 ^ y * 5 ^ z * 7;
}
// Eight coupled states, so one block multiplies them by 28 numbers
#define CASCADE(name, T) \
    uint64_t F(name)(ARGS) { \
        IN(u32); \
        T b = (T)s, c = 1, e = 2, f = 3, g = 4, h = 5, j = 6, k = 7; \
        EACH { b += a[i]; c += b; e += c; f += e; g += f; h += g; j += h; k += j; } \
        return b ^ c * (T)3 ^ e * (T)5 ^ f * (T)7 ^ g * (T)9 ^ h * (T)11 ^ j * (T)13 ^ k * (T)15; \
    }
CASCADE(cascade32, uint32_t)
CASCADE(cascade64, uint64_t)
uint64_t F(rsync)(ARGS) {
    IN(i8);
    uint32_t x = (uint32_t)s, y = 0;
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        y += 4 * (x + (uint32_t)a[i]) + 3 * (uint32_t)a[i + 1] + 2 * (uint32_t)a[i + 2] + (uint32_t)a[i + 3];
        x += (uint32_t)(a[i] + a[i + 1] + a[i + 2] + a[i + 3]);
    }
    for (; i < n; ++i) { x += (uint32_t)a[i]; y += x; }
    return x | (uint64_t)y << 32;
}
// walChecksumBytes of SQLite, both of its loops for the native byte order
#define PAIR x += *a++ + y; y += *a++ + x;
uint64_t F(wal)(ARGS) {
    IN(u32);
    const u32 *end = a + n / 2 * 2;
    uint32_t x = (uint32_t)s, y = (uint32_t)(s >> 32);
    if (n < 2) return s;
    if (n % 16 == 0)
        do { PAIR PAIR PAIR PAIR PAIR PAIR PAIR PAIR } while (a < end);
    else
        do { PAIR } while (a < end);
    return x | (uint64_t)y << 32;
}
uint64_t F(poly31)(ARGS) { IN(u8); uint32_t h = (uint32_t)s; EACH h = h * 31 + a[i]; return h; }
uint64_t F(djb2)(ARGS) { IN(u8); uint32_t h = (uint32_t)s; EACH h = (h << 5) + h + a[i]; return h; }
uint64_t F(sdbm)(ARGS) { IN(u8); uint32_t h = (uint32_t)s; EACH h = a[i] + (h << 6) + (h << 16) - h; return h; }
uint64_t F(poly64)(ARGS) { IN(u64); uint64_t h = s; EACH h = h * 1099511628211u + a[i]; return h; }
uint64_t F(rolling)(ARGS) { IN(u8); uint64_t h = s; EACH h = h * 0xCF1BBCDCB7A56463u + a[i] + 10u; return h; }
// The decimal number in a row of digits, as SQLite reads it
uint64_t F(digits)(ARGS) { IN(i8); uint64_t h = s; EACH h = h * 10 + (uint64_t)a[i] - 48; return h; }
// Sixteen weights fit 64 bits but not 32
uint64_t F(tens)(ARGS) { IN(u8); uint64_t h = s; EACH h = (h + n) * 10 + a[i] + 7; return h; }
// Weights grow to 2^63, so 32 bits do not hold the dot product
uint64_t F(twice)(ARGS) { IN(u8); uint64_t h = s; EACH h = h * 2 + a[i]; return h; }
uint64_t F(mixed)(ARGS) {
    IN(u32);
    uint32_t x = (uint32_t)s, y = 7;
    EACH { uint32_t t = 3 * x + 5 * y + a[i]; y = x - 2 * a[i] + 11; x = t; }
    return x | (uint64_t)y << 32;
}
// The last pointer is used after the loop
uint64_t F(length)(ARGS) {
    IN(u8);
    const u8 *end = a + n;
    uint32_t h = (uint32_t)s;
    while (a != end) h = h * 33 + *a++;
    return h + (uint64_t)(a - p) * 1000003;
}

// The pass must decline these
uint64_t F(no_xor)(ARGS) { IN(u8); uint32_t h = (uint32_t)s; EACH h = (h ^ a[i]) * 16777619u; return h; }
uint64_t F(no_modulo)(ARGS) {
    IN(u8);
    uint32_t x = s & 0xfff, y = 0;
    EACH { x = (x + a[i]) % 65521; y = (y + x) % 65521; }
    return x | (uint64_t)y << 32;
}
uint64_t F(no_exit)(ARGS) {
    IN(u8);
    uint32_t h = (uint32_t)s;
    EACH { if (a[i] == 3) break; h = h * 31 + a[i]; }
    return h;
}
uint64_t F(no_stride)(ARGS) { IN(u8); uint32_t h = (uint32_t)s; for (size_t i = 0; i + 1 < n; i += 2) h = h * 31 + a[i]; return h; }
uint64_t F(no_product)(ARGS) { IN(u32); uint32_t h = (uint32_t)s; EACH h = h * a[i] + 1; return h; }
uint64_t F(no_volatile)(ARGS) { IN(volatile u8); uint32_t h = (uint32_t)s; EACH h = h * 31 + a[i]; return h; }
uint64_t F(no_square)(ARGS) { IN(u32); OUT(u32); u32 t = (u32)s; EACH { t += a[i]; o[i] = t * t; } return t; }
uint64_t F(no_second)(ARGS) {
    IN(u32);
    OUT(u32);
    u32 t = (u32)s;
    for (size_t i = 0; i + 1 < n; ++i) { t += a[i]; o[i] = t; o[i + 1] = 5; }
    return t;
}
uint64_t F(no_vector)(ARGS) {
    IN(u8);
    uint32_t h = (uint32_t)s;
#pragma clang loop vectorize(disable)
    EACH h = h * 31 + a[i];
    return h;
}
