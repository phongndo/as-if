/* The pseudorandom inputs and the digest of the device test of kernels/ptx, for the device and for
 * the CPU. See docs/ptx.md.
 *
 * The inputs of number i < 10^9 of a function that CORE-MATH has are those of core_math64.c with the
 * seed of core_math64.py: uniform words, and words with an exponent near that of 1. */
#ifndef ASIF_PTX64_INPUTS_H
#define ASIF_PTX64_INPUTS_H

#include <stdint.h>
#include <string.h>

#define ASIF_SEED 20261223ull
#define ASIF_GOLDEN 0x9e3779b97f4a7c15ull

/* The arguments as words. Those that a function does not have are 0. */
typedef struct asif_input {
    uint64_t x, y, z;
} asif_input;

static inline uint64_t asif_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

static inline double asif_real(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static inline uint64_t asif_word(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline float asif_real32(uint64_t w) { uint32_t u = (uint32_t)w; float x; memcpy(&x, &u, 4); return x; }
static inline uint64_t asif_word32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }

static inline uint64_t asif_window(uint64_t u, uint64_t kind, uint64_t low, uint64_t near) {
    if (kind == 0) return u;
    uint64_t e = kind == 1 ? 1023 - low + (u >> 52) % near : 1023 - 64 + (u >> 52) % 128;
    return (u & 0x800fffffffffffffull) | e << 52;
}

static inline uint64_t asif_window32(uint32_t u, uint64_t kind) {
    if (kind == 0) return u;
    uint32_t e = kind == 1 ? 127 - 4 + (u >> 23) % 8 : 127 - 32 + (u >> 23) % 64;
    return (u & 0x807fffff) | e << 23;
}

static inline asif_input asif_unary64(uint64_t i) {
    uint64_t u = asif_mix(ASIF_SEED + i * ASIF_GOLDEN);
    return (asif_input){asif_window(u, i % 3, 20, 32), 0, 0};
}

static inline asif_input asif_binary64(uint64_t i) {
    uint64_t u = asif_mix(ASIF_SEED + i * ASIF_GOLDEN), v = asif_mix(u + ASIF_GOLDEN);
    return (asif_input){asif_window(u, i % 3, 4, 8), asif_window(v, i / 3 % 3, 4, 8), 0};
}

static inline asif_input asif_binary32(uint64_t i) {
    uint64_t u = asif_mix(ASIF_SEED + i * ASIF_GOLDEN);
    return (asif_input){asif_window32((uint32_t)u, i % 3), asif_window32((uint32_t)(u >> 32), i / 3 % 3), 0};
}

/* A quarter of the inputs of fma has z next to -x * y, where almost all bits cancel. */
static inline asif_input asif_ternary64(uint64_t i) {
    asif_input a = asif_binary64(i);
    uint64_t w = asif_mix(asif_mix(asif_mix(ASIF_SEED + i * ASIF_GOLDEN) + ASIF_GOLDEN) + ASIF_GOLDEN);
    double p = -(asif_real(a.x) * asif_real(a.y));
    a.z = i % 4 == 3 && p == p ? asif_word(p) ^ (w >> (w % 64)) >> 1 : asif_window(w, i / 9 % 3, 4, 8);
    return a;
}

static inline asif_input asif_ternary32(uint64_t i) {
    asif_input a = asif_binary32(i);
    uint32_t w = (uint32_t)asif_mix(asif_mix(ASIF_SEED + i * ASIF_GOLDEN) + ASIF_GOLDEN);
    float p = -(asif_real32(a.x) * asif_real32(a.y));
    a.z = i % 4 == 3 && p == p ? asif_word32(p) ^ (w >> (w % 32)) >> 1 : asif_window32(w, i / 9 % 3);
    return a;
}

/* Two NaNs count as equal. */
static inline uint64_t asif_canonical64(uint64_t w) {
    return (w << 1) > 0xffe0000000000000ull ? 0x7ff8000000000000ull : w;
}
static inline uint64_t asif_canonical32(uint64_t w) {
    return (w & 0x7fffffff) > 0x7f800000 ? 0x7fc00000 : w;
}

/* The digest of a set of inputs is the sum of this number over them, modulo 2^64. */
static inline uint64_t asif_digest(asif_input a, uint64_t w) {
    return asif_mix(asif_mix(asif_mix(asif_mix(a.z) + a.y) + a.x) + w);
}

#endif
