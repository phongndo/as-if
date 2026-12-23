/* Natural numbers of n 64-bit limbs, least limb first. An array that a function writes is the first
 * argument, and it differs from the others. */
#ifndef ASIF_MATH64_LIMBS_H
#define ASIF_MATH64_LIMBS_H

#include "base.h"

/* r = a. */
static inline void asif_m64_copy(uint64_t *r, const uint64_t *a, asif_m64_size n) {
    for (asif_m64_size i = 0; i < n; i++) r[i] = a[i];
}

/* r = r * c modulo 2^(64n). Returns the limb that is carried out. */
static inline uint64_t asif_m64_mul_limb(uint64_t *r, asif_m64_size n, uint64_t c) {
    uint64_t carry = 0;
    for (asif_m64_size i = 0; i < n; i++) {
        unsigned __int128 t = (unsigned __int128)r[i] * c + carry;
        r[i] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
    }
    return carry;
}

/* r = floor(r / d) for d > 0. Returns the remainder. */
static inline uint64_t asif_m64_div_limb(uint64_t *r, asif_m64_size n, uint64_t d) {
    uint64_t rest = 0;
    for (asif_m64_size i = 0; i < n; i++) {
        unsigned __int128 t = (unsigned __int128)rest << 64 | r[n - 1 - i];
        r[n - 1 - i] = (uint64_t)(t / d);
        rest = (uint64_t)(t % d);
    }
    return rest;
}

/* The same for a size. */
static inline void asif_m64_div_size(uint64_t *r, asif_m64_size n, asif_m64_size d) {
    asif_m64_div_limb(r, n, (uint64_t)d);
}

/* r = r + a modulo 2^(64n). Returns the carry. */
static inline uint64_t asif_m64_add(uint64_t *r, const uint64_t *a, asif_m64_size n) {
    uint64_t carry = 0;
    for (asif_m64_size i = 0; i < n; i++) {
        unsigned __int128 t = (unsigned __int128)r[i] + a[i] + carry;
        r[i] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
    }
    return carry;
}

/* r = r - a modulo 2^(64n). Returns 1 if a > r, and else 0. */
static inline uint64_t asif_m64_sub(uint64_t *r, const uint64_t *a, asif_m64_size n) {
    uint64_t borrow = 0;
    for (asif_m64_size i = 0; i < n; i++) {
        unsigned __int128 t = (unsigned __int128)r[i] - a[i] - borrow;
        r[i] = (uint64_t)t;
        borrow = (uint64_t)(t >> 64) & 1;
    }
    return borrow;
}

/* r = floor(r / 2^s). */
static inline void asif_m64_shr(uint64_t *r, asif_m64_size n, uint32_t s) {
    asif_m64_size q = s / 64;
    uint32_t b = s % 64;
    for (asif_m64_size i = 0; i < n; i++) {
        uint64_t low = i + q < n ? r[i + q] : 0;
        uint64_t high = i + q + 1 < n ? r[i + q + 1] : 0;
        r[i] = b == 0 ? low : low >> b | high << (64 - b);
    }
}

/* r = a * b, with 2n limbs in r and n limbs in a and b. */
static inline void asif_m64_mul(uint64_t *r, const uint64_t *a, const uint64_t *b, asif_m64_size n) {
    for (asif_m64_size i = 0; i < 2 * n; i++) r[i] = 0;
    for (asif_m64_size i = 0; i < n; i++) {
        uint64_t carry = 0;
        for (asif_m64_size j = 0; j < n; j++) {
            unsigned __int128 t = (unsigned __int128)a[i] * b[j] + r[i + j] + carry;
            r[i + j] = (uint64_t)t;
            carry = (uint64_t)(t >> 64);
        }
        r[i + n] = carry;
    }
}

#endif
