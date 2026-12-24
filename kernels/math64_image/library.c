/* The 38 functions of kernels/math64 as one object, for the proofs about its machine code.
 *
 * The headers are included as they are. boundary.h says which helpers stay out of line. */
#include <float.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "boundary.h"

/* The three imports. The headers call through these slots, which the loader fills before any call:
 * the image has no stubs. The slots are the only relocated words. They are `weak`, because Clang
 * would else read the constant and make a direct call, which needs a stub. */
#define ASIF_M64_SLOT __attribute__((weak, visibility("hidden")))
ASIF_M64_SLOT void *(*const asif_m64_slot_calloc)(size_t, size_t) = calloc;
ASIF_M64_SLOT void (*const asif_m64_slot_free)(void *) = free;
ASIF_M64_SLOT __attribute__((noreturn)) void (*const asif_m64_slot_abort)(void) = abort;
#define calloc (*asif_m64_slot_calloc)
#define free (*asif_m64_slot_free)
#define abort (*asif_m64_slot_abort)

/* The headers write `static inline` and `static const`. Without these words a function has external
 * linkage, and one that boundary.h does not declare is inlined into every caller. */
#define static
#define inline __attribute__((always_inline))

#include "../math64/acos.h"
#include "../math64/acosh.h"
#include "../math64/acospi.h"
#include "../math64/asin.h"
#include "../math64/asinh.h"
#include "../math64/asinpi.h"
#include "../math64/atan2f.h"
#include "../math64/atan2.h"
#include "../math64/atan.h"
#include "../math64/atanh.h"
#include "../math64/atanpi.h"
#include "../math64/cbrt.h"
#include "../math64/cos.h"
#include "../math64/cosh.h"
#include "../math64/cospi.h"
#include "../math64/exp10.h"
#include "../math64/exp2.h"
#include "../math64/exp.h"
#include "../math64/expm1.h"
#include "../math64/fmaf.h"
#include "../math64/fma.h"
#include "../math64/fmodf.h"
#include "../math64/fmod.h"
#include "../math64/hypotf.h"
#include "../math64/hypot.h"
#include "../math64/log10.h"
#include "../math64/log1p.h"
#include "../math64/log2.h"
#include "../math64/log.h"
#include "../math64/powf.h"
#include "../math64/pow.h"
#include "../math64/rsqrt.h"
#include "../math64/sin.h"
#include "../math64/sinh.h"
#include "../math64/sinpi.h"
#include "../math64/tan.h"
#include "../math64/tanh.h"
#include "../math64/tanpi.h"

#undef static
#undef inline

/* The two divisions that Clang calls for a dividend of 128 bits. All divisors in the headers have
 * 64 bits, so `d1`, the high half of the divisor, is 0 and does not count. */
typedef unsigned __int128 asif_m64_u128;
#define ASIF_M64_DIVISION __attribute__((ASIF_M64_INTERNAL))

#if defined(__x86_64__)
/* a / d for d > 0, with the remainder in *r. Two steps of 128 by 64 bits, and no quotient of a
 * step has more than 64 bits. */
static inline __attribute__((always_inline)) asif_m64_u128 asif_m64_divide(asif_m64_u128 a,
                                                                           uint64_t d,
                                                                           uint64_t *r) {
    uint64_t h = (uint64_t)(a >> 64), l = (uint64_t)a, q1, q0, t;
    __asm__("divq %4" : "=a"(q1), "=d"(t) : "0"(h), "1"((uint64_t)0), "r"(d) : "cc");
    __asm__("divq %4" : "=a"(q0), "=d"(*r) : "0"(l), "1"(t), "r"(d) : "cc");
    return (asif_m64_u128)q1 << 64 | q0;
}
#else
/* The same. The first step fits a division of 64 bits, and the second one goes bit by bit: it is
 * slow and has a short proof. */
static inline __attribute__((always_inline)) asif_m64_u128 asif_m64_divide(asif_m64_u128 a,
                                                                           uint64_t d,
                                                                           uint64_t *r) {
    uint64_t h = (uint64_t)(a >> 64), l = (uint64_t)a, t = h % d;
    for (uint32_t i = 0; i < 64; i++) {
        /* t < d. The high bits of l are the rest of a, and the i low ones are the quotient. */
        uint64_t out = t >> 63;
        t = t << 1 | l >> 63;
        l = l << 1;
        if (out != 0 || t >= d) {
            t = t - d;
            l = l | 1;
        }
    }
    *r = t;
    return (asif_m64_u128)(h / d) << 64 | l;
}
#endif

ASIF_M64_DIVISION asif_m64_u128 __udivti3(asif_m64_u128 a, asif_m64_u128 d) {
    uint64_t r;
    return asif_m64_divide(a, (uint64_t)d, &r);
}

ASIF_M64_DIVISION asif_m64_u128 __umodti3(asif_m64_u128 a, asif_m64_u128 d) {
    uint64_t r;
    asif_m64_divide(a, (uint64_t)d, &r);
    return r;
}

#if defined(__aarch64__)
/* 16 bytes behind the last instruction, as x86.ld adds them on x86-64. A decoder that looks at this
 * many bytes then stays inside of the text. Nothing comes here. */
__attribute__((naked, used, visibility("hidden"))) void asif_m64_end(void) {
    __asm__("brk #0\n brk #0\n brk #0\n brk #0");
}
#endif
