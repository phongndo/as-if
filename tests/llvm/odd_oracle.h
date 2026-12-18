#ifndef AS_IF_ODD_ORACLE_H
#define AS_IF_ODD_ORACLE_H

#include <stdint.h>

/* Reference independent of all host floating operations and of the
 * directed-rounding construction. The smallest BF16 product is 2^-266
 * and the largest finite one is below 2^256, so 522 bits suffice. */
typedef unsigned _BitInt(576) exact_uint;

static inline uint16_t exact_fma(int bf, uint16_t a, uint16_t b, uint16_t c) {
    const unsigned k = bf ? 7 : 10, q = bf ? 133 : 24;
    const unsigned unit = 1u << k, inf = bf ? 0x7f80 : 0x7c00;
    const unsigned nan = inf + unit / 2;
    unsigned x = a & 0x7fff, y = b & 0x7fff, z = c & 0x7fff;
    unsigned sp = (a ^ b) & 0x8000, sc = c & 0x8000;
    if (x > inf || y > inf || z > inf) return nan;
    if (x == inf || y == inf) {
        if (x == 0 || y == 0 || (z == inf && sp != sc)) return nan;
        return sp | inf;
    }
    if (z == inf) return c;
    unsigned ex = x >> k, ey = y >> k, ez = z >> k;
    unsigned mx = (x % unit) + (ex ? unit : 0);
    unsigned my = (y % unit) + (ey ? unit : 0);
    unsigned mz = (z % unit) + (ez ? unit : 0);
    exact_uint p = (exact_uint)(mx * my) << ((ex ? ex - 1 : 0) + (ey ? ey - 1 : 0));
    exact_uint d = (exact_uint)mz << (q + (ez ? ez - 1 : 0));
    if (sp != sc && p == d) return 0;
    unsigned sign = p >= d ? sp : sc;
    exact_uint mag = sp == sc ? p + d : p >= d ? p - d : d - p;
    if (mag == 0) return sign;
    unsigned top = 575 - __builtin_clzg(mag);
    unsigned shift = top > q + k ? top - k : q;
    unsigned keep = (unsigned)(mag >> shift);
    exact_uint rem = mag - ((exact_uint)keep << shift);
    exact_uint midpoint = (exact_uint)1 << (shift - 1);
    unsigned code = ((shift - q) << k) + keep;
    code += rem > midpoint || (rem == midpoint && (keep & 1));
    return sign | (code < inf ? code : inf);
}

/* Check quiet results and payload origin on the tested x86 target. */
static inline int agrees(int bf, uint16_t got, uint16_t expected,
                         uint16_t a, uint16_t b, uint16_t c) {
    unsigned inf = bf ? 0x7f80 : 0x7c00, quiet = bf ? 0x40 : 0x200;
    if ((expected & 0x7fffu) <= inf) return got == expected;
    unsigned m = got & 0x7fffu;
    if (m <= inf || !(m & quiet)) return 0;
    return m == inf + quiet || m == ((a & 0x7fffu) | quiet) ||
           m == ((b & 0x7fffu) | quiet) || m == ((c & 0x7fffu) | quiet);
}
#endif
