// Library calls retained by the LLVM pass use this MPFR reference.
// The expected comparison bits come from a separate integer calculation.
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "hypot-probes.h"

static float f32(uint32_t w) {
    float x;
    memcpy(&x, &w, sizeof x);
    return x;
}
static double f64(uint64_t w) {
    double x;
    memcpy(&x, &w, sizeof x);
    return x;
}

int main(void) {
    uint64_t x, y, z, t;
    unsigned idx, want, count = 0, wrong = 0;
    while (scanf("%u", &idx) == 1) {
        if (idx == UINT32_MAX) {
            if (scanf("%u", &want) != 1 || want != count || !count ||
                scanf("%u", &idx) != EOF || ferror(stdin) || wrong) return 1;
            printf("checked %u masks\n", count);
            return fflush(stdout) != 0;
        }
        if (scanf("%" SCNx64 " %" SCNx64 " %" SCNx64 " %" SCNx64 " %x",
                 &x, &y, &z, &t, &want) != 5) return 2;
        uint32_t got;
        if (idx < sizeof checks32 / sizeof *checks32)
            got = checks32[idx](f32(x), f32(y), f32(z), f32(t));
        else {
            unsigned i = idx - sizeof checks32 / sizeof *checks32;
            if (i >= sizeof checks64 / sizeof *checks64) return 2;
            got = checks64[i](f64(x), f64(y), f64(z), f64(t));
        }
        if (got != want && ++wrong <= 8)
            printf("probe=%u x=%" PRIx64 " y=%" PRIx64 " z=%" PRIx64
                   " t=%" PRIx64 " got=%02x want=%02x\n",idx,x,y,z,t,got,want);
        ++count;
    }
    return 2;
}
