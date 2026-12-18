#include "odd_oracle.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void shape_fn(const uint16_t *, const uint16_t *, const uint16_t *, uint16_t *);
struct shape {
    const char *name;
    shape_fn *call;
    unsigned bf, n;
};
#ifdef BFONE
#include "bfone-shapes.h"
#define LABEL "bfone"
#else
#include "odd-shapes.h"
#define LABEL "odd"
#endif

static uint32_t state = 0x3b1dcff1;
static uint16_t next(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return (uint16_t)state;
}

int main(void) {
    unsigned fail = 0, total = 0;
    for (size_t i = 0; i < sizeof shapes / sizeof *shapes; ++i) {
        const struct shape *s = &shapes[i];
        unsigned one = s->bf ? 0x3f80 : 0x3c00;
        uint16_t a[64], b[64], c[64], d[66];
        int bad = 0;
        for (int j = 0; j < 1024; ++j) {
            for (unsigned k = 0; k < s->n; ++k) {
                a[k] = next();
                b[k] = next();
                c[k] = next();
                if (j < 256) {
                    uint16_t x = (uint16_t)((j + k) & 127);
                    switch (j % 4) {
                    case 0: a[k] = x; b[k] = one; c[k] = 0; break;
                    case 1: a[k] = one; b[k] = x; c[k] = 0; break;
                    case 2: a[k] = 0; b[k] = one; c[k] = x; break;
                    case 3: a[k] = s->bf ? 0x3fc0 : 0x6e00; b[k] = one + 3; c[k] = x; break;
                    }
                }
            }
            memset(d, 0xab, sizeof d);
            s->call(a, b, c, d + 1);
            if (d[0] != 0xabab || d[s->n + 1] != 0xabab) abort();
            for (unsigned k = 0; k < s->n; ++k) {
                uint16_t r = exact_fma(s->bf, a[k], b[k], c[k]);
                total++;
                if (agrees(s->bf, d[k + 1], r, a[k], b[k], c[k])) continue;
                ++fail;
                if (bad++) continue;
                fprintf(stderr, "%s lane %u: %04x %04x %04x expected=%04x got=%04x\n",
                        s->name, k, a[k], b[k], c[k], r, d[k + 1]);
            }
        }
    }
    printf(LABEL " shapes: %zu programs, %u triples, %u failures\n",
           sizeof shapes / sizeof *shapes, total, fail);
    return fail != 0;
}
