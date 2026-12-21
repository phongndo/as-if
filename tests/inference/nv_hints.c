/* Replace the prefetch calls in a temporary copy of the header.
 * A dropped hint or a wrong but readable address need not affect any
 * output. Observe source addresses, including partial tiles. Linked
 * uninstrumented instruction checks are a separate experiment. */
#include "x86_64/nv_q8_scale.h"
#include <stdio.h>

enum { LIMIT = 4 * 64 * (29 / 4) };
static const uint8_t *logbook[LIMIT];
static size_t seen;

static void wrong(void) {
    fprintf(stderr, "wrong hint at %zu observations\n", seen);
    exit(2);
}

static void observe_hint(const uint8_t *address, int write, int locality) {
    if (seen >= LIMIT || write || locality != 3)
        wrong();
    logbook[seen++] = address;
}

#include "observed.h"

static void check(const uint8_t *base, size_t groups, size_t tiles, AsIfNVHint hint) {
    size_t pos = 0;
    for (size_t t = 0; t < tiles; t++) {
        size_t target = t + 2 < tiles ? t + 2 : t;
        const uint8_t *start = base + 144 * groups * target;
        if (hint == ASIF_HINT_COVER) {
            /* Independently enumerate every intersecting line. Require
             * the address itself to be inside the tile as well. */
            const uint8_t *end = start + 144 * groups;
            for (uintptr_t line = (uintptr_t)start / 64; line <= (uintptr_t)(end - 1) / 64; line++) {
                if (pos >= seen || logbook[pos] < start || logbook[pos] >= end ||
                    (uintptr_t)logbook[pos] / 64 != line)
                    wrong();
                ++pos;
            }
        } else {
            size_t hints = hint == ASIF_HINT_PAIR ? 2 : 3;
            for (size_t i = 0; i < hints * groups; i++) {
                if (pos >= seen || logbook[pos] != start + 144 * (i / hints) + 64 * (i % hints))
                    wrong();
                ++pos;
            }
        }
    }
    if (seen != pos)
        wrong();
}

int main(void) {
    _Alignas(64) static uint8_t raw[36 * 64 * 29 + 64], x[68 * 64];
    float y[29];
    size_t totals[3] = {0};
    for (size_t groups = 1; groups <= 64; groups++) {
        for (size_t rows = 1; rows <= 29; rows++) {
            const uint8_t *start = raw + (groups * 13 + rows * 7) % 64;
            for (int mode = 0; mode < 3; mode++) {
                seen = 0;
                if (!asif_nv_hinted(start, 36 * groups * rows, x, 68 * groups, y, rows, mode))
                    return 3;
                check(start, groups, rows / 4, mode);
                totals[mode] += seen;
            }
        }
    }
    printf("NV Q8 hint addresses %zu %zu %zu\n", totals[0], totals[1], totals[2]);
    return 0;
}
