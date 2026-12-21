/* Replace the two prefetch calls in a temporary copy of the header.
 * A dropped hint or a wrong but readable address need not affect a single
 * output. This test observes source addresses, including partial tiles.
 * Linked uninstrumented instruction checks are a separate experiment. */
#include "x86_64/nv_q8_scale.h"
#include <stdio.h>

static const uint8_t *start;
static size_t groups, rows, seen, total;

static void observe_hint(const uint8_t *address, int write, int locality) {
    /* Independent linear cursor over each target four-row tile. */
    size_t tile = seen / (2 * groups);
    size_t target = tile + 2 < rows / 4 ? tile + 2 : tile;
    size_t pair = seen / 2 % groups;
    size_t offset = (groups * target + pair) * 144 + seen % 2 * 64;
    if (tile >= rows / 4 || offset >= rows * groups * 36 || write || locality != 3 ||
        address != start + offset) {
        fprintf(stderr, "wrong hint %zu at %zu rows, %zu groups\n", seen, rows, groups);
        exit(2);
    }
    seen++;
}

#include "observed.h"

int main(void) {
    static uint8_t raw[36 * 64 * 29 + 64], x[68 * 64];
    float y[29];
    for (groups = 1; groups <= 64; groups++) {
        for (rows = 1; rows <= 29; rows++) {
            start = raw + (groups * 13 + rows * 7) % 64;
            seen = 0;
            if (!asif_nv_q8_stream(start, 36 * groups * rows, x, 68 * groups, y, rows) ||
                seen != 2 * groups * (rows / 4))
                return 3;
            total += seen;
        }
    }
    printf("NV Q8 hint addresses %zu\n", total);
    return 0;
}
