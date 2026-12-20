// Each bit of a probe reports one LLVM predicate in numerical encoding order.
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern float candidate(unsigned index, float);
struct test {
    const char *name;
    unsigned start, mode, count;
};
#include "cases.h"

static float from_word(uint32_t w) {
    float x;
    memcpy(&x, &w, sizeof x);
    return x;
}

static uint32_t mask(float y, float c) {
    unsigned relation = isnan(y) || isnan(c) ? 8 : y == c ? 1 : y > c ? 2 : 4;
    unsigned out = 0;
    for (unsigned i = 0; i < 16; ++i)
        out |= (unsigned)((i & relation) != 0) << i;
    return out;
}

int main(void) {
    uint64_t count = 0;
    unsigned total = 0;
    for (unsigned i = 0; i < sizeof cases / sizeof *cases; ++i) {
        struct test t = cases[i];
        unsigned wrong = 0;
        for (unsigned j = 0; j < t.count; ++j) {
            uint32_t x, ref;
            if (scanf("%" SCNx32 " %" SCNx32, &x, &ref) != 2)
                return 2;
            float y = from_word(ref);
            // Distinguish RN32(1/sqrt(x)) from 1/RN32(sqrt(x)).
            if (t.mode == 2) y = 1.0f / (1.0f + y);
            if (t.mode == 3) y = 1.0f / sqrtf(from_word(x));
            for (unsigned k = 0; k < sizeof thresholds / sizeof *thresholds; ++k) {
                uint32_t got = probe[t.start + k](from_word(x));
                uint32_t want = mask(y, from_word(thresholds[k]));
                if (got != want && ++wrong <= 4)
                    printf("%s x=%08x y=%a c=%08x got=%04x want=%04x\n",
                           t.name, x, y, thresholds[k], got, want);
                ++count;
            }
        }
        if (wrong) printf("%s wrong=%u\n", t.name, wrong);
        total += wrong;
    }
    uint32_t extra;
    if (scanf("%" SCNx32, &extra) != EOF || ferror(stdin))
        return 2;
    printf("comparison masks=%" PRIu64 " wrong=%u\n", count, total);
    return total != 0;
}
