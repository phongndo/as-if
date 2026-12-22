// Compare each loop with the pass against the same loop without it, and print
// words for the independent reference in exact_reduce.py.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef double Loop(const uint8_t *, const uint8_t *, uint32_t, double);
#define LOOPS(X) X(sum_d) X(sum_f) X(from) X(from_f) X(minus_zero) X(square_d) \
    X(square_f) X(square_i) X(power) X(words) X(dot_f) X(dot_i) X(less) X(count_d) \
    X(count_f) X(absolute) X(cosine) X(moments) X(rows) X(mixed) X(saturate) \
    X(cancel) X(wide) X(twice)
#define DECLARE(f) Loop f##_plain, f##_exact;
LOOPS(DECLARE)
#define ROW(f) {#f, f##_plain, f##_exact},
static const struct { const char *name; Loop *plain, *exact; } loops[] = {LOOPS(ROW)};

enum { COUNT = sizeof loops / sizeof *loops, BYTES = 1 << 18 };

static uint32_t next(uint32_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 17;
    return *s ^= *s << 5;
}

// Inputs end at an unreadable page.
static uint8_t *area(void) {
    uint8_t *p = mmap(0, BYTES + 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || mprotect(p + BYTES, 4096, PROT_NONE)) exit(3);
    return p + BYTES;
}

enum { KINDS = 8 };

// Kind 6 climbs past 2^24 in odd steps and returns within one chunk of 4,096.
// Kind 7 starts small, so that only a later chunk is refused.
static uint8_t byte(int kind, uint32_t r, uint32_t i, int second) {
    switch (kind) {
    case 0: return r;
    case 1: return 255;
    case 2: return r % 21 - 10;
    case 3: return r & 1 ? 127 : 128;
    case 4: return 0;
    case 6: return !second ? (i < 512 ? 61 : 127) : i / 2048 % 2 ? 129 : 127;
    case 7: return second ? 0 : i < 4096 ? r & 15 : 255 - (r & 3);
    default: return 128;
    }
}

int main(void) {
    static const double starts[] = {0.0, -0.0, 0.5, 3.0, -7.0, 16777216.0, 16777215.0,
        -16777216.0, 9007199254740992.0, 9007199254740991.0, -9007199254740990.0, 1e30,
        0x1p63, -0x1p63, __builtin_inf(), __builtin_nan("")};
    static const uint32_t sizes[] = {4095, 4096, 4097, 8192, 65535, 65536, 65537, 131073, BYTES};
    uint8_t *ae = area(), *be = area();
    uint32_t seed = 0x9e3779b9;
    unsigned long checks = 0, bad = 0;
    for (int kind = 0; kind < KINDS; ++kind)
        for (uint32_t k = 0; k < 500; ++k) {
            uint32_t n = k < 200 ? k : k < 491 ? next(&seed) % 9000 : sizes[k - 491];
            uint8_t *a = ae - n, *b = be - n;
            for (uint32_t i = 0; i < n; ++i) {
                a[i] = byte(kind, next(&seed) >> 7, i, 0);
                b[i] = byte(kind == 1 ? 4 : kind, next(&seed) >> 7, i, 1);
            }
            double z = starts[k % (sizeof starts / sizeof *starts)];
            for (int j = 0; j < COUNT; ++j) {
                double x = loops[j].plain(a, b, n, z), y = loops[j].exact(a, b, n, z);
                ++checks;
                if (memcmp(&x, &y, sizeof x) && !(x != x && y != y)) {
                    if (bad++ < 10)
                        printf("bad %s kind %d n %u start %a: %a %a\n", loops[j].name, kind, n, z, x, y);
                }
            }
        }
    printf("checks %lu bad %lu\n", checks, bad);
    return bad != 0;
}
