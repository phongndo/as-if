// Time rows of linear recurrences. The loops are those of
// tests/kernels/lin_rec_cases.c, built by each compiler with and without the
// pass. The output is each row's final state, then every stored word.
#include <stdint.h>
#include <string.h>

#include "clock.h"

typedef uint64_t Loop(const uint8_t *, uint8_t *, size_t, uint64_t);
#define LOOPS(X) X(sum8) X(sum16) X(sum32) X(sum64) X(first32) X(horner) X(lcg32) \
    X(adler) X(adler16) X(fletcher4) X(wal) X(poly31) X(rolling) \
    X(digits) X(poly64) X(cascade32) X(cascade64) X(horner8) X(horner64) X(lcg64)
#define HANDS(X) X(sum8) X(sum16) X(sum32) X(sum64) X(adler) X(wal) X(poly31)
#define ARMS(f, t) f##_stock_##t, f##_pass_##t, f##_gcc_##t
#define DECLARE(f) Loop ARMS(f, v1), ARMS(f, v3), ARMS(f, v5);
#define DECLARE_HAND(f) Loop f##_hand_v3, f##_hand_v5;
LOOPS(DECLARE)
HANDS(DECLARE_HAND)
#define ROW(f) {#f, {{ARMS(f, v1)}, {ARMS(f, v3)}, {ARMS(f, v5)}}},
static const struct { const char *name; Loop *arm[3][3]; } loops[] = {LOOPS(ROW)};
#define ROW_HAND(f) {#f, {0, f##_hand_v3, f##_hand_v5}},
static const struct { const char *name; Loop *arm[3]; } hands[] = {HANDS(ROW_HAND)};

void linrec_inputs(uint8_t *p, size_t n, uint32_t seed) {
    seed |= 1;
    for (size_t i = 0; i < n; ++i) {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        p[i] = (uint8_t)(seed >> 9);
    }
}

// arm 0 stock, 1 pass, 2 gcc, 3 hand. A row has n elements and `bytes` bytes.
// Returns 0 for an unknown loop.
uint64_t linrec_measure(const char *name, int target, int arm, const uint8_t *p, uint8_t *out,
                        size_t n, size_t bytes, size_t rows, size_t reps) {
    Loop *f = 0;
    if (arm == 3) {
        for (size_t i = 0; i < sizeof hands / sizeof *hands; ++i)
            if (!strcmp(name, hands[i].name)) f = hands[i].arm[target];
    } else {
        for (size_t i = 0; i < sizeof loops / sizeof *loops; ++i)
            if (!strcmp(name, loops[i].name)) f = loops[i].arm[target][arm];
    }
    if (!f) return 0;
    uint8_t *d = out + rows * 8;
    uint64_t begin = ns();
    for (size_t r = 0; r < reps; ++r)
        for (size_t k = 0; k < rows; ++k) {
            uint64_t s = f(p + k * bytes, d + k * bytes, n, k * 0x9e3779b97f4a7c15u);
            memcpy(out + k * 8, &s, 8);
        }
    return ns() - begin;
}
