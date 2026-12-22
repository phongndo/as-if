// Compare each loop with the pass against the same loop without it: the result
// and every byte of the buffer that holds input and output.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t Loop(const uint8_t *, uint8_t *, size_t, uint64_t);
#define LOOPS(X) X(sum8, 1) X(sum16, 2) X(sum32, 4) X(sum64, 8) X(minus, 4) X(horner8, 1) \
    X(horner16, 2) X(horner, 4) X(horner64, 8) X(cascade32, 4) X(cascade64, 4) \
    X(late8, 1) X(late32, 4) X(first8, 1) X(first32, 4) X(first64, 8) X(lcg32, 4) \
    X(lcg64, 8) X(in_place, 4) X(delta, 4) X(pointers, 4) X(adler, 1) X(adler16, 1) \
    X(fletcher4, 4) X(rsync, 1) X(wal, 4) X(poly31, 1) X(djb2, 1) X(sdbm, 1) X(poly64, 8) \
    X(rolling, 1) X(digits, 1) X(tens, 1) X(twice, 1) X(mixed, 4) X(length, 1) X(no_xor, 1) X(no_modulo, 1) \
    X(no_exit, 1) X(no_stride, 1) X(no_product, 4) X(no_volatile, 1) X(no_square, 4) \
    X(no_second, 4) X(no_vector, 1)
#define DECLARE(f, w) Loop f##_plain, f##_pass;
LOOPS(DECLARE)
#define ROW(f, w) {#f, f##_plain, f##_pass, w},
static const struct { const char *name; Loop *plain, *pass; size_t width; } loops[] = {LOOPS(ROW)};

enum { COUNT = sizeof loops / sizeof *loops, BYTES = 1 << 14, RUNS = 6000, LONGEST = 700 };

static uint64_t next(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    return *s ^= *s << 17;
}

// Both ends of the buffer meet an unreadable page.
static uint8_t *area(void) {
    uint8_t *m = mmap(0, BYTES + 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED || mprotect(m, 4096, PROT_NONE) || mprotect(m + 4096 + BYTES, 4096, PROT_NONE)) exit(3);
    return m + 4096;
}

int main(void) {
    static uint64_t fill[BYTES / 8];
    uint8_t *a = area(), *b = area();
    uint64_t seed = 0x9e3779b97f4a7c15;
    unsigned long checks = 0, bad = 0;
    for (int j = 0; j < COUNT; ++j)
        for (unsigned k = 0; k < RUNS; ++k) {
            size_t w = loops[j].width, n = k < LONGEST ? k : next(&seed) % LONGEST, bytes = n * w;
            size_t room = BYTES - bytes, p = next(&seed) % (room + 1), d = next(&seed) % (room + 1);
            size_t near = next(&seed) % 80;
            switch (next(&seed) % 8) {
            case 0: p = room; break;
            case 1: p = 0; break;
            case 2: d = p; break;
            case 3: d = p + near; break;
            case 4: d = p - near; break;
            case 5: d = p + bytes; break;
            case 6: d = p - bytes; break;
            }
            if (next(&seed) & 1) p &= ~(size_t)7, d &= ~(size_t)7;
            if (d > room) d = d > BYTES ? 0 : room;
            unsigned kind = next(&seed) % 4;
            for (size_t i = 0; i < BYTES / 8; ++i)
                fill[i] = kind == 0 ? ~0ull : kind == 1 ? 0x8080808080808080u : next(&seed);
            memcpy(a, fill, BYTES);
            memcpy(b, fill, BYTES);
            uint64_t s = kind == 2 ? ~0ull : next(&seed);
            uint64_t x = loops[j].plain(a + p, a + d, n, s), y = loops[j].pass(b + p, b + d, n, s);
            ++checks;
            if ((x != y || memcmp(a, b, BYTES)) && bad++ < 10)
                printf("bad %s n %zu p %zu d %zu\n", loops[j].name, n, p, d);
        }
    printf("checks %lu bad %lu\n", checks, bad);
    return bad != 0;
}
