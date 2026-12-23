// row_nest RUNS SEED MOST: every nest with the pass against the same nest without it, on equal
// memory. All bytes and the return value must be equal. A word may be another NaN: LLVM leaves
// its sign and payload open. Buffers are apart, or anywhere in one arena between unreadable pages.
#define _GNU_SOURCE
#include <math.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef double Nest(const void *, const void *, const void *, void *, long, long, long, double);
// X(name, bytes of an output element, are they integers, does the nest use all of a)
#define X(f, size, whole, tight) Nest f##_plain, f##_pass;
#include "nests.h"
#undef X
static const struct { const char *name; Nest *plain, *pass; int size, whole, tight; } nests[] = {
#define X(f, size, whole, tight) {#f, f##_plain, f##_pass, size, whole, tight},
#include "nests.h"
};
enum { COUNT = sizeof nests / sizeof *nests, ARENA = 1 << 18, PAGE = 4096 };

static uint64_t state;
static uint64_t next(void) {
    uint64_t x = state += 0x9e3779b97f4a7c15;
    x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9;
    x = (x ^ x >> 27) * 0x94d049bb133111eb;
    return x ^ x >> 31;
}

static float word(int kind) {
    uint32_t u = (uint32_t)next();
    float f;
    switch (kind) {
    case 0: return (float)(int32_t)u * 0x1p-31f;
    case 1: // many binades
        u = (u & 0x807fffff) | (uint32_t)(100 + next() % 56) << 23;
        break;
    case 2: // subnormal words and products
        u = (u & 0x807fffff) | (next() % 8 ? (uint32_t)(next() % 60) << 23 : 0);
        break;
    case 3: // infinities and zeros
        if (next() % 64 == 0) u = (u & 0x80000000) | 0x7f800000;
        else if (next() % 32 == 0) u &= 0x80000000;
        else u = (u & 0x807fffff) | (uint32_t)(120 + next() % 16) << 23;
        break;
    default: break; // any word
    }
    memcpy(&f, &u, 4);
    return f;
}

static long nans;
static int same(const void *p, const void *q, int size, int whole) {
    if (!memcmp(p, q, (size_t)size)) return 1;
    if (whole) return 0;
    double x, y;
    if (size == 8) {
        memcpy(&x, p, 8), memcpy(&y, q, 8);
    } else {
        float f, g;
        memcpy(&f, p, 4), memcpy(&g, q, 4);
        x = f, y = g;
    }
    if (!isnan(x) || !isnan(y)) return 0;
    ++nans;
    return 1;
}

static char where[200];
static void fault(int n) {
    (void)n;
    if (write(1, where, strlen(where)) < 0) _exit(138);
    _exit(139);
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    long runs = atol(argv[1]), most = atol(argv[3]), checks = 0, overlaps = 0;
    state = (uint64_t)atol(argv[2]) * 1000003;
    signal(SIGSEGV, fault);
    unsigned char *map = mmap(0, ARENA + 2 * PAGE, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    unsigned char *arena = map + PAGE, *image = malloc(ARENA), *plain = malloc(ARENA);
    if (map == MAP_FAILED || mprotect(arena, ARENA, PROT_READ | PROT_WRITE) || !image || !plain) return 3;
    for (int f = 0; f < COUNT; f++)
        for (long r = 0; r < runs; r++) {
            const char *name = nests[f].name;
            long size = nests[f].size, overlap = r % 2, kind = r % 5;
            long m = (long)(next() % (uint64_t)(r % 4 ? most : 20)), n = (long)(next() % (uint64_t)(r % 3 ? most : 20));
            if (!strcmp(name, "tiny")) n += 9;
            long k = n + (next() % 2 ? 0 : (long)(next() % 8));
            // No nest reads or writes more than this.
            long in = 2 * ((m > n ? m : n) + 1) * (k + 1) * size, vec = 8 * (m + n + 1) * (k + 1), out = 8 * (m + 1) * (k + 3);
            if (in + 2 * vec + out > ARENA) { r--; continue; }
            for (long i = 0; i < ARENA; i += 8) {
                union { double d; float f[2]; } u;
                if (size == 8 && kind != 4) u.d = word((int)kind);
                else u.f[0] = word((int)kind), u.f[1] = word((int)kind);
                memcpy(image + i, &u, 8);
            }
            unsigned char *a, *b, *c, *y;
            if (overlap) {
#define ANYWHERE(bytes) (arena + (long)(next() % (uint64_t)(ARENA - (bytes))) / size * size)
                a = ANYWHERE(in + out), b = ANYWHERE(vec), c = ANYWHERE(vec);
                long near = ((long)(next() % 9) - 4) * size;
                switch (next() % 5) {
                case 0: y = a + (long)(next() % (uint64_t)(in + 1)) / size * size; break;
                case 1: y = a + m * k * size + near; break;
                case 2: y = a - m * size + near; break;
                case 3: y = b + near; break; // each row changes an element that all rows read
                default: y = b + ((long)(next() % (uint64_t)(2 * n + 9)) - n - 4) * size;
                }
                if (y < arena || y + out > arena + ARENA) y = ANYWHERE(out);
                overlaps++;
            } else {
                // The last element of a lies before the unreadable page.
                y = arena, b = arena + out, c = b + vec;
                a = arena + ARENA - (nests[f].tight ? m * n * size : in);
            }
            double z = word(0);
            // The source never reads it. A fault shows a load that came too early.
            if (z <= 0 && !strcmp(name, "guarded")) a = map;
#define RUN(build) \
    (snprintf(where, sizeof where, "%s %s: fault, m %ld n %ld k %ld run %ld\n", name, #build, m, n, k, r), \
     memcpy(arena, image, ARENA), nests[f].build(a, b, c, y, m, n, k, z))
            double p = RUN(plain);
            memcpy(plain, arena, ARENA);
            double q = RUN(pass);
            int ok = same(&p, &q, 8, 0);
            if (memcmp(arena, plain, ARENA))
                for (long i = 0; i < ARENA; i += size) ok &= same(arena + i, plain + i, (int)size, nests[f].whole);
            checks++;
            if (!ok) {
                printf("%s differs: m %ld n %ld k %ld overlap %ld kind %ld run %ld\n", name, m, n, k, overlap, kind, r);
                return 1;
            }
        }
    printf("%d nests, %ld checks, %ld with overlap, bad 0, other NaN %ld\n", COUNT, checks, overlaps, nans);
    return 0;
}
