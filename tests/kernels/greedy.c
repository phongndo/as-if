/* Exercise the decision and rollback interfaces independently of the
 * model. All rows are finite. The reference walks scores in ID order. */
#define _GNU_SOURCE
#include "../../experiments/greedy/verify.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

enum { width = 32, limit = 8 };
static unsigned checks, rejected, halted, full;
static uint32_t seed = 0xf97d136e;

static uint32_t next(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static int strict(const float *s, int n) {
    int win = 0;
    for (int i = 1; i < n; ++i) if (s[i] > s[win]) win = i;
    return win;
}

static float number(uint32_t x) {
    float f;
    memcpy(&f, &x, sizeof f);
    return f;
}

static void exhaustive(void) {
    static const int ids[] = {0, 15, 16};
    unsigned possibilities = 3;
    for (int n = 0; n <= 5; ++n, possibilities *= 9)
        for (unsigned index = 0; index < possibilities; ++index) {
            unsigned k = index;
            int32_t t[limit], choices[limit+1];
            float data[(limit+1)*width];
            for (int i = 0; i <= n; ++i) {
                float *s = data + i*width;
                choices[i] = ids[k%3];
                k /= 3;
                if (i < n) {
                    t[i] = ids[k%3];
                    k /= 3;
                }
                /* Tie a signed zero with positive zero, just above the
                 * largest negative subnormal. */
                for (int j = 0; j < width; ++j) s[j] = number(0x807fffff);
                s[choices[i]] = -0.0f;
                s[width-1] = 0.0f;
                if (greedy_max(s, width) != choices[i]) abort();
            }
            for (int stop = 0; stop < 2; ++stop) for (int budget = n; budget <= n+1; ++budget) {
                uint8_t terminal[width] = {0};
                terminal[16] = stop;
                int kept = 0;
                while (kept < n && t[kept] == choices[kept]) {
                    if (terminal[t[kept++]]) break;
                }
                bool halt = kept > 0 && terminal[t[kept-1]];
                int want = halt || kept == budget ? -1 : choices[kept];
                struct commitment b = greedy_accept(choices[0], t, data+width, n, budget, width, terminal);
                if (b.kept != kept || b.stop != halt || b.next != want) abort();
                ++checks;
                if (halt) ++halted;
                else if (kept != n) ++rejected;
                else ++full;
            }
        }
    printf("greedy: %u small walks, %u mismatches, %u terminal, %u complete\n",
           checks, rejected, halted, full);
}

static void guarded(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    size_t size = 65536*sizeof(float);
    if (!page || size%page) abort();
    char *p = mmap(NULL, size+2*page, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || mprotect(p+page, size, PROT_READ|PROT_WRITE)) abort();
    int sizes[] = {16,32,48,64,80,112,128,144,240,256,512,1008,1024,49152,65536};
    unsigned runs = 0;
    for (int end = 0; end < 2; ++end) for (size_t j = 0; j < sizeof sizes/sizeof *sizes; ++j) {
        int n = sizes[j];
        float *s = (float *)(p+page)+(end ? 65536-n : 0);
        for (int r = 0; r < 256; ++r) {
            for (int i = 0; i < n; ++i) {
                uint32_t raw = next();
                if (r%4 == 0) raw &= 0x807fffff;
                else if (r%4 == 1) raw |= 0x80000000;
                else if (r%4 == 2) raw &= 0x80000000;
                if ((raw & 0x7fffffff) >= 0x7f800000) raw ^= 0x00800000;
                s[i] = number(raw);
            }
            if (r%4 == 3) {
                s[n-1] = number(0x7f7fffff);
                s[next()%n] = s[n-1];
            }
            if (greedy_max(s,n) != strict(s,n)) abort();
            ++runs;
        }
    }
    if (munmap(p, size+2*page)) abort();
    printf("greedy: %u protected finite rows, widths 16 through 65536\n", runs);
}

/* Build the reference one guess at a time using direct comparisons of
 * the longest allowed suffix. Do not use packed keys or look in the
 * uncommitted suffix for continuations. */
static int direct(int method, int32_t *t, int n, int max) {
    int j = -1;
    for (int used = 0; used < max; ++used) {
        if (!used || method == 'I') {
            int best = 1;
            j = -1;
            for (int at = 1; at < n; ++at) {
                int k = 0;
                while (k < at && t[at-k-1] == t[n+used-k-1]) ++k;
                if (k >= best && k >= 2) {
                    best = k > 4 ? 4 : k;
                    j = at;
                }
            }
            if (j < 0) return used;
            if (method == 'A') {
                int k = 0;
                while (k < j && t[j-k-1] == t[n-k-1]) ++k;
                int cap = (k >= 8 ? 12 : k >= 5 ? 9 : k >= 3 ? 6 : 3)-1;
                if (max > cap) max = cap;
            }
        }
        t[n+used] = t[j++];
    }
    return max;
}

static void proposals(void) {
    unsigned cases = 0, entries = 3;
    for (int n = 1; n <= 11; ++n, entries *= 3)
        for (unsigned x = 0; x < entries; ++x) {
            int32_t h[32];
            for (int i = 0; i < 32; ++i) h[i] = -1;
            unsigned y = x;
            for (int i = 0; i < n; ++i) {
                h[i] = (int[]){0, 32768, 49151}[y%3];
                y /= 3;
            }
            for (const char *method = "LIA"; *method; ++method) {
                int32_t a[32], b[32];
                memcpy(a, h, sizeof a);
                memcpy(b, h, sizeof b);
                int max = (x&1) ? 12 : next()%13;
                int produced = greedy_draft(*method, a, n, max);
                if (produced != direct(*method, b, n, max) || memcmp(a, b, sizeof a)) abort();
                ++cases;
            }
        }
    printf("greedy: %u draft walks including overlapping and ambiguous suffixes\n", cases);
}

static void emit(void) {
    for (int i = 0; i < 2048; ++i) {
        float data[(limit+1)*width+16];
        float *rows = data + i%16;
        int n = i%(limit+1), budget = n + (i/9)%2;
        int32_t t[limit], picks[limit+1];
        uint8_t terminal[width] = {0};
        for (int j = 0; j <= n; ++j) {
            float *s = rows+j*width;
            for (int k = 0; k < width; ++k) {
                uint32_t x = next();
                if ((x & 0x7fffffff) >= 0x7f800000) x &= 0x807fffff;
                if (i%5 == 0) x &= 0x807fffff;
                if (i%7 == 0) x &= 0x80000000;
                s[k] = number(x);
            }
            picks[j] = greedy_max(s, width);
            if (picks[j] != strict(s, width)) abort();
            if (j < n) t[j] = picks[j];
        }
        if (n && (i/18)%2) {
            int pos = next()%n;
            t[pos] = (t[pos]+1)%width;
        }
        int eog = i%3 == 0 && n ? picks[next()%n] : (int)(next()%width);
        terminal[eog] = 1;
        struct commitment got = greedy_accept(picks[0], t, rows+width, n, budget, width, terminal);
        printf("%d %d %d %d %d %d", n, budget, eog, got.kept, got.stop, got.next+1);
        for (int j = 0; j < n; ++j) printf(" %d", t[j]);
        for (int j = 0; j <= n; ++j) printf(" %d", picks[j]);
        for (int j = 0; j < (n+1)*width; ++j) {
            uint32_t x;
            memcpy(&x, rows+j, sizeof x);
            printf(" %" PRIu32, x);
        }
        putchar('\n');
    }
}

int main(int argc, char **argv) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    if (argc == 2 && !strcmp(argv[1], "--emit")) emit();
    else if (argc == 1) {
        exhaustive();
        guarded();
        proposals();
    } else return 2;
}
