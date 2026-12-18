#define _GNU_SOURCE
#include "fixed_text.h"
#include "dot_reference.h"
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

#ifdef GGML
#include "ggml-cpu.h"
#include "ggml_text.h"
extern void ggml_vec_dot_bf16(int, float *, size_t, ggml_bf16_t *, size_t,
                              ggml_bf16_t *, size_t, int);
static size_t linked;
#endif

static size_t calls, outputs;

static TARGET void check(const struct fixed_tile *d, unsigned char *a, unsigned char *b) {
    const size_t cells = d->m*d->n;
    float want[16] = {0};
    for (size_t i = 0; i < cells; ++i) {
        unsigned char *x = a + 2*d->k*(i%d->m);
        unsigned char *y = b + 2*d->k*(i/d->m);
        want[i] = reference(x, y, d->k);
#ifdef GGML
        if (!(((uintptr_t)x | (uintptr_t)y) & 1)) {
            float stock;
            ggml_vec_dot_bf16((int)d->k, &stock, 0, (ggml_bf16_t *)x, 0,
                               (ggml_bf16_t *)y, 0, 1);
            if (memcmp(&stock, want+i, 4)) abort();
            ++linked;
        }
#endif
    }
    if (cells == 12) memcpy(want+12, want+8, 16);
    unsigned saved = _mm_getcsr();
    for (unsigned r = 0; r < 4; ++r) {
        float got[16];
        unsigned mode = 0x1f80 | (r << 13) | ((calls/4 + 19*r) & 63);
        _mm_setcsr(mode);
        _mm512_storeu_ps(got, d->fn(a, b, d->k));
        if (_mm_getcsr() != mode) abort();
        _mm_setcsr(saved);
        if (memcmp(want, got, sizeof got)) {
            fprintf(stderr, "%s: call %zu RC=%u\n", d->name, calls, r);
            for (size_t i = 0; i < 16; ++i) {
                uint32_t x, y;
                memcpy(&x, got+i, 4);
                memcpy(&y, want+i, 4);
                if (x != y) fprintf(stderr, "lane %zu: %08x != %08x\n", i, x, y);
            }
            exit(1);
        }
        ++calls;
        outputs += cells;
    }
}

int main(int argc, char **argv) {
#ifdef GGML
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "ggml_vec_dot_bf16"))
        return dump_ggml_dot();
#endif
    if (argc == 3 && !strcmp(argv[1], "--text")) return dump_fixed_tile(argv[2]);
    if (argc != 1) return 2;
    if (!__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("avx512f") ||
        !__builtin_cpu_supports("avx512dq")) {
        puts("fixed: skipped (requires AVX-512 F/DQ/BF16)");
        return 0;
    }
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (page < 4096 || page > 1048576) return 2;
    size_t span = 10*page, bytes = 2*span + 3*page;
    unsigned char *map = mmap(NULL, bytes, PROT_NONE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    if (map == MAP_FAILED) return 1;
    unsigned char *a = map + page, *b = a + span + page;
    _Static_assert(sizeof fixed_tiles / sizeof *fixed_tiles == 15, "fixed corpus");
    for (unsigned kind = 0; kind < 6; ++kind) {
        for (size_t side = 0; side < 2; ++side) {
            unsigned char *p = side ? b : a;
            if (mprotect(p, span, PROT_READ | PROT_WRITE)) abort();
            for (size_t i = 0; i < span/2; ++i) {
                uint16_t x = input(kind, i + 13*side);
                memcpy(p+2*i, &x, sizeof x);
            }
            if (mprotect(p, span, PROT_READ)) abort();
        }
        for (size_t i = 0; i < sizeof fixed_tiles / sizeof *fixed_tiles; ++i) {
            const struct fixed_tile *d = fixed_tiles+i;
            if (2*d->m*d->k+64 > span || 2*d->n*d->k+64 > span || d->n > d->m) abort();
            unsigned char *last_a = a+span-2*d->m*d->k, *last_b = b+span-2*d->n*d->k;
            check(d, a, b);
            check(d, last_a, last_b);
            check(d, a, last_b);
            check(d, last_a, b);
            check(d, a, a);
            check(d, last_a, a+span-2*d->n*d->k);
            check(d, a+2, a);
            check(d, a, a+1);
            for (unsigned j = 0; j < 64; ++j) check(d, a+j, b+((31*j+2)%64));
        }
    }
    if (munmap(map, bytes)) abort();
    if (calls != 15*6*72*4 || outputs != 156*6*72*4) abort();
#ifdef GGML
    if (linked != 156*6*39) abort();
    printf("fixed: %zu naturally aligned output words also matched linked ggml\n", linked);
#endif
    printf("fixed: %zu calls, %zu results plus high lanes, guards, aliasing, all byte "
           "alignments and four MXCSR rounding controls\n", calls, outputs);
}
