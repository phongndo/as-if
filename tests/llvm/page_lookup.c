/* Isolate the masked lookup without attention arithmetic. This exposes
 * a known failure on Clang 23.1.5. See docs/inference-audit.md. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((noinline)) static void lookup(float **restrict k, float **restrict v,
                                             const int32_t *restrict map, float *kb, float *vb,
                                             size_t b, size_t live, size_t start, size_t planes,
                                             size_t layer) {
    for (int j = 0; j < 16; ++j) {
        size_t pos = start + (size_t)j;
        if (pos < live) {
            int32_t phys = map[pos / b];
            size_t offset = (((size_t)phys * planes + layer) * b + pos % b) * 64;
            k[j] = kb + offset;
            v[j] = vb + offset;
        } else {
            k[j] = v[j] = NULL;
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    size_t b = strtoul(argv[1], NULL, 10), live = strtoul(argv[2], NULL, 10);
    if (!b || b > 16 || !live || live > 16)
        return 2;
    int32_t map[16];
    for (int i = 0; i < 16; ++i)
        map[i] = i;
    float *k[16], *v[16], kb[16 * 64], vb[16 * 64];
    lookup(k, v, map, kb, vb, b, live, 0, 1, 0);
    for (size_t i = 0; i < live; ++i) {
        if (k[i] != kb + i * 64 || v[i] != vb + i * 64) {
            printf("block=%zu live=%zu row=%zu K=%td V=%td\n", b, live, i, (k[i] - kb) / 64,
                   (v[i] - vb) / 64);
            return 1;
        }
    }
    return 0;
}
