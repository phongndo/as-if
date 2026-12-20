// Shared CPU and Metal test reader. A missing optional file selects the
// lightweight digest test. An explicit file must be consumed exactly.
#ifndef ASIF_TESTS_SCIENTIFIC_COMPARE_H
#define ASIF_TESTS_SCIENTIFIC_COMPARE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static FILE *scientific_file;
static size_t scientific_count;

static void scientific_open(const char *path) {
    if (path && !(scientific_file = fopen(path, "rb"))) {
        perror(path);
        exit(1);
    }
}

static void scientific_plane(const char *label, const void *data, size_t count) {
    if (!scientific_file) return;
    const unsigned char *bytes = data;
    for (size_t i = 0; i < count; ++i) {
        uint32_t expected, actual;
        if (fread(&expected, sizeof(expected), 1, scientific_file) != 1) {
            fprintf(stderr, "short reference at %s[%zu]\n", label, i);
            exit(1);
        }
        memcpy(&actual, bytes + i * sizeof(actual), sizeof(actual));
        if (expected != actual) {
            fprintf(stderr, "%s[%zu] got %08x expected %08x\n", label, i, actual, expected);
            exit(1);
        }
    }
    scientific_count += count;
}

static void scientific_close(void) {
    if (!scientific_file) return;
    if (scientific_count != 52352 || fgetc(scientific_file) != EOF ||
        ferror(scientific_file) || fclose(scientific_file)) {
        fprintf(stderr, "invalid scientific reference length or read error\n");
        exit(1);
    }
    printf("scientific reference matched %zu words\n", scientific_count);
}

static int scientific_digests(uint64_t fft, uint64_t psd, uint64_t l, uint64_t x,
                              uint64_t o, uint64_t dq, uint64_t dk, uint64_t dv,
                              uint64_t c) {
    return fft == 0x9a7e4a9599c2c58bULL && psd == 0x41ecc280f94971daULL &&
           l == 0x7d15f28ba39b9af0ULL && x == 0xa27a13681f12b11aULL &&
           o == 0x29cb088c9e6b01ddULL && dq == 0x2bfbae3dc3fdce95ULL &&
           dk == 0x4d896d1feb443144ULL && dv == 0x71076b5fc4729a8fULL &&
           c == 0x459c026c48754881ULL;
}
#endif
