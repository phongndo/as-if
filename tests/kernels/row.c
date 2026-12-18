#include "vectors.h"
#include <stdio.h>
#include <string.h>

void as_if_row(const uint32_t *restrict src, uint16_t *restrict dst, size_t count);

static uint32_t words[vector_count + 2];
static uint16_t packed[vector_count + 2];

static int check(size_t n) {
    memset(packed, 0xa5, (n + 2) * sizeof(*packed));
    as_if_row(words + 1, packed + 1, n);
    if (packed[0] != 0xa5a5 || packed[n + 1] != 0xa5a5) {
        fprintf(stderr, "output canary changed for row length %zu\n", n);
        return 1;
    }
    for (size_t i = 0; i < n; i++) {
        if (packed[i + 1] != expected_bf16(words[i + 1])) {
            fprintf(stderr, "row length=%zu index=%zu word=%08x result=%04x\n",
                    n, i, words[i + 1], (unsigned)packed[i + 1]);
            return 1;
        }
    }
    return 0;
}

int main(void) {
    for (size_t i = 0; i < vector_count; i++) words[i + 1] = vector_word(i);
    for (size_t n = 0; n <= 129; n++) if (check(n)) return 1;
    if (check(vector_count)) return 1;
    puts("Clang packed row: lengths 0..129 and full corpus matched");
}
