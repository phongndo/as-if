// Consume little-endian triples from tests/oracle/norms.py. Test short,
// misaligned and in-place arrays as well as individual calls.
#include "../../kernels/hypot_midpoint.h"
#include <stdio.h>
#include <stdlib.h>
#ifdef LEGACY
#include "../../kernels/x86_64/hypot.h"
#endif

enum { BATCH = 128 };
static unsigned total, wrong;
static float x[BATCH], y[BATCH];
static uint32_t want[BATCH];

static void check(size_t i, float got, const char *name, int canonical) {
    uint32_t w = as_if_mid_word(got);
    if (w == want[i]) return;
    if (!canonical && want[i] == 0x7fc00000u && (w & 0x7fffffffu) > 0x7f800000u)
        return;
    if (++wrong < 10)
        fprintf(stderr, "%s x=%08x y=%08x got=%08x want=%08x\n",
                name, as_if_mid_word(x[i]), as_if_mid_word(y[i]), w, want[i]);
}

static void batch(size_t n) {
    // Offset by one and end the allocation at the final permitted word.
    float *base = malloc((n + 1) * sizeof(float));
    float *left = malloc((n + 1) * sizeof(float));
    float *right = malloc((n + 1) * sizeof(float));
    if (!base || !left || !right) abort();
    float *a = left+1, *b = right+1, *out = base+1;
    *base = *left = *right = -1.0f;
    memcpy(a, x, sizeof(float)*n);
    memcpy(b, y, sizeof(float)*n);
    as_if_hypotf_midpoint_array(a, b, out, n);
    for (size_t i = 0; i < n; ++i) {
        check(i, as_if_hypotf_midpoint(a[i], b[i]), "scalar", 1);
        check(i, out[i], "array", 1);
    }
#ifdef LEGACY
    // The old array and scalar kernels have a weaker NaN output contract.
    as_if_hypotf_cr_array(a, b, out, n);
    for (size_t i = 0; i < n; ++i) {
        check(i, as_if_hypotf_cr_scalar(a[i], b[i]), "legacy scalar", 0);
        check(i, out[i], "legacy array", 0);
    }
#endif
    as_if_hypotf_midpoint_array(a, b, a, n);
    for (size_t i = 0; i < n; ++i) check(i, a[i], "out=x", 1);
    memcpy(a, x, sizeof(float)*n);
    as_if_hypotf_midpoint_array(a, b, b, n);
    for (size_t i = 0; i < n; ++i) check(i, b[i], "out=y", 1);
    if (*base != -1.f || *left != -1.f || *right != -1.f) abort();
    free(base);
    free(left);
    free(right);
    total += (unsigned)n;
}

int main(void) {
    const uint32_t endian = 1;
    if (*(const unsigned char *)&endian != 1) return 2;
    as_if_hypotf_midpoint_array(NULL, NULL, NULL, 0);
    unsigned size = 1, used = 0;
    for (;;) {
        uint32_t v[3];
        if (fread(v, sizeof v, 1, stdin) != 1) return 2;
        if (v[2] == UINT32_MAX) {
            if (used) batch(used);
            if (!total || v[0] != 0x41534946 || v[1] != total ||
                fgetc(stdin) != EOF || ferror(stdin)) return 2;
            break;
        }
        x[used] = as_if_mid_float(v[0]);
        y[used] = as_if_mid_float(v[1]);
        want[used++] = v[2];
        if (used == size) {
            batch(size);
            used = 0;
            size = size % BATCH + 1;
        }
    }
    printf("midpoint checked=%u wrong=%u\n", total, wrong);
    return wrong != 0;
}
