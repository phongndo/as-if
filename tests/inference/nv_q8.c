/* Portable packing and scalar schedule control or AVX-512 VNNI kernel.
 * Little-endian test protocol. One matrix, one activation, both trees. */
#include "nv_q8.h"
#ifdef NV_NATIVE
#include "x86_64/nv_q8.h"
#endif
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#define CHECK(x)                                                                                   \
    do {                                                                                           \
        if (!(x)) {                                                                                \
            fprintf(stderr, "NV Q8 failed line %d: %s\n", __LINE__, #x);                           \
            exit(2);                                                                               \
        }                                                                                          \
    } while (0)

#ifdef NV_DIRECT
#include "nv_direct_check.h"
#include "nv_scale_check.h"
#endif

static float bits(uint32_t u) {
    float x;
    memcpy(&x, &u, 4);
    return x;
}

static void scales(void) {
    /* Arithmetically decode the source formats independently of the tags. */
    unsigned hits = 0;
#ifdef NV_DIRECT
    unsigned expanded = 0;
#endif
    for (unsigned h = 0; h < 31744; ++h) {
        float half = ldexpf((float)((h & 1023) + (h >= 1024 ? 1024 : 0)),
                            (h < 1024 ? 1 : (int)(h >> 10)) - 25);
        float lift = asif_nv_lift_half(h);
#ifdef NV_DIRECT
        expanded += direct_scale(h, half);
#endif
        CHECK(isfinite(lift) && lift == ldexpf(half, 112));
        for (unsigned i = 0; i < 128; i += 16) {
#ifdef NV_NATIVE
            uint8_t tag[16];
            float got[16];
            for (int j = 0; j < 16; j++)
                tag[j] = asif_nv_tag(i + j < 127 ? i + j : 0);
            _mm512_storeu_ps(got, asif_nv_q8_scale(tag, lift));
#endif
            for (unsigned s = i; s < i + 16 && s < 127; ++s) {
                float w =
                    ldexpf((float)((s & 7) + (s >= 8 ? 8 : 0)), (s < 8 ? 1 : (int)(s >> 3)) - 11);
                float a = bits((uint32_t)asif_nv_tag(s) << 20);
                CHECK((s == 0 ? a == 0 : isnormal(a)) && a * lift == w * half &&
                      !signbit(a * lift));
#ifdef NV_NATIVE
                CHECK(got[s - i] == w * half && !signbit(got[s - i]));
#endif
                ++hits;
            }
        }
    }
    CHECK(hits == 31744 * 127);
#ifdef NV_DIRECT
    CHECK(expanded == 16 * hits);
    printf("NV Q8 direct scale pairs=%u expanded=%u\n", hits, expanded);
#elif defined(NV_NATIVE)
    printf("NV Q8 vnni scale pairs=%u\n", hits);
#else
    printf("NV Q8 portable scale pairs=%u\n", hits);
#endif
}

#ifndef NV_NATIVE
/* Replay the two permutations from the packed bytes. The Python
 * oracle uses raw GGUF blocks and integer rounding independently. */
static void schedule(const AsIfNVQ8Matrix *w, const AsIfNVQ8Vector *x, float *out,
                     AsIfNVOrder order) {
    for (size_t i = 0; i < w->rows; i++) {
        float z[8] = {0};
        unsigned lane = i % 16;
        for (unsigned b = 0; b < w->blocks; b++) {
            const uint8_t *p = w->packed + 144 * ((i / 16) * w->blocks + b);
            const AsIfNVQ8Group *g = &x->group[b];
            float f = bits((uint32_t)p[128 + lane] << 20) * g->lifted;
            int whole = g->total;
            for (int k = 0; k < 4; k++) {
                int part = 0;
                for (int j = 0; j < 4; j++) {
                    unsigned v = p[(k % 2) * 64 + lane * 4 + j] >> (4 * (k / 2));
                    int a = (int)(((uint32_t)g->raw[k] >> (j * 8)) & 255);
                    if (a > 127)
                        a -= 256;
                    int q = (int)asif_nv_abs(v) * (v & 8 ? -1 : 1);
                    part += (12 + q) * a;
                }
                whole += part;
                unsigned r = (b % 2) * 4 + k;
                if (order == ASIF_NV_X86_8) {
#ifdef NV_NEGATIVE_SPLIT
                    /* Intentional error control. Compile with contraction disabled. */
                    z[r] += (float)(part + g->bias[k]) * f;
#else
                    z[r] = fmaf((float)(part + g->bias[k]), f, z[r]);
#endif
                }
            }
            if (order == ASIF_NV_ARM4)
                z[b % 4] = fmaf((float)whole, f, z[b % 4]);
        }
        if (order == ASIF_NV_ARM4)
            out[i] = (z[0] + z[1]) + (z[2] + z[3]);
        else
            out[i] = ((z[0] + z[4]) + (z[2] + z[6])) + ((z[1] + z[5]) + (z[3] + z[7]));
    }
}
#endif

int main(int argc, char **argv) {
    unsigned n, b;
    CHECK(sizeof n == 4 && sizeof(float) == 4 && *(uint8_t *)&(unsigned){1} == 1);
    CHECK(fegetround() == FE_TONEAREST);
    if (argc == 2 && !strcmp(argv[1], "scales")) {
        scales();
        return 0;
    }
#ifdef NV_DIRECT
    if (argc == 2 && !strcmp(argv[1], "shifted")) {
        scale_endpoints();
        return 0;
    }
    unsigned checked = 0;
#endif
    CHECK(argc == 1 && fread(&n, 4, 1, stdin) == 1 && fread(&b, 4, 1, stdin) == 1);
    size_t len = asif_nv_bytes(n, b);
    CHECK(len && n <= 4096 && !(b % 4));
    uint8_t *raw = malloc(len + 2), *packed = malloc(len + 2), v[17 * ASIF_NV_MAX_BLOCKS + 1];
    float *out = malloc((n + 2) * sizeof(float));
    CHECK(raw && packed && out);
    CHECK(fread(raw + 1, 1, len, stdin) == len && fread(v + 1, 1, 17 * b, stdin) == 17 * b);
    CHECK(fgetc(stdin) == EOF && !ferror(stdin));
    AsIfNVQ8Matrix matrix;
    AsIfNVQ8Vector x;
    CHECK(!asif_nv_q8_pack(&matrix, packed + 1, len - 1, raw + 1, len, n, b) && !matrix.packed);
    CHECK(!asif_nv_q8_prepare(&x, v + 1, 17 * b - 1) && !x.blocks);
    memset(packed, 0xa5, len + 2);
    CHECK(asif_nv_q8_pack(&matrix, packed + 1, len, raw + 1, len, n, b));
    CHECK(asif_nv_q8_prepare(&x, v + 1, 17 * b));
    CHECK(packed[0] == 0xa5 && packed[len + 1] == 0xa5);
    const uint32_t poison = 0x7fc0a51fu;
    for (int m = 0; m < 2; m++) {
        for (unsigned i = 0; i < n + 2; i++)
            memcpy(out + i, &poison, 4);
#ifdef NV_NATIVE
        CHECK(!asif_nv_q8_matvec(&matrix, &x, out + 1, n - 1, (AsIfNVOrder)m));
        for (unsigned i = 0; i < n + 2; i++)
            CHECK(!memcmp(out + i, &poison, 4));
        CHECK(!asif_nv_q8_matvec(&matrix, &x, out + 1, n, (AsIfNVOrder)2));
        for (unsigned i = 0; i < n + 2; i++)
            CHECK(!memcmp(out + i, &poison, 4));
        CHECK(asif_nv_q8_matvec(&matrix, &x, out + 1, n, (AsIfNVOrder)m));
#ifdef NV_DIRECT
        if (m == ASIF_NV_X86_8)
            checked = direct_check(raw + 1, len, v + 1, 17 * b, out + 1, n);
        CHECK(checked == (unsigned)m * 64 * n);
#endif
#else
        schedule(&matrix, &x, out + 1, (AsIfNVOrder)m);
#endif
        for (unsigned i = 1; i <= n; i++)
            CHECK(isfinite(out[i]));
        CHECK(!memcmp(out, &poison, 4) && !memcmp(out + n + 1, &poison, 4));
        CHECK(fwrite(out + 1, 4, n, stdout) == n);
    }
    CHECK(!fflush(stdout));
    free(out);
    free(packed);
    free(raw);
    return 0;
}
