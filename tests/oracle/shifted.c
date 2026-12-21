/* Boundary, table and independent MPFR endpoint controls. */
#include "../../kernels/shifted_counts.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <mpfr.h>

static float number(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static float from_key(uint32_t k) { return number(k >> 31 ? k ^ 0x80000000u : 0u - k); }

static void require(int p, const char *msg) {
    if (!p) {
        fprintf(stderr, "shifted counts: %s\n", msg);
        exit(1);
    }
}

static void thresholds(void) {
    mpfr_t x, y;
    mpfr_init2(x, 24);
    mpfr_init2(y, 24);
    for (int next = 0; next <= 1; ++next) {
        mpfr_set_flt(x, number(0xbf317217u - next), MPFR_RNDN);
        mpfr_exp(y, x, MPFR_RNDN);
        require((mpfr_cmp_d(y, 0.5) > 0) == next, "exp endpoint");
        mpfr_set_flt(x, number(0x3ebc5ab2u + next), MPFR_RNDN);
        mpfr_log(y, x, MPFR_RNDN);
        require((mpfr_cmp_d(y, -1.0) > 0) == next, "log endpoint");
    }
    mpfr_clears(x, y, (mpfr_ptr)0);
    require(asif_count_bits(ASIF_EXP_CUT) == 0xbf317217u &&
                asif_count_bits(ASIF_LOG_CUT) == 0x3ebc5ab2u,
            "cutoff literals");
}

static int valid(float y, uint32_t k, float c) {
    return 0x00800000u <= k && k <= 0xff800000u && !(from_key(k) - y > c) &&
           (k == 0xff800000u || from_key(k + 1) - y > c);
}

static void check_cut(uint32_t u, uint32_t *keys) {
    float y = number(u);
    asif_pair_cuts(y, keys, keys + 1);
    if (!valid(y, keys[0], ASIF_EXP_CUT) || !valid(y, keys[1], ASIF_LOG_CUT)) {
        fprintf(stderr, "y=%08x cuts=%08x,%08x\n", u, keys[0], keys[1]);
        exit(1);
    }
}

static uint32_t draw(uint32_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 17;
    *s ^= *s << 5;
    return *s;
}

static void tables(void) {
    float y[64], x[512];
    uint32_t cuts[128], out[512], s = 0x76543210;
    for (int r = 0; r < 128; r++) {
        for (unsigned j = 0; j < 64; j++) {
            uint32_t u = draw(&s);
            switch (r) {
            case 0:
                u = 0;
                break;
            case 1:
                u = 0x80000000u;
                break;
            case 2:
                u = 0x7f800000u;
                break;
            case 3:
                u = 0xff800000u;
                break;
            case 4:
                u = 0x7f800001u;
                break;
            case 5:
                u = j % 2 ? 0x3f317217u : 0xbebc5ab2u;
                break;
            default:
                if (r % 2)
                    u = 0x3f000000u | (u & 0x80ffffffu);
            }
            y[j] = number(u);
            uint32_t k[2];
            check_cut(u, k);
            for (unsigned t = 0; t < 2; t++) {
                x[4 * j + 2 * t] = from_key(k[t]);
                x[4 * j + 2 * t + 1] = k[t] == 0xff800000u ? INFINITY : from_key(k[t] + 1);
            }
        }
        for (int i = 256; i < 512; i++)
            x[i] = number(draw(&s));
        x[256] = 0;
        x[257] = -0.0f;
        x[258] = INFINITY;
        x[259] = -INFINITY;
        x[260] = number(0x7f800001);
        x[261] = number(0xffffffff);
        asif_count_prepare(y, cuts);
#if defined(__AVX512F__)
        uint32_t direct[128];
        asif_directed_prepare(y, direct);
        require(!memcmp(direct, cuts, sizeof cuts), "table disagreement");
#endif
        asif_count_rows(x, cuts, out, 512);
        for (int i = 0; i < 512; i++) {
            uint32_t expected = 0;
            for (int j = 0; j < 64; j++) {
                float v = x[i] - y[j];
                expected += (v > ASIF_EXP_CUT) + (v > ASIF_LOG_CUT);
            }
            require(out[i] == expected, "wrong row count");
        }
    }
    // Splitting either fused product loses the midpoint on cancellation.
    require(!valid(-ASIF_EXP_CUT, asif_query_key(0x1p-24f) - 1, ASIF_EXP_CUT), "split exp");
    require(!valid(-ASIF_LOG_CUT, asif_query_key(0.0f), ASIF_LOG_CUT), "split log");
}

#if defined(__AVX512F__)
static inline __m512 invert(__m512i k) {
    return _mm512_castsi512_ps(_mm512_mask_sub_epi32(
        _mm512_xor_si512(k, _mm512_set1_epi32(INT32_MIN)),
        _mm512_cmpge_epi32_mask(k, _mm512_setzero_si512()), _mm512_setzero_si512(), k));
}

__attribute__((noinline)) static __mmask16 wrong(__m512 y, __m512i k, __m512 c) {
    __m512i max = _mm512_set1_epi32(-8388608);
    __mmask16 ok = _mm512_cmpge_epu32_mask(k, _mm512_set1_epi32(0x00800000));
    ok &= _mm512_cmple_epu32_mask(k, max);
    ok &= ~_mm512_cmp_ps_mask(_mm512_sub_ps(invert(k), y), c, _CMP_GT_OQ);
    __m512 next = invert(_mm512_add_epi32(k, _mm512_set1_epi32(1)));
    ok &=
        _mm512_cmpeq_epi32_mask(k, max) | _mm512_cmp_ps_mask(_mm512_sub_ps(next, y), c, _CMP_GT_OQ);
    return (__mmask16)~ok;
}

static void sweep(unsigned stride) {
    uint64_t n = 0;
    const __m512 ec = _mm512_set1_ps(ASIF_EXP_CUT), lc = _mm512_set1_ps(ASIF_LOG_CUT);
    const __m512i inc = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    for (uint64_t base = 0; base < UINT64_C(1) << 32; base += stride) {
        __m512 y = _mm512_castsi512_ps(_mm512_add_epi32(inc, _mm512_set1_epi32((int)base)));
        __m512i e, l;
        asif_directed_cuts(y, &e, &l);
        __mmask16 a = wrong(y, e, ec), b = wrong(y, l, lc);
        if (a | b) {
            fprintf(stderr, "base=%08x exp=%04x log=%04x\n", (unsigned)base, a, b);
            exit(1);
        }
        if (base == 0) {
            require(wrong(y, _mm512_add_epi32(e, inc), ec) == 0xfffeu, "missed injected exp error");
            require(wrong(y, _mm512_sub_epi32(l, inc), lc) == 0xfffeu, "missed injected log error");
        }
        n += 16;
    }
    require(n * stride == (UINT64_C(1) << 36), "incomplete word coverage");
    printf("directed stride=%u centers=%" PRIu64 " wrong_boundaries=0\n", stride, n);
}
#endif

int main(int argc, char **argv) {
    require(fegetround() == FE_TONEAREST, "expected round to nearest");
    thresholds();
    if (argc == 2 && !strcmp(argv[1], "--pairs")) {
        uint32_t u, keys[2];
        size_t count = 0;
        size_t bytes;
        while ((bytes = fread(&u, 1, 4, stdin)) != 0) {
            require(bytes == 4, "partial word");
            check_cut(u, keys);
            require(fwrite(keys, sizeof keys, 1, stdout) == 1, "write error");
            ++count;
        }
        require(count && feof(stdin) && !ferror(stdin) && !fflush(stdout), "stream error");
        return 0;
    }
#if defined(__AVX512F__)
    if (argc == 2 && !strcmp(argv[1], "--full")) {
        sweep(16);
        return 0;
    }
    sweep(65536);
#endif
    require(argc == 1, "invalid usage");
    tables();
    puts("MPFR endpoints, shifted cut and rank controls passed");
}
