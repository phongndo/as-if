/* Independent rounded hardware observations. Force embedded rounding and
 * SAE so neither arm depends on changes to the MXCSR rounding control. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

#define RN (_MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)
#define RD (_MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC)
#define TARGET __attribute__((target("avx512f,fma"), noinline))

static TARGET void observe32(uint32_t a, uint32_t b, uint32_t c) {
    __m128 x = _mm_castsi128_ps(_mm_cvtsi32_si128((int)a));
    __m128 y = _mm_castsi128_ps(_mm_cvtsi32_si128((int)b));
    __m128 z = _mm_castsi128_ps(_mm_cvtsi32_si128((int)c));
    __m128 rn = _mm_fmadd_round_ss(x, y, z, RN);
    __m128 rd = _mm_fmadd_round_ss(x, y, z, RD);
    __m128 sq = _mm_sqrt_round_ss(x, x, RN);
#define BITS32(v) ((uint32_t)_mm_cvtsi128_si32(_mm_castps_si128(v)))
    printf("32 %u %u %u %u %u %u\n", a, b, c, BITS32(rn), BITS32(rd), BITS32(sq));
}

static TARGET void observe64(uint64_t a, uint64_t b, uint64_t c) {
    __m128d x = _mm_castsi128_pd(_mm_cvtsi64_si128((long long)a));
    __m128d y = _mm_castsi128_pd(_mm_cvtsi64_si128((long long)b));
    __m128d z = _mm_castsi128_pd(_mm_cvtsi64_si128((long long)c));
    __m128d rn = _mm_fmadd_round_sd(x, y, z, RN);
    __m128d rd = _mm_fmadd_round_sd(x, y, z, RD);
    __m128d sq = _mm_sqrt_round_sd(x, x, RN);
#define BITS64(v) ((uint64_t)_mm_cvtsi128_si64(_mm_castpd_si128(v)))
    printf("64 %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           a, b, c, BITS64(rn), BITS64(rd), BITS64(sq));
}

static uint64_t next(void) {
    static uint64_t s = UINT64_C(0xd1b54a32d192ed03);
    s ^= s << 13;
    s ^= s >> 7;
    s ^= s << 17;
    return s;
}

int main(void) {
    if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("fma")) {
        puts("skip");
        return 0;
    }
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    const uint32_t s[] = {
        0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f000000, 0x3f7fffff,
        0x3f800000, 0x3f800001, 0xbf800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7f800001, ~0u,
    };
    const uint64_t d[] = {
        0, 1ull << 63, 1, (1ull << 63) + 1, (1ull << 52) - 1, 1ull << 52, 0x3fe0000000000000,
        0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001, 0xbff0000000000000,
        0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff0000000000001, ~0ull,
    };
    for (unsigned i = 0; i < 4096; ++i) {
        observe32(s[i >> 8], s[i >> 4 & 15], s[i & 15]);
        observe64(d[i >> 8], d[i >> 4 & 15], d[i & 15]);
    }
    for (unsigned i = 0; i < 2560; ++i) {
        uint64_t a = next(), b = next(), c = next();
        if (i < 2048) {
            observe32((uint32_t)a, (uint32_t)b, (uint32_t)c);
            observe64(a, b, c);
        } else {
            /* Cancellation and either side of it. */
            observe32((uint32_t)a, 0x3f800000 + i%3 - 1, (uint32_t)a ^ (1u << 31));
            observe64(a, 0x3ff0000000000000 + i%3 - 1, a ^ (1ull << 63));
        }
    }
    return ferror(stdout);
}
