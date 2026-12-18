#include <fenv.h>
#include <float.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint8_t baseline(float), candidate(float), control_div(float), control_mul(float);
extern float expose_div(float), expose_mul(float);
_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
               FLT_MAX_EXP == 128, "requires binary32");

static float value(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof f);
    return f;
}

static int smoke(void) {
    static const struct { uint32_t bits; unsigned byte; } cases[] = {
        {0x00000000, 0}, {0x80000000, 0}, {0x00000001, 0}, {0x007fffff, 0},
        {0xbf800000, 0}, {0x43007fff, 0}, {0x43008000, 1}, {0x44004000, 2},
        {0x477fff00, 255}, {0x7f7fffff, 255}, {0x7f800000, 255},
        {0xff800000, 0}, {0x7fc00001, 0}, {0xff800001, 0}
    };
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) {
        float x = value(cases[i].bits);
        if (baseline(x) != cases[i].byte || candidate(x) != cases[i].byte) {
            fprintf(stderr, "unexpected byte at 0x%08x\n", cases[i].bits);
            return 1;
        }
    }
    // Exercise both neighbors of each mathematical half-step, including saturation.
    for (int k = 1; k <= 255; ++k) {
        float edge = (k - 0.5f) * 257.0f;
        uint32_t bits;
        memcpy(&bits, &edge, sizeof bits);
        for (int offset = -1; offset <= 1; ++offset) {
            float x = value(bits + offset);
            if (baseline(x) != candidate(x)) {
                fprintf(stderr, "mismatch at step %d, offset %d\n", k, offset);
                return 1;
            }
        }
    }
    puts("special values and all 255 threshold neighborhoods passed");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--exhaustive") != 0)) {
        fprintf(stderr, "usage: %s [--exhaustive]\n", argv[0]);
        return 2;
    }
    if (fegetround() != FE_TONEAREST) {
        fputs("This example requires round-to-nearest.\n", stderr);
        return 2;
    }
    float x = value(0x42fefffe);
    unsigned a = control_div(x), b = control_mul(x);
    printf("divisor 255 at %a: %u vs %u\n", x, a, b);
    if (a != 0 || b != 1) {
        fputs("Expected the 255 counterexample to change the byte.\n", stderr);
        return 3;
    }
    printf("quotient at 513: %.17g vs %.17g\n", expose_div(513), expose_mul(513));
    if (expose_div(513) == expose_mul(513)) {
        fputs("Expected distinct quotients for 513.\n", stderr);
        return 4;
    }
    int failed = smoke();
    if (failed || argc == 1) return failed;
    uint64_t total = 0, n = 0;
    for (; n <= UINT32_MAX; ++n) {
        float input = value((uint32_t)n);
        unsigned before = baseline(input), after = candidate(input);
        if (before != after) {
            printf("mismatch at 0x%08x: %u vs %u\n", (unsigned)n, before, after);
            return 1;
        }
        total += before;
    }
    printf("%llu patterns, zero byte differences; sum=%llu\n",
           (unsigned long long)n, (unsigned long long)total);
}
