/* Each independent probe starts with the same RDX, RCX, CF and ZF. SAHF sets
 * the flags without consuming either register. The 64-bit readback tests the
 * upper half of a 32-bit destination, including a false CMOV. */
#include <stdint.h>
#include <stdio.h>

static void probe(unsigned flags, uint64_t a, uint64_t b) {
    printf("%llu %llu %u", (unsigned long long)a, (unsigned long long)b, flags);
#define TEST(insn) do {                                                        \
        uint64_t dx = a;                                                       \
        unsigned char cf, zf;                                                  \
        __asm__ volatile ("sahf\n\t" insn "\n\tsetc %b1\n\tsetz %b2"          \
                          : "+d"(dx), "=q"(cf), "=q"(zf)                        \
                          : "a"(flags << 8), "c"(b) : "cc");                   \
        printf(" %llu %u %u", (unsigned long long)dx, cf, zf);                 \
    } while (0)
    TEST("movl %%ecx, %%edx");
    TEST("shrl $16, %%edx");
    TEST("shrl $32, %%edx");
    TEST("orl $64, %%edx");
    TEST("orl $-128, %%edx");
    TEST("btl $16, %%edx");
    TEST("adcl $32767, %%edx");
    TEST("andl $0x7fffffff, %%edx");
    TEST("cmpl $0x7f800000, %%edx");
    TEST("cmovbel %%ecx, %%edx");
#undef TEST
    putchar('\n');
}

int main(void) {
    const uint32_t edges[] = {
        0, 1, 0xffff, 0x10000, 0x7f7fffff, 0x7f800000, 0x7f800001,
        0x80000000, 0xffff7fff, 0xffff8000, 0xffff8001, 0xffffffff
    };
    uint64_t x = UINT64_C(0x9e3779b998adc007);
    for (unsigned i = 0; i < 256; ++i) {
        x = x * UINT64_C(6364136223846793005) + 1;
        uint64_t a = i < sizeof edges / sizeof *edges ?
            (UINT64_C(0xfeedface00000000) | edges[i]) : x;
        for (unsigned f = 0; f < 4; ++f)
            probe((f & 1) | ((f >> 1) << 6), a, ~x);
    }
    return ferror(stdout);
}
