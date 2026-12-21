/* Run only the two valid, masked test programs on an AVX + F16C CPU. */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>

struct Capture {
    float lo;
    uint32_t mxcsr;
};
extern void probe(unsigned, const uint16_t *, int, struct Capture *);

int main(void) {
    const uint16_t h = 0x3c00;
    unsigned before = _mm_getcsr();
    if (before != 0x1f80) {
        fprintf(stderr, "require default MXCSR, got %x\n", before);
        return 2;
    }
    struct Capture cap;
    probe(0x7c010000, &h, 2, &cap);
    if (cap.lo != 1.0f || _mm_getcsr() != cap.mxcsr)
        return 3;
    printf("1 %08x\n", cap.mxcsr);
    return 0;
}
