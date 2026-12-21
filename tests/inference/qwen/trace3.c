/* Reconstruct three-term accumulator observations in a forced left fold.
 * Mutable input via stdin avoids evaluating the demonstration at compile time. */
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static float widen(uint16_t w) {
    uint32_t raw = (uint32_t)w << 16;
    float x;
    memcpy(&x, &raw, 4);
    return x;
}

int main(void) {
    if (sizeof(float) != 4 || fegetround() != FE_TONEAREST) return 1;
    uint16_t q[3], row[3];
    if (fread(q,2,3,stdin) != 3) return 1;
    for (unsigned j = 0; j < 3; ++j) {
        if (fread(row,2,3,stdin) != 3) return 1;
        float sum = 0;
        uint32_t word = 0;
        for (unsigned k = 0; k < 3; ++k) {
            sum += widen(q[k]) * widen(row[k]);
            memcpy(&word,&sum,4);
            printf("%08" PRIx32 " ",word);
        }
        /* Finite positive normal outputs only. */
        printf("%04" PRIx32 "\n",(word + 32767 + ((word >> 16) & 1)) >> 16);
    }
    return fgetc(stdin) == EOF && !ferror(stdin) && !fflush(stdout) ? 0 : 1;
}
