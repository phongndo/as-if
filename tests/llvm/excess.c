// Compile this observer with ordinary SSE2 even when testing an x87 object.
// In binary64 the third term is lost at 1 + 2^-24. Narrowing the tie
// returns 1. Extended precision can retain the third term and round up.
#include <stdint.h>
#include <stdio.h>

float row_sum(const float *, unsigned);
float square_sum(const float *, size_t);
float square_mean(const float *, unsigned);

int main(void) {
    const float x[32] = {1, 0x1p-24f, 0x1p-55f};
    const float y[32] = {1, 0x1p-12f, 0x1p-27f};
    float out[] = {row_sum(x, 3), row_sum(x, 32), square_sum(y, 3), square_sum(y, 32),
                   square_mean(y, 32)};
    return fwrite(out, sizeof out, 1, stdout) != 1 || fflush(stdout) != 0;
}
