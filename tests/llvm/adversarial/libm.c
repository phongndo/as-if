#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int ordinary(float);
extern int intrinsic(float);

int main(void) {
    float x = 0x1.1ea9d6p+0f;
    float y = expf(x);
    uint32_t word;
    memcpy(&word, &y, sizeof(word));
    int named = ordinary(x), lowered = intrinsic(x);
    printf("expf=%08x ordinary=%d intrinsic=%d\n", word, named, lowered);
    return named != (word == 0x40441b7a);
}
