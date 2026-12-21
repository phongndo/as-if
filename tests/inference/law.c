#define _POSIX_C_SOURCE 200809L
/* Offline adapter for finite test fixtures. Emit all probabilities, then
 * (token, exclusive integer bound) for each item in sampling order. */
#include "../../kernels/x86_64/llm_sampling.h"
#include <fenv.h>
#include <stdio.h>
#include <string.h>

enum { DRAWS = 1u<<24 };

static uint32_t cut(float total, float prefix) {
    uint32_t a = 0, b = DRAWS;
    while (a < b) {
        uint32_t mid = a + (b-a)/2;
        float product = ((float)mid * 0x1p-24f) * total;
        if (product < prefix) a = mid + 1;
        else b = mid;
    }
    return a;
}

int main(int argc, char **argv) {
    const uint32_t one = 1;
    if (*(const unsigned char *)&one != 1 || sizeof(float) != 4 ||
        fegetround() != FE_TONEAREST) return 1;
    int all = argc == 2 && !strcmp(argv[1], "--grid");
    if (argc != 1 && !all) return 2;
    uint32_t n;
    if (fread(&n,4,1,stdin) != 1 || n == 0 || n > 151936) return 2;
    float *x = malloc(n*sizeof(float)), *p = malloc(n*sizeof(float));
    if (!x || !p || fread(x,4,n,stdin) != n || fgetc(stdin) != EOF || ferror(stdin)) return 2;
    for (uint32_t j = 0; j < n; ++j)
        if (!(fabsf(x[j]) <= 1024)) return 2;
    AsIfSampleParams sp = {.temperature=0.8f, .top_k=40, .top_p=0.90f, .min_p=0.05f,
                           .seed=0x20261220u};
    asif_softmax_temp_pow2(x,p,n,1.0f/sp.temperature);
    free(x);
    for (uint32_t j = 0; j < n; ++j)
        if (!isfinite(p[j]) || p[j] < 0) return 1;
    AsIfSampleCand table[256];
    float total;
    uint32_t count = (uint32_t)asif_sample_nucleus(p,n,sp,table,&total);
    if (!count || count > sp.top_k || !isfinite(total) || !(total > 0)) return 1;
    uint32_t records[40][2];
    float acc = 0;
    for (uint32_t i = 0; i < count; ++i) {
        acc += table[i].prob;
        records[i][0] = table[i].idx;
        records[i][1] = i+1 == count ? DRAWS : cut(total,acc);
    }
    if (all) {
        uint32_t i = 0;
        for (uint32_t k = 0; k < DRAWS; ++k) {
            while (k >= records[i][1]) ++i;
            if (asif_sample_draw(table,count,total,(float)k*0x1p-24f) != records[i][0])
                return 1;
        }
    }
    int failed = fwrite(p,4,n,stdout) != n || fwrite(&count,4,1,stdout) != 1 ||
        fwrite(&total,4,1,stdout) != 1 || fwrite(records,8,count,stdout) != count || fflush(stdout);
    free(p);
    return failed;
}
