#define _POSIX_C_SOURCE 200809L
/* Identical weights and query. Only the order of binary32 additions
 * changes. Read raw weights rather than precomputing constant traces. */
#include "../../kernels/x86_64/llm_sampling.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>

static int observe(const uint16_t x[3], const uint16_t w[3], float *left, float *right) {
    float v[3];
    for (unsigned j = 0; j < 3; ++j) {
        v[j] = asif_u32_to_f32((uint32_t)w[j] << 16) * asif_u32_to_f32((uint32_t)x[j] << 16);
        if (!isfinite(v[j])) return 1;
    }
    *left = (v[0] + v[1]) + v[2];
    *right = v[0] + (v[1] + v[2]);
    return !isfinite(*left) || !isfinite(*right);
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return 1;
    uint16_t x[3], w[2][3];
    if (fread(x,2,3,stdin) != 3 || fread(w,2,6,stdin) != 6 ||
        fgetc(stdin) != EOF || ferror(stdin)) return 2;
    float scores[2][2], prob[2][2], total[2];
    for (int i = 0; i < 2; ++i)
        if (observe(x, w[i], &scores[0][i], &scores[1][i])) return 1;

    AsIfSampleParams params = {.temperature=1, .top_k=2, .top_p=1, .min_p=0, .seed=0x20261220};
    AsIfSampleCand table[2][256];
    for (int i = 0; i < 2; ++i) {
        float *s = scores[i], *p = prob[i];
        if (asif_f32_to_u32(s[i]) != 0x3d770001 || asif_f32_to_u32(s[1-i]) != 0x3d770000)
            return 1;
        asif_softmax_temp_pow2(s,p,2,1);
        if (asif_sample_nucleus(p,2,params,table[i],&total[i]) != 2) return 1;
        printf("%s scores %08" PRIx32 " %08" PRIx32 " probabilities %08" PRIx32 " %08" PRIx32 "\n",
               i ? "right" : "left", asif_f32_to_u32(s[0]), asif_f32_to_u32(s[1]),
               asif_f32_to_u32(p[0]), asif_f32_to_u32(p[1]));
        if (p[i] != 0.5f || p[1-i] != 0x1.fffffep-2f || total[i] != 1) return 1;
    }

    /* Exhaustive check of the final two-bin branch. The production
     * sampler, including Philox and nucleus construction, is checked
     * separately on a fixed set of counters below. */
    unsigned ones[2] = {0}, different = 0;
    for (unsigned k = 0; k < (1u<<24); ++k) {
        float u = (float)k * 0x1p-24f;
        unsigned a = u * total[0] < prob[0][0] ? 0 : 1;
        unsigned b = u * total[1] < prob[1][1] ? 1 : 0;
        if (a != asif_sample_draw(table[0],2,total[0],u) ||
            b != asif_sample_draw(table[1],2,total[1],u)) return 1;
        ones[0] += a;
        ones[1] += b;
        different += a != b;
    }
    if (ones[0] != 1u<<23 || ones[1] != 1u<<23 || different != 1u<<24) return 1;
    for (uint32_t step = 0; step < 10000; ++step) {
        unsigned k = asif_philox4x32_10(step,1,0,0,params.seed,0).c0 >> 8;
        for (unsigned i = 0; i < 2; ++i) {
            size_t n;
            uint32_t id = asif_sample_token(scores[i],2,params,1,step,&n);
            if (n != 2 || id != (i ^ (k >> 23))) return 1;
        }
    }
    printf("token 1 counts %u %u  changed %u  paired production draws 10000\n",
           ones[0], ones[1], different);
    return 0;
}
