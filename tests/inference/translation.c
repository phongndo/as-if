#define _POSIX_C_SOURCE 200809L
/* Enumerate x-y = 1843165 / 2^20 exactly. For each positive dominant
 * magnitude m, emit (m,m-gap) and its reflection (gap-m,-m). Emit the
 * center only once, and both zero encodings at the two intercepts. */
#include "../../kernels/x86_64/llm_sampling.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

enum { DRAWS = 1u<<24, P = 0x3f666666u, GAP = 0x3fe0fee8u,
       LOWER = 0x3f60fee8u, LIMIT = 0x418e0fefu };

static const AsIfSampleParams policy = {
    .temperature=0.8f, .top_k=40, .top_p=0.9f, .min_p=0.05f, .seed=7
};

typedef struct {
    uint32_t n, mask[8], low, high, smallest, biggest, maximal[2];
} Counts;

static void reject(float x, float y, const char *detail) {
    fprintf(stderr,"%08x %08x %s\n",asif_f32_to_u32(x),asif_f32_to_u32(y),detail);
    exit(1);
}

/* Find the upper token's cut analytically for p in [1/2,1) and the
 * total near one. Both are integer multiples of 2^-24. Guard the
 * result by querying the original sampler on either side. */
static uint32_t cut(float p, float total) {
    uint64_t m = (uint64_t)(p * DRAWS), t = (uint64_t)(total * DRAWS);
    uint64_t n = DRAWS * (2*m-1), d = 2*t;
    return (uint32_t)((n + d - 1 + (m&1)) / d);
}

static float weight(float t, float nf, int peak) {
    float x = asif_exp2_poly_f32(t - nf);
    return asif_scale_pow2_down(x, peak - (int)nf);
}

typedef struct { float p,q,direct; int ratio; uint32_t k; } Result;

static Result observe(Counts *c, float x, float y, int verbose) {
    /* Every input is a multiple of 2^-24 in [-18,18]. */
    if ((double)x - (double)y != 1843165.0 * 0x1p-20) reject(x,y,"gap");
    float logit[2] = {x,y}, p[2];
    asif_softmax_temp_pow2(logit,p,2,1.0f/policy.temperature);
    if (!(0.89f < p[0] && p[0] < 0.91f && 0.09f < p[1] && p[1] < 0.11f))
        reject(x,y,"probability");
    float t = (x * 1.25f) * asif_u32_to_f32(0x3fb8aa3b);
    float u = (y * 1.25f) * asif_u32_to_f32(0x3fb8aa3b);
    float a = floorf(t + 0.5f), b = floorf(u + 0.5f);
    if (!(a >= b && a-b <= 4)) reject(x,y,"peak");
    float w = weight(t,a,(int)a), v = weight(u,b,(int)a);
    float sum = w+v;
    if (w*(1.0f/sum)!=p[0] || v*(1.0f/sum)!=p[1]) reject(x,y,"normalization");
    float direct = w/sum;
    /* Compare the exact ratio of rounded weights w/(w+v) to the
     * predecessor midpoint of the even P. The exact sum of the weights
     * uses at most 29 significant bits, and the midpoint has 25.
     * Use integer arithmetic to avoid another rounded comparison. */
    uint64_t l = (uint64_t)(w * 0x1p28f), r = (uint64_t)(v * 0x1p28f);
    if ((float)l != w*0x1p28f || (float)r != v*0x1p28f ||
        !(w >= 0.5f && w < 2 && v >= 0.03125f && v < 0.25f))
        reject(x,y,"weight units");
    int ratio = (l << 25) >= (l+r)*(2*(uint64_t)(policy.top_p*DRAWS)-1);
    AsIfSampleCand order[256];
    float total;
    size_t kept = asif_sample_nucleus(p,2,policy,order,&total);
    if (kept != 1u+(p[0] < policy.top_p) || order[0].idx != 0 ||
        (kept==2 && (order[1].idx != 1 || !(0.99f < total && total < 1.01f))))
        reject(x,y,"nucleus");
    uint32_t k = kept == 1 ? DRAWS : cut(p[0],total);
    if (k==0 || k>DRAWS || asif_sample_draw(order,kept,total,(k-1)*0x1p-24f)!=0 ||
        (k<DRAWS && asif_sample_draw(order,kept,total,k*0x1p-24f)!=1))
        reject(x,y,"cut");
    uint32_t prob = asif_f32_to_u32(p[0]), second = DRAWS-k;
    if (!c->n || prob < c->low) c->low = prob;
    if (!c->n || prob > c->high) c->high = prob;
    if (second && (!c->smallest || second < c->smallest)) c->smallest = second;
    if (second > c->biggest) {
        c->biggest = second;
        c->maximal[0] = asif_f32_to_u32(x);
        c->maximal[1] = asif_f32_to_u32(y);
    }
    ++c->n;
    ++c->mask[4*(kept==1)+2*(direct>=policy.top_p)+ratio];
    if (verbose) {
        size_t n;
        uint32_t id = asif_sample_token(logit,2,policy,0,0,&n);
        if (n!=kept || id!=(16015482u>=k) ||
            asif_philox_uniform_f32(7,0,0)!=16015482*0x1p-24f)
            reject(x,y,"production draw");
        printf("point %08x %08x %08x %08x %08x %08x %08x %08x %08x %d %zu %u %u\n",
            asif_f32_to_u32(x),asif_f32_to_u32(y),asif_f32_to_u32(t),asif_f32_to_u32(u),
            asif_f32_to_u32(w),asif_f32_to_u32(v),prob,asif_f32_to_u32(p[1]),
            asif_f32_to_u32(direct),ratio,kept,k,id);
    }
    return (Result){p[0],p[1],direct,ratio,k};
}

#ifdef TRANSLATION_REF
uint32_t challenge(float x, float y, float a, float b, float quotient, int exact) {
    static Counts c;
    Result r = observe(&c,x,y,0);
    if (r.p!=a || r.q!=b || r.direct!=quotient || r.ratio!=exact)
        reject(x,y,"MPFR mismatch");
    return r.k;
}
#else
int main(int argc, char **argv) {
    if (fegetround()!=FE_TONEAREST || sizeof(float)!=4 ||
        asif_f32_to_u32(policy.top_p)!=P) return 2;
    Counts c = {0};
    if (argc==1) {
        uint32_t row[2];
        for (;;) {
            size_t n = fread(row,1,8,stdin);
            if (n==0 && !ferror(stdin)) break;
            if (n!=8) return 2;
            observe(&c,asif_u32_to_f32(row[0]),asif_u32_to_f32(row[1]),1);
        }
        return !c.n || fflush(stdout);
    }
    if (argc!=3) return 2;
    unsigned lo, hi;
    char extra;
    if (sscanf(argv[1],"%8x%c",&lo,&extra)!=1 ||
        sscanf(argv[2],"%8x%c",&hi,&extra)!=1 ||
        lo<LOWER || lo>=hi || hi>LIMIT) return 2;
    float d = asif_u32_to_f32(GAP);
    for (uint32_t j = lo; j < hi; ++j) {
        float m = asif_u32_to_f32(j);
        observe(&c, m, m-d, 0);
        if (j!=LOWER) observe(&c, -(m-d), -m, 0);
        if (j==GAP) {
            observe(&c, d, -0.0f, 0);
            observe(&c, 0.0f, -d, 0);
        }
    }
    printf("%08x %08x %u %08x %08x %u %u %08x %08x",lo,hi,c.n,c.low,c.high,c.smallest,
           c.biggest,c.maximal[0],c.maximal[1]);
    for (unsigned j=0; j<8; ++j) printf(" %u",c.mask[j]);
    return puts("")<0 || fflush(stdout);
}
#endif
