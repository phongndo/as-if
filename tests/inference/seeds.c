#define _POSIX_C_SOURCE 200809L
/* Count first disagreements for all seeds in a half-open interval.
 * Input is little-endian. State zero means a previous disagreement.
 * State n+1 means agreement to EOS or horizon. Intervals are the
 * integer draw partition, never a fresh FP32 sum in another order. */
#include "../../kernels/x86_64/llm_sampling.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

enum { MAX_K = 40, VOCAB = 151936, DRAWS = 1 << 24,
       MAX_NODES = 4096, BITS = 8, BUCKETS = 1 << BITS, SHIFT = 24-BITS,
       LANES = 256, STEPS = 4, ORDERS = 2 };

typedef struct { uint32_t token, mass, next; } Edge;
typedef struct { unsigned count; Edge e[MAX_K]; } Law;
typedef struct { Law side[2]; uint16_t shortcut[BUCKETS]; } Pair;

static uint32_t word(void) {
    uint32_t x;
    if (fread(&x,4,1,stdin)!=1) exit(2);
    return x;
}

static unsigned rank_of(const Law *p, uint32_t k) {
    for (unsigned i = 0; i < p->count; ++i) {
        if (k < p->e[i].mass) return i;
        k -= p->e[i].mass;
    }
    exit(2);
}

static uint16_t common(const Pair *p, unsigned a, unsigned b) {
    const Edge *x = p->side[0].e+a, *y = p->side[1].e+b;
    if (x->token != y->token) return 0;
    if (!x->next || x->next != y->next) exit(2);
    return (uint16_t)x->next;
}

static uint16_t lookup(const Pair *p, uint32_t k) {
    return common(p,rank_of(&p->side[0],k),rank_of(&p->side[1],k));
}

static int by_id(const void *a, const void *b) {
    return (int)((const Edge *)a)->token - (int)((const Edge *)b)->token;
}

static void prepare(Pair *native, Pair *ordered, uint32_t node, uint32_t n) {
    for (unsigned s = 0; s < 2; ++s) {
        Law *src = &native->side[s];
        src->count = word();
        if (!src->count || src->count > MAX_K) exit(2);
        uint64_t total = 0;
        for (unsigned i = 0; i < src->count; ++i) {
            Edge *p = src->e+i;
            p->token = word();
            p->mass = word();
            p->next = word();
            if (p->token >= VOCAB || p->next > n+1 || (p->next && p->next <= node))
                exit(2);
            for (unsigned j = 0; j < i; ++j)
                if (src->e[j].token == p->token) exit(2);
            total += p->mass;
        }
        if (total != DRAWS) exit(2);
        ordered->side[s] = *src;
        qsort(ordered->side[s].e,src->count,sizeof(Edge),by_id);
    }
    for (unsigned o = 0; o < ORDERS; ++o) {
        Pair *p = o ? ordered : native;
        for (unsigned j = 0; j < BUCKETS; ++j) {
            uint32_t a = j<<SHIFT, b = ((j+1)<<SHIFT)-1;
            unsigned x = rank_of(&p->side[0],a), y = rank_of(&p->side[1],a);
            /* Require BOTH ranks to be constant throughout the bucket.
             * Agreement at its endpoints alone would be insufficient. */
            p->shortcut[j] = x == rank_of(&p->side[0],b) && y == rank_of(&p->side[1],b)
                           ? common(p,x,y) : UINT16_MAX;
        }
    }
}

static void step(const Pair *table, uint16_t *state, const uint32_t *k,
                 unsigned end, unsigned size, uint64_t *disagreements, int plain) {
    uint32_t count = 0;
    for (unsigned i = 0; i < size; ++i) {
        unsigned t = state[i];
        if (t > 0 && t < end) {
            const Pair *p = table+t;
            uint16_t u = plain ? UINT16_MAX : p->shortcut[k[i]>>SHIFT];
            state[i] = u == UINT16_MAX ? lookup(p,k[i]) : u;
        }
        count += state[i] == 0;
    }
    *disagreements += count;
}

static int sweep(int plain) {
    uint64_t start = word(), stop = start + word();
    uint32_t n = word();
    if (start >= stop || stop > (1ULL<<32) || !n || n > MAX_NODES) return 2;
    Pair *base = calloc(2*(n+1),sizeof(Pair));
    if (!base) return 1;
    Pair *ordered = base+n+1;
    for (unsigned i = 1; i <= n; ++i) prepare(base+i,ordered+i,i,n);
    if (fgetc(stdin)!=EOF || ferror(stdin)) return 2;
    uint64_t count[ORDERS][STEPS] = {{0}};
    for (uint64_t i = start; i < stop; i += LANES) {
        unsigned size = stop-i >= LANES ? LANES : (unsigned)(stop-i);
        uint16_t left[LANES], right[LANES];
        for (unsigned j = 0; j < size; ++j) left[j] = right[j] = 1;
        for (unsigned t = 0; t < STEPS; ++t) {
            uint32_t k[LANES];
            for (unsigned j = 0; j < size; ++j)
                k[j] = asif_philox4x32_10(t,0,0,0,(uint32_t)i+j,0).c0>>8;
            step(base,left,k,n+1,size,&count[0][t],plain);
            step(ordered,right,k,n+1,size,&count[1][t],plain);
        }
        for (unsigned j = 0; j < size; ++j)
            if ((left[j] && left[j] != n+1) || (right[j] && right[j] != n+1)) return 2;
    }
    free(base);
    printf("%"PRIu64" %"PRIu64,start,stop);
    for (unsigned o = 0; o < ORDERS; ++o)
        for (unsigned t = 0; t < STEPS; ++t) printf(" %"PRIu64,count[o][t]);
    return puts("")<0 || fflush(stdout);
}

/* For a live model path call the unmodified production sampler. */
static int scores(void) {
    uint32_t seed = word(), t = word();
    if (fegetround()!=FE_TONEAREST) return 2;
    float *x = malloc(VOCAB*sizeof(float));
    if (!x) return 1;
    uint16_t w;
    for (unsigned i = 0; i < VOCAB; ++i) {
        if (fread(&w,2,1,stdin)!=1) return 2;
        x[i] = asif_u32_to_f32((uint32_t)w<<16);
        if (!(fabsf(x[i]) <= 1024)) return 2;
    }
    if (fgetc(stdin)!=EOF || ferror(stdin)) return 2;
    AsIfSampleParams sp = {.temperature=0.8f, .top_k=40, .top_p=0.90f, .min_p=0.05f,
                           .seed=seed};
    size_t kept = 0;
    uint32_t token = asif_sample_token(x,VOCAB,sp,0,t,&kept);
    free(x);
    uint32_t k = (uint32_t)(0x1p24f*asif_philox_uniform_f32(seed,0,t));
    printf("%u %u %zu\n",k,token,kept);
    return fflush(stdout);
}

int main(int argc, char **argv) {
    uint32_t one = 1;
    if (*(const unsigned char *)&one!=1 || sizeof(float)!=4) return 2;
    if (argc == 1) return sweep(0);
    if (argc == 2 && !strcmp(argv[1],"--plain")) return sweep(1);
    if (argc == 2 && !strcmp(argv[1],"--scores")) return scores();
    return 2;
}
