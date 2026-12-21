#define _POSIX_C_SOURCE 200809L
/* Single-threaded three-token probe. Interpose only at calls from llm_smol.h.
 * Emit six RoPE inputs/results, then for position two the layer's Q/K/V,
 * attention and actual quantizer output, followed by trace.c's normal stream.
 * Policy 0 observes. 1/2 fuse opposite products in ONE even key component.
 * Policy 3 reverses 1 at the Q8 boundary. 4 applies only the Q8 change.
 * Fast-build controls 5 and 6 restore just the Q8 code or just the key. */
#include "../../kernels/x86_64/llm_transformer.h"
#include "request.h"
#include <stdlib.h>

enum { LAYER = 20, LAYERS = 30 };
static unsigned policy, step_index, steps;
static const float *pending;

static int plan(SmolRequest *r) {
    if (!smol_request(r) || r->chunk || r->threads != 1) return 0;
    steps = r->length + r->count - 1;
    return (steps == 2 || steps == 3) && r->stride == steps;
}

static void record(const void *ptr, size_t size) {
    if (fwrite(ptr, 1, size, stdout) != size) abort();
}

static void rotate(float *v, size_t n, const float *co, const float *si) {
    if (n != 3 || step_index != LAYERS + LAYER) {
        asif_rope_apply_table(v, n, co, si);
        return;
    }
    const float x = v[30], y = v[31], c = co[15], s = si[15];
    asif_rope_apply_table(v, n, co, si);
    const float before = v[30];
    if (policy == 1 || policy == 3) v[30] = fmaf(x, c, -(y*s));
    if (policy == 2) v[30] = fmaf(-y, s, x*c);
    if (policy == 6) {
        volatile float a = x*c, b = y*s;
        v[30] = a-b;
    }
    const float event[] = {x,y,c,s,before,v[30]};
    record(event, sizeof event);
}

static void observe(const float *q, const float *k, const float *v, float *out,
                    size_t n, size_t kv, size_t stride, size_t live) {
    if (n != 9 || kv != 3 || stride != steps || live != 1 + step_index/LAYERS ||
        pending) abort();
    asif_mha_pow2_causal_gqa(q,k,v,out,n,kv,stride,live);
    if (step_index++ != 2*LAYERS + LAYER) return;
    record(q, 576*sizeof(float));
    record(k, 576*sizeof(float));
    record(v, 576*sizeof(float));
    record(out, 576*sizeof(float));
    pending = out;
}

static void quantize(const float *in, AsIfQ8Block *out, size_t n) {
    asif_e8m0_quantize_q8(in,out,n);
    if (!pending) return;
    if (in != pending || n != 18) abort();
    pending = NULL;
    for (size_t i = 0; i < n; ++i) {
        record(&out[i].scale, sizeof(float));
        record(out[i].qs, 32);
        int sum = 0;
        for (unsigned j = 0; j < 32; ++j) sum += out[i].qs[j];
        if (sum != out[i].sum_q) abort();
    }
    if (policy == 3 || policy == 4 || policy == 5) {
        int delta = policy == 4 ? 1 : -1;
        if (out[1].qs[8] != (policy == 4 ? -24 : -23)) abort();
        out[1].qs[8] += delta;
        out[1].sum_q += delta;
    }
}

#define smol_request plan
#define asif_rope_apply_table rotate
#define asif_mha_pow2_causal_gqa observe
#define asif_e8m0_quantize_q8 quantize
#define main run_trace
#include "trace.c"
#undef main

int main(int argc, char **argv) {
    if (argc != 3 || !argv[2][0] || argv[2][1] ||
        argv[2][0] < '0' || argv[2][0] > '6') return 2;
    policy = argv[2][0]-'0';
    if (run_trace(2,argv) || pending || step_index != steps*LAYERS) return 2;
    return 0;
}
