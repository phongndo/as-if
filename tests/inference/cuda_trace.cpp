/* Mutate the same checker as the shipping host and device drivers. */
#include <initializer_list>
#define ASIF_HOST_ONLY 1
#define main cuda_example
#include "../../kernels/cuda/asif_smol_cuda.cu"
#undef main

static int load(Trace *a, const char *path) {
    FILE *f = fopen(path,"rb");
    if (!f) return 1;
    int bad = fread(a->ids,4,N_GEN,f)!=N_GEN || fread(a->logits,4,scores,f)!=scores ||
              fread(a->k,4,kv_elems,f)!=kv_elems || fread(a->v,4,kv_elems,f)!=kv_elems ||
              fgetc(f)!=EOF || ferror(f);
    return fclose(f) || bad;
}

int main(int argc, char **argv) {
    if (argc!=1 && argc!=2) return 2;
    Trace *a = (Trace *)calloc(1,sizeof(Trace)), *b = (Trace *)calloc(1,sizeof(Trace));
    if (!a || !b) return 1;
    /* With no model, arrange every score[0] strictly below score[1]. */
    for (unsigned g=0; g<N_GEN; ++g) {
        a->ids[g] = 1;
        a->logits[g*VOCAB+1] = 2;
        a->logits[g*VOCAB] = host_u2f(0xc02f6560u);
    }
    if (argc==2 && (load(a,argv[1]) || host_f2u(a->logits[0])!=0xc02f6560u)) return 1;
    *b = *a;
    if (compare_traces(a,b)) return 1;
    for (unsigned g : {0u,11u,23u}) {
        size_t i=(size_t)g*VOCAB;
        a->logits[i]=host_u2f(host_f2u(a->logits[i])^1u);
        if (!valid_trace(a) || !compare_traces(a,b)) return 1;
        a->logits[i]=b->logits[i];
    }
    a->ids[0]^=1;
    if (valid_trace(a)) return 1;
    a->ids[0]^=1;
    a->logits[0]=host_u2f(0x7fc00001u);
    if (valid_trace(a)) return 1;
    a->logits[0]=b->logits[0];
    for (float *plane : {a->k,a->v}) {
        float old = plane[0];
        plane[0]=host_u2f(host_f2u(old)^1u);
        if (!valid_trace(a) || !compare_traces(a,b)) return 1;
        plane[0]=host_u2f(0x7f800000u);
        if (valid_trace(a)) return 1;
        plane[0]=old;
        plane[kv_elems-1]=-0.0f;
        if (valid_trace(a)) return 1;
        plane[kv_elems-1]=0;
    }
    int failed = compare_traces(a,b);
    free(a);
    free(b);
    if (!failed) puts("CUDA trace mutation controls passed");
    return failed;
}
