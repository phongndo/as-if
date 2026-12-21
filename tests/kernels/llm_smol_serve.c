#define _POSIX_C_SOURCE 200809L
/* Compare contiguous, shared-prefix and split-page schedules. An optional
 * trace records each request's tokens, decision rows and live K and V. */
#include "../inference/pages.h"
#include "../../kernels/x86_64/llm_sampling.h"

enum { N_PRE = 32, N_SUF = 7, N_REQ = 4, N_GEN = 16, LIVE = N_PRE+N_SUF+N_GEN-1 };

typedef struct {
    float *scores, *k, *v;
    uint32_t id[N_GEN];
    size_t nucleus[N_GEN];
} Reference;

static int schedule(const AsIfSmolModel *m, AsIfPool *threads, AsIfSampleParams params,
                    const uint32_t *prefix, const uint32_t suffix[][N_SUF],
                    const Reference *ref, size_t block, const int order[N_REQ]) {
    AsIfPagedKVPool pool;
    const size_t full = N_PRE/block;
    const size_t prefix_blocks = (N_PRE+block-1)/block;
    const size_t per = (LIVE+block-1)/block;
    /* Retain a reference to the original prefix, including its partial
     * page. Each request needs a private copy of that page on append. */
    const size_t capacity = prefix_blocks + N_REQ*(per-full);
    if (asif_paged_pool_init(&pool,m->n_layers,m->n_heads_kv,block,capacity,1)) return 1;
    AsIfPagedSeq parent, seq[N_REQ];
    asif_paged_seq_init(&parent);
    for (uint32_t p = 0; p < N_PRE; ++p)
        if (asif_smol_append_paged(m,p,prefix[p],&pool,&parent,NULL,threads)) return 1;
    for (int i = 0; i < N_REQ; ++i)
        if (asif_paged_fork_prefix(&pool,&seq[order[i]],&parent,N_PRE)) return 1;
    if (pool.allocated_blocks != prefix_blocks) return 1;

    const size_t nv = m->vocab;
    float *out = page_record(N_REQ*N_GEN*nv);
    uint32_t chosen[N_REQ] = {0};
    for (uint32_t p = N_PRE; p < LIVE; ++p) {
        for (int i = 0; i < N_REQ; ++i) {
            int r = order[i];
            uint32_t tok = p < N_PRE+N_SUF ? suffix[r][p-N_PRE] : chosen[r];
            int step = (int)p - N_PRE - N_SUF + 1;
            float *row = step >= 0 ? out + (r*N_GEN+step)*nv : NULL;
            if (asif_smol_append_paged(m,p,tok,&pool,&seq[r],row,threads) ||
                seq[r].cur_len != p+1) return 1;
            if (step < 0) continue;
            if (!page_equal(ref[r].scores + step*nv,row,nv)) {
                fprintf(stderr, "different scores for B=%zu r=%d step=%d\n",block,r,step);
                return 1;
            }
            size_t length;
            chosen[r] = asif_sample_token(row,nv,params,r,step,&length);
            if (ref[r].id[step] != chosen[r] || ref[r].nucleus[step] != length) return 1;
        }
    }
    free(out);
    if (!page_cache(&pool,&parent,ref[0].k,ref[0].v,LIVE,N_PRE) ||
        pool.allocated_blocks != capacity) return 1;
    for (int r = 0; r < N_REQ; ++r) {
        if (!page_cache(&pool,&seq[r],ref[r].k,ref[r].v,LIVE,LIVE)) return 1;
        asif_paged_seq_release(&pool,&seq[r]);
    }
    asif_paged_seq_release(&pool,&parent);
    if (pool.allocated_blocks) return 1;
    asif_paged_pool_free(&pool);
    printf("B=%zu used %zu pages including parent vs %zu private, matched %u choices, "
           "%zu logits, %zu live K and V words each plus retained prefix\n",
           block,capacity,N_REQ*per,N_REQ*N_GEN,N_REQ*N_GEN*nv,
           (size_t)N_REQ*m->n_layers*m->n_heads_kv*LIVE*64);
    return 0;
}

static int save(const char *path, const Reference *ref, size_t logits, size_t words) {
    uint32_t one = 1;
    if (*(const unsigned char *)&one != 1 || sizeof(float) != 4) return 1;
    FILE *fp = fopen(path, "wb");
    if (!fp) return 1;
    int ok = 1;
    for (int r = 0; r < N_REQ && ok; ++r) {
        ok = fwrite(ref[r].id,4,N_GEN,fp) == N_GEN &&
             fwrite(ref[r].scores,4,logits,fp) == logits &&
             fwrite(ref[r].k,4,words,fp) == words &&
             fwrite(ref[r].v,4,words,fp) == words;
    }
    return fclose(fp) || !ok;
}

int main(int argc, char **argv) {
    if (argc > 2 && (argc != 4 || strcmp(argv[2],"--trace"))) return 2;
    const char *model_path = (argc > 1) ? argv[1] : ".local/refs/smol-q4_0.gguf";
    AsIfSmolModel M;
    if (asif_smol_load_gguf(model_path, &M) != 0) {
        fprintf(stderr, "FATAL: failed to load GGUF model: %s\n", model_path);
        return 1;
    }

    /* 32-token shared system prefix (exact 2 pages @ B=16; triggers CoW split @ B=7!) */
    static const uint32_t prefix[32] = {
        788, 6530, 28, 253, 9552, 1230, 314, 253, 1782, 1230, 2852, 670, 216, 33,
        338, 553, 787, 2731, 3044, 40520, 550, 670, 216, 33, 284, 2581, 30, 330,
        1782, 1230, 2852, 670
    };
    static const uint32_t suffixes[N_REQ][N_SUF] = {
        { 216, 33, 338, 314, 441, 9552, 314 }, /* " 1 that is not prime is" */
        { 216, 33, 284, 314, 1217, 253, 1230 }, /* " 1 and is called a number" */
        { 216, 33, 553, 787, 2731, 3044, 28 },  /* " 1 has no positive divisors," */
        { 216, 33, 338, 553, 253, 9552, 1230 }  /* " 1 that has a prime number" */
    };

    AsIfSampleParams SP = {
        .temperature = 0.8f,
        .top_k = 40u,
        .top_p = 0.90f,
        .min_p = 0.05f,
        .seed = 0x20261220u
    };

    const size_t kv = (size_t)M.n_layers * M.n_heads_kv * LIVE * 64;
    const size_t nv = M.vocab;
    Reference ref[N_REQ];
    for (int r = 0; r < N_REQ; ++r) {
        Reference *a = &ref[r];
        a->k = page_record(kv);
        a->v = page_record(kv);
        a->scores = page_record(N_GEN*nv);
        for (uint32_t p = 0; p < N_PRE; ++p)
            asif_smol_forward_token(&M,p,prefix[p],LIVE,a->k,a->v,NULL,NULL);
        for (uint32_t s = 0; s < N_SUF; ++s)
            asif_smol_forward_token(&M,N_PRE+s,suffixes[r][s],LIVE,a->k,a->v,
                                    s+1 == N_SUF ? a->scores : NULL,NULL);
        for (uint32_t g = 0; g < N_GEN; ++g) {
            float *row = a->scores + g*nv;
            if (g) asif_smol_forward_token(&M,N_PRE+N_SUF+g-1,a->id[g-1],LIVE,
                                           a->k,a->v,row,NULL);
            for (size_t j = 0; j < nv; ++j) if (!isfinite(row[j])) return 1;
            a->id[g] = asif_sample_token(row,nv,SP,r,g,&a->nucleus[g]);
            if (a->id[g] >= nv) return 1;
        }
    }

    AsIfPool *threads = asif_pool_create(8);
    if (!threads ||
        schedule(&M,threads,SP,prefix,suffixes,ref,16,(int[]){0,1,2,3}) ||
        schedule(&M,threads,SP,prefix,suffixes,ref,7,(int[]){3,1,0,2}) ||
        asif_pool_destroy(threads)) return 1;
    if (argc == 4 && save(argv[3],ref,N_GEN*nv,kv)) return 1;
    const float *logits_req2_step0 = ref[2].scores;
    /* Sensitivity control: real SmolLM2-135M logit perturbation across 1000 Philox draws */
    float *noisy = page_record(M.vocab);
    int flips[3] = { 0, 0, 0 };
    const float eps_arr[3] = { 1e-4f, 1e-3f, 1e-2f };
    for (int e = 0; e < 3; e++) {
        uint32_t rng = 0x13579BDFu ^ (uint32_t)(e * 2654435761u);
        for (size_t i = 0; i < M.vocab; i++) {
            rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
            float sgn = (rng & 1u) ? 1.0f : -1.0f;
            noisy[i] = logits_req2_step0[i] + sgn * eps_arr[e];
        }
        /* Precompute base & perturbed probabilities once, then test 1000 Philox draws! */
        float *p_base = page_record(M.vocab);
        float *p_pert = page_record(M.vocab);
        float inv_t = 1.0f / SP.temperature;
        asif_softmax_temp_pow2(logits_req2_step0, p_base, M.vocab, inv_t);
        asif_softmax_temp_pow2(noisy, p_pert, M.vocab, inv_t);
        AsIfSampleCand cb[256], cp[256];
        size_t lb = 0, lp = 0;
        for (size_t i = 0; i < M.vocab; i++) {
            asif_topk_insert(cb, &lb, SP.top_k, (AsIfSampleCand){ p_base[i], (uint32_t)i });
            asif_topk_insert(cp, &lp, SP.top_k, (AsIfSampleCand){ p_pert[i], (uint32_t)i });
        }
        free(p_base); free(p_pert);
        size_t nb = 1u, np = 1u;
        float mb = SP.min_p * cb[0].prob, mp = SP.min_p * cp[0].prob;
        for (size_t i = 1; i < lb; i++) if (cb[i].prob >= mb) cb[nb++] = cb[i];
        for (size_t i = 1; i < lp; i++) if (cp[i].prob >= mp) cp[np++] = cp[i];
        float cumb = 0.0f, cump = 0.0f;
        size_t nucb = 0, nucp = 0;
        for (size_t i = 0; i < nb; i++) { cumb += cb[i].prob; nucb = i + 1u; if (cumb >= SP.top_p) break; }
        for (size_t i = 0; i < np; i++) { cump += cp[i].prob; nucp = i + 1u; if (cump >= SP.top_p) break; }
        for (uint32_t step = 0; step < 1000u; step++) {
            float u = asif_philox_uniform_f32(SP.seed, 2u, step);
            float tb = u * cumb, tp = u * cump, ab = 0.0f, ap = 0.0f;
            uint32_t idb = cb[nucb - 1u].idx, idp = cp[nucp - 1u].idx;
            for (size_t i = 0; i + 1u < nucb; i++) { ab += cb[i].prob; if (tb < ab) { idb = cb[i].idx; break; } }
            for (size_t i = 0; i + 1u < nucp; i++) { ap += cp[i].prob; if (tp < ap) { idp = cp[i].idx; break; } }
            if (idb != idp) flips[e]++;
        }
    }
    free(noisy);
    printf("Logit-drift sensitivity (req[2], 1000 Philox draws): eps=1e-4 -> %d/1000 flips, eps=1e-3 -> %d/1000 flips, eps=1e-2 -> %d/1000 flips\n",
           flips[0], flips[1], flips[2]);
    for (int r = 0; r < N_REQ; r++) {
        printf("  req[%d] (nuc0=%zu): \"", r, ref[r].nucleus[0]);
        for (int g = 0; g < N_GEN; g++) {
            if (M.vocab_tokens && ref[r].id[g] < M.vocab)
                asif_print_gpt2_piece(M.vocab_tokens[ref[r].id[g]]);
        }
        printf("\"\n");
    }

    for (int r = 0; r < N_REQ; r++) {
        free(ref[r].scores);
        free(ref[r].k);
        free(ref[r].v);
    }
    asif_smol_free(&M);
    return 0;
}
