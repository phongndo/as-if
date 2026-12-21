/* The weights can be computed independently without the contiguous
 * attention code or any exponential. V at position t is the t-th unit
 * vector. The two queries have binary logarithms of weights 0 and
 * t % 2 respectively. Column j must therefore read row j once.
 * Also used to test archived headers via -I. */
#define _POSIX_C_SOURCE 200809L
#include "llm_paged_attn.h"
#include <fenv.h>
#include <stdio.h>

enum { WIDTH = 64, HEADS = 2, WORDS = HEADS * WIDTH };

// Keep the page size and live length dynamic, even in the optimized build.
__attribute__((noinline)) static void
attention(const AsIfPagedKVPool *pool, const AsIfPagedSeq *seq, const float *query, float *out) {
    asif_mha_pow2_paged_gqa(query, pool, seq, 0, out, HEADS, 1, seq->cur_len);
}

static uint32_t bits(float y) {
    uint32_t v;
    memcpy(&v, &y, sizeof v);
    return v;
}

static unsigned cases, checked, errors;

static void test(size_t page, int scramble) {
    AsIfPagedKVPool p;
    AsIfPagedSeq s;
    size_t blocks = (WIDTH + page - 1) / page;
    if (asif_paged_pool_init(&p, 1, 1, page, blocks, scramble))
        abort();
    asif_paged_seq_init(&s);
    float q[WORDS] = {0}, out[WORDS];
    q[WIDTH] = 1;
    // Write physical slots by walking rows in each logical page. In
    // particular avoid the quotient/remainder indexing used in the reader.
    size_t t = 0;
    for (size_t b = 0; b < blocks; ++b) {
        if (asif_paged_ensure_writable_block(&p, &s, b))
            abort();
        int32_t phys = s.page_table[b];
        if (phys < 0 || (size_t)phys >= blocks)
            abort();
        for (size_t j = 0; j < page && t < WIDTH; ++j, ++t) {
            size_t offset = ((size_t)phys * page + j) * WIDTH;
            // RN32(RN32(ln 2)*RN32(log2 e))=1. The 1/8 head scale is exact.
            p.K_blocks[offset] = t % 2 ? 0x1.62e43p2f : 0.0f;
            p.V_blocks[offset + t] = 1.0f;
        }
    }
    if (t != WIDTH)
        abort();

    for (size_t n = 1; n <= WIDTH; ++n) {
        s.cur_len = n;
        memset(out, 0xff, sizeof out);
        attention(&p, &s, q, out);
        ++cases;
        for (size_t h = 0; h < HEADS; ++h) {
            float inv = 1.0f / (float)(n + h * (n / 2));
            for (size_t j = 0; j < WIDTH; ++j) {
                float want = j < n ? inv * (float)(1 + h * (j % 2)) : 0.0f;
                float got = out[h * WIDTH + j];
                ++checked;
                if (bits(got) != bits(want) && errors++ < 8)
                    fprintf(stderr,
                            "page=%zu scramble=%d live=%zu head=%zu row=%zu got=%08x want=%08x\n",
                            page, scramble, n, h, j, bits(got), bits(want));
            }
        }
    }
    asif_paged_seq_release(&p, &s);
    if (p.allocated_blocks)
        abort();
    asif_paged_pool_free(&p);
}

int main(void) {
    if (fegetround() != FE_TONEAREST)
        return 2;
    for (size_t page = 1; page <= 65; ++page) {
        test(page, 0);
        test(page, 1);
    }
    printf("paged basis pages=1..65 cases=%u words=%u errors=%u\n", cases, checked, errors);
    return errors != 0 || cases != 8320 || checked != 1064960;
}
