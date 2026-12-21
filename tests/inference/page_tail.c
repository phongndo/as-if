/* Keep a one-head caller with runtime parameters. The two-head test in
 * page_order.c produces different optimized code on the same host. */
#define _POSIX_C_SOURCE 200809L
#include "llm_paged_attn.h"
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    size_t b = strtoul(argv[1], NULL, 10), live = strtoul(argv[2], NULL, 10);
    if (!b || b > 32 || !live || live > 32)
        return 2;
    AsIfPagedKVPool p;
    AsIfPagedSeq s;
    if (asif_paged_pool_init(&p, 1, 1, b, (live + b - 1) / b, 0))
        return 2;
    asif_paged_seq_init(&s);
    float key[64] = {0}, val[64] = {0}, q[64] = {0}, out[64];
    for (size_t t = 0; t < live; ++t) {
        if (asif_paged_ensure_writable_block(&p, &s, t / b))
            return 2;
        if (t + 1 == live)
            val[0] = (float)live;
        asif_paged_write_kv_layer(&p, &s, 0, t, key, val);
        s.cur_len++;
    }
    memset(out, 0xff, sizeof out);
    /* All logits are zero. The last value must contribute exactly once. */
    asif_mha_pow2_paged_gqa(q, &p, &s, 0, out, 1, 1, live);
    float expected = (float)live * (1.0f / (float)live);
    printf("block=%zu live=%zu actual=%a expected=%a\n", b, live, out[0], expected);
    asif_paged_seq_release(&p, &s);
    asif_paged_pool_free(&p);
    return out[0] != expected;
}
