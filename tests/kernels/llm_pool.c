// Inject failures without changing process limits or the host configuration.
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int fail_at, requested, joined;
static int test_create(pthread_t *th, const pthread_attr_t *attr,
                       void *(*worker)(void *), void *arg) {
    if (requested++ == fail_at) return EAGAIN;
    return pthread_create(th, attr, worker, arg);
}

static int test_join(pthread_t th, void **result) {
    int rc = pthread_join(th, result);
    if (!rc) joined++;
    return rc;
}

#define pthread_create test_create
#define pthread_join test_join
#include "../../kernels/x86_64/llm_smol.h"
#undef pthread_create
#undef pthread_join

static void visit(void *ctx, size_t start, size_t end) {
    _Atomic unsigned *hits = ctx;
    for (size_t i = start; i < end; ++i) atomic_fetch_add_explicit(&hits[i], 1, memory_order_relaxed);
}

static void stride(void *ctx, size_t id, size_t size) {
    _Atomic unsigned *hits = ctx;
    for (size_t i = id; i < 67; i += size) atomic_fetch_add_explicit(&hits[i], 1, memory_order_relaxed);
}

static int exercise(AsIfPool *p) {
    _Atomic unsigned hits[67];
    for (size_t i = 0; i < 67; ++i) atomic_init(&hits[i], 0);
    for (size_t n = 0; n <= 67; ++n) {
        asif_pool_for(p, n, visit, hits);
        asif_pool_strided(p, stride, hits);
        for (size_t i = 0; i < 67; ++i)
            if (atomic_load_explicit(&hits[i], memory_order_relaxed) != n + 1 + (i < n ? n - i : 0)) return 1;
    }
    return 0;
}

int main(void) {
    alarm(30);
    for (fail_at = 0; fail_at < 7; ++fail_at) {
        requested = joined = 0;
        AsIfPool *p = asif_pool_create(8);
        if (p || requested != fail_at + 1 || joined != fail_at) {
            fprintf(stderr, "creation %d failed, pool size=%d attempts=%d joined=%d\n",
                    fail_at, p ? p->n_threads : 0, requested, joined);
            return 1;
        }
        if (exercise(p)) return 1;
    }
    fail_at = -1;
    for (int nt = 1; nt <= 16; ++nt) {
        requested = joined = 0;
        AsIfPool *p = asif_pool_create(nt);
        if (!p || p->n_threads != nt || exercise(p)) return 1;
        if (asif_pool_destroy(p)) return 1;
        if (requested != nt - 1 || joined != nt - 1) return 1;
    }
    puts("Pool failure cleanup, serial fallback and exact range/stride coverage passed");
    return 0;
}
