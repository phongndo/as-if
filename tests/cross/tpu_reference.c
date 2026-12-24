/* The functions of kernels/math64 and kernels/x86_64/math_core_cr.h over arrays of words, as the
 * reference for tests/cross/tpu_hlo.py. Threads share the work.
 *
 * cc -O2 -march=native -ffp-contract=off -fno-fast-math -shared -fPIC -pthread */
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>

/* Written by tpu_hlo.py: the headers of the functions. */
#include "headers.h"

typedef void (*job)(long i, long end, const void *const *in, void *out);
typedef struct { job f; long i, end; const void *const *in; void *out; } part;

static void *work(void *p) {
    part *w = p;
    w->f(w->i, w->end, w->in, w->out);
    return 0;
}

static void spread(job f, long n, const void *const *in, void *out) {
    long cores = sysconf(_SC_NPROCESSORS_ONLN), k = cores < 1 ? 1 : cores > 256 ? 256 : cores;
    pthread_t id[256];
    part p[256];
    int made[256];
    for (long t = 0; t < k; t++) {
        p[t] = (part){f, n * t / k, n * (t + 1) / k, in, out};
        made[t] = pthread_create(&id[t], 0, work, &p[t]) == 0;
        if (!made[t]) work(&p[t]);
    }
    for (long t = 0; t < k; t++)
        if (made[t]) pthread_join(id[t], 0);
}

static double word64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static float word32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

/* Conversions as in AsIf/MathCore/C.lean and AsIf/Math64/C.lean: the truncated value modulo 2^width. */
static uint64_t whole(double x) {
    double r = fmod(trunc(x), 0x1p64);
    return r < 0 ? 0 - (uint64_t)-r : (uint64_t)r;
}

#define U(k) (((const uint32_t *)in[k])[i])
#define V(k) (((const uint64_t *)in[k])[i])
#define D(k) word64(((const uint64_t *)in[k])[i])
#define F(k) word32(((const uint32_t *)in[k])[i])
#define ENTRY(name, type, call)                                                                    \
    static void name##_part(long i, long end, const void *const *in, void *out) {                  \
        for (; i < end; i++) {                                                                     \
            type r = call;                                                                         \
            memcpy((char *)out + i * (long)sizeof r, &r, sizeof r);                                \
        }                                                                                          \
    }                                                                                              \
    void ref_##name(long n, const void *const *in, void *out) { spread(name##_part, n, in, out); }

#define D1(name) ENTRY(name, double, as_if_##name##_cr(D(0)))
#define D2(name) ENTRY(name, double, as_if_##name##_cr(D(0), D(1)))
#define D3(name) ENTRY(name, double, as_if_##name##_cr(D(0), D(1), D(2)))
#define F1(name) ENTRY(name, float, as_if_##name##_cr(F(0)))
#define F2(name) ENTRY(name, float, as_if_##name##_cr(F(0), F(1)))
#define F3(name) ENTRY(name, float, as_if_##name##_cr(F(0), F(1), F(2)))

/* Written by tpu_hlo.py: D1(exp) and so on. */
#include "entries.h"
