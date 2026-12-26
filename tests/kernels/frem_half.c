// Every pair of binary16 words against fmod in binary64, which holds both
// operands and every remainder exactly.
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { WORDS = 65536, THREADS = 16, LIMIT = 4096 };
void half_loop(_Float16 *restrict, const _Float16 *restrict, _Float16, size_t);

static atomic_int next;
static atomic_long pairs, slow, nans, wrong;

static uint16_t word(_Float16 x) { uint16_t u; memcpy(&u, &x, sizeof u); return u; }
static _Float16 half(int i) {
    uint16_t u = (uint16_t)i;
    _Float16 x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static void *work(void *unused) {
    static _Thread_local _Float16 x[WORDS], y[WORDS];
    (void)unused;
    for (int i = 0; i < WORDS; ++i) x[i] = half(i);
    for (int j; (j = atomic_fetch_add(&next, 1)) < WORDS;) {
        const _Float16 c = half(j);
        long checked = 0, s = 0, n = 0, w = 0;
        half_loop(y, x, c, WORDS);
        for (int i = 0; i < WORDS; ++i) {
            double g = fmod((double)x[i], (double)c);
            _Float16 want = (_Float16)g;
            int bad = word(y[i]) != word(want);
            s += !(fabs((double)x[i] / (double)c) < LIMIT);
            n += g != g;
            if (x[i] != x[i] && c != c) bad = y[i] == y[i];  // Either NaN will do.
            if (g == g && (double)want != g) bad = 1;
            if (bad && w++ == 0 && atomic_load(&wrong) == 0)
                printf("fmod(%04x, %04x) = %04x, got %04x\n", (unsigned)i, (unsigned)j, word(want), word(y[i]));
            ++checked;
        }
        slow += s;
        nans += n;
        wrong += w;
        pairs += checked;
        if (checked != WORDS) break;  // A short row already rules out a complete sweep.
    }
    return NULL;
}

int main(void) {
    pthread_t t[THREADS];
    for (int i = 0; i < THREADS; ++i)
        if (pthread_create(t + i, NULL, work, NULL)) return 2;
    for (int i = 0; i < THREADS; ++i)
        if (pthread_join(t[i], NULL)) return 2;
    printf("11 bits: pairs %ld slow or no quotient %ld nan %ld wrong %ld\n", (long)pairs,
           (long)slow, (long)nans, (long)wrong);
    if (pairs != (long)WORDS * WORDS) {
        fprintf(stderr, "Incomplete binary16 sweep: compared %ld of %ld pairs\n",
                (long)pairs, (long)WORDS * WORDS);
        return 1;
    }
    return wrong != 0;
}
