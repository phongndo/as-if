// Times kmeans_Lloyd of an unchanged kmeans.c of R: two rounds from given centres.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../clock.h"

void kmeans_Lloyd(double *, int *, int *, double *, int *, int *, int *, int *, double *);
void error(const char *text, ...) { puts(text), abort(); }
void warning(const char *text, ...) { puts(text), abort(); }
void Rprintf(const char *text, ...) { puts(text), abort(); }

// x holds n points by column. out holds k centres of p columns, k sums, n labels, k counts and
// the number of rounds.
uint64_t nest_kmeans(double *x, int n, int p, int k, void *out, uint64_t reps) {
    double *centres = out, *sums = centres + (size_t)k * p;
    int *labels = (int *)(sums + k), *counts = labels + n;
    uint64_t begin = ns();
    for (uint64_t r = 0; r < reps; r++) {
        for (int j = 0; j < k; j++)
            for (int c = 0; c < p; c++) centres[j + (size_t)k * c] = x[j * (n / k) + (size_t)n * c];
        counts[k] = 2;
        kmeans_Lloyd(x, &n, &p, centres, &k, labels, counts + k, counts, sums);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    return ns() - begin;
}
