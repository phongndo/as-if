#define _FILE_OFFSET_BITS 64
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

#include "../../../kernels/head_first.h"

static int search(const uint16_t *w, const int8_t *u, const HeadRow *info, size_t rows,
                  size_t n, const HeadQuery *q, HeadScore *upper, size_t *order) {
    HeadSearch result;
    if (!head_first(w, u, info, rows, n, q, upper, order, &result)) return 0;
    uint64_t ids[] = {result.floor, result.winner, result.visited, result.candidates};
    if (fwrite(ids,8,4,stdout)!=4 || fwrite(&result.score,16,1,stdout)!=1) return 0;
    for (size_t i = 0; i < result.visited; ++i) {
        uint64_t id = order[result.candidates-1-i];
        if (fwrite(&id,8,1,stdout)!=1) return 0;
    }
    return 1;
}

/* Offline driver. All integer fields, including int128, are little endian.
 * Input is offset:u64, rows/width/query count:u32, then BF16 query words.
 * With --bounds, output every interval for independent verification. */
static int run(FILE *fp, int dump, int first) {
    uint64_t start;
    uint32_t rows, n, count;
    if (fread(&start, 8, 1, stdin) != 1 || fread(&rows, 4, 1, stdin) != 1 ||
        fread(&n, 4, 1, stdin) != 1 || fread(&count, 4, 1, stdin) != 1 ||
        !rows || rows > 151936 || !n || n > HEAD_MAX_COLS || !count || count > 128 ||
        start > INT64_MAX || fseeko(fp, (off_t)start, SEEK_SET)) return 1;
    uint16_t *w = malloc((size_t)rows * n * sizeof(*w));
    int8_t *u = malloc((size_t)rows * n);
    HeadRow *info = malloc(rows * sizeof(*info));
    HeadScore *upper = malloc(rows * sizeof(*upper));
    HeadScore *lower = malloc(rows * sizeof(*lower));
    size_t *order = first ? malloc(rows * sizeof(*order)) : NULL;
    int rc = 1;
    if (!w || !u || !info || !upper || !lower || (first && !order)) goto finish;
    if (fread(w, sizeof(*w), rows * n, fp) != rows * n) goto finish;
    for (size_t i = 0; i < rows; ++i) {
        if (!head_pack(w + i*n, n, u + i*n, info + i)) {
            fprintf(stderr, "unsupported weight row %zu\n", i);
            goto finish;
        }
    }
    for (size_t h = 0; h < count; ++h) {
        uint16_t x[HEAD_MAX_COLS];
        HeadQuery q;
        HeadChoice result;
        if (fread(x, sizeof(*x), n, stdin) != n || !head_query(x, n, &q)) {
            fprintf(stderr, "unsupported query %zu\n", h);
            goto finish;
        }
        if (first) {
            if (!search(w,u,info,rows,n,&q,upper,order)) goto finish;
            continue;
        }
        if (!head_choose(w, u, info, rows, n, &q, upper, &result)) goto finish;
        uint64_t ids[3] = {result.seed, result.winner, result.visited};
        if (fwrite(ids,8,3,stdout) != 3 || fwrite(&result.score,16,1,stdout) != 1)
            goto finish;
        if (dump) {
            for (size_t i = 0; i < rows; ++i)
                lower[i] = upper[i] - 2 * head_radius(info[i], &q);
            if (fwrite(lower,16,rows,stdout) != rows ||
                fwrite(upper,16,rows,stdout) != rows) goto finish;
        }
    }
    if (fgetc(stdin) == EOF && !ferror(stdin) && !fflush(stdout)) rc = 0;
finish:
    free(w); free(u); free(info); free(upper); free(lower);
    free(order);
    return rc;
}

/* The kernels must refuse 0 and 4097 columns themselves. The bound is a literal here,
 * because run() reads the same constant as they do. From 16384 columns on, the 32-bit
 * lanes of head_inner overflow. */
static int refuses_width(void) {
    static uint16_t words[4097];
    static int8_t codes[4097];
    static HeadQuery q;
    for (int over = 0; over < 2; ++over) {
        size_t n = over ? 4097 : 0, order[1];
        HeadRow row = {1, 0, 0};
        HeadScore upper[1];
        HeadChoice choice;
        HeadSearch found;
        if (head_pack(words, n, codes, &row) || head_query(words, n, &q) ||
            head_choose(words, codes, &row, 1, n, &q, upper, &choice) ||
            head_first(words, codes, &row, 1, n, &q, upper, order, &found)) return 0;
    }
    return 1;
}

/* Compare all decoded lattice integers and both rejected domains with a
 * representation-independent checker. The external square probes are
 * restricted to the same [0,2^124] interval as the implementation. */
static int components(void) {
    if (!refuses_width()) {
        fprintf(stderr, "accepted 0 or 4097 columns\n");
        return 1;
    }
    for (int part = 0; part < 2; ++part)
        for (uint32_t i = 0; i <= UINT16_MAX; ++i) {
            int64_t v;
            if (!head_decode((uint16_t)i, part ? 0x4300 : 0x3f80, &v))
                v = INT64_MIN;
            if (fwrite(&v, 8, 1, stdout) != 1) return 1;
        }
    for (;;) {
        HeadSquare x;
        size_t n = fread(&x,1,16,stdin);
        if (!n) return ferror(stdin) || fflush(stdout);
        if (n != 16 || x > ((HeadSquare)1 << 124)) return 1;
        uint64_t q = head_ceil_root(x);
        if (fwrite(&q,8,1,stdout) != 1) return 1;
    }
}

int main(int argc, char **argv) {
    uint16_t one = 1;
    int first = argc==3 && !strcmp(argv[2],"--first");
    if ((!first && argc != 2 && (argc != 3 || strcmp(argv[2],"--bounds"))) ||
        *(uint8_t *)&one != 1 || sizeof(HeadScore) != 16) return 2;
    if (argc == 2 && !strcmp(argv[1],"--components")) return components();
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) return 2;
    int rc = run(fp, argc == 3 && !first, first);
    return fclose(fp) ? 2 : rc;
}
