#define _FILE_OFFSET_BITS 64
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

#include "../../../kernels/head.h"

/* Offline driver. All integer fields, including int128, are little endian.
 * Input is offset:u64, rows/width/query count:u32, then BF16 query words.
 * With --bounds, output every interval for independent verification. */
static int run(FILE *fp, int dump) {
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
    int rc = 1;
    if (!w || !u || !info || !upper || !lower) goto finish;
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
    return rc;
}

int main(int argc, char **argv) {
    uint16_t one = 1;
    if ((argc != 2 && (argc != 3 || strcmp(argv[2],"--bounds"))) ||
        *(uint8_t *)&one != 1 || sizeof(HeadScore) != 16) return 2;
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) return 2;
    int rc = run(fp, argc == 3);
    return fclose(fp) ? 2 : rc;
}
