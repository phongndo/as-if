#define _FILE_OFFSET_BITS 64
#define _POSIX_C_SOURCE 200809L
/* Exact BF16 dots against rows of a verified raw BF16 matrix. Each input
 * contributes a signed significand in units of 2^(power-133). Return 16
 * signed coefficients of base 2^32 in units of 2^-266. Even if all 4096
 * terms enter the same bin its magnitude is < 2^(12+8+8+31) = 2^59. */
#include <stdint.h>
#include <stdio.h>
#include <sys/types.h>

enum { WIDTH = 4096, BINS = 16 };

static int parts(uint16_t x, unsigned *power, int *mant) {
    unsigned exp = x >> 7 & 255;
    if (exp == 255) return 0;
    *power = exp ? exp-1 : 0;
    *mant = ((x & 127) + (exp ? 128 : 0)) * ((x >> 15) ? -1 : 1);
    return 1;
}

static int run(FILE *matrix) {
    uint64_t offset;
    uint32_t cols, rows;
    uint16_t data[WIDTH];
    unsigned shift[WIDTH];
    int values[WIDTH];
    if (fread(&offset,8,1,stdin)!=1 || fread(&rows,4,1,stdin)!=1 ||
        fread(&cols,4,1,stdin)!=1 || !rows || rows>151936 || !cols ||
        cols>WIDTH || offset>INT64_MAX || fseeko(matrix,(off_t)offset,SEEK_SET) ||
        fread(data,2,cols,stdin)!=cols || fgetc(stdin)!=EOF || ferror(stdin)) return 1;
    for (uint32_t j=0; j<cols; ++j)
        if (!parts(data[j], &shift[j], &values[j])) return 1;
    for (uint32_t i=0; i<rows; ++i) {
        int64_t coeff[BINS] = {0};
        if (fread(data,2,cols,matrix)!=cols) return 1;
        for (uint32_t j=0; j<cols; ++j) {
            unsigned p;
            int m;
            if (!parts(data[j], &p, &m)) return 1;
            p += shift[j]; /* 0..506 */
            coeff[p>>5] += (int64_t)(m * values[j]) * (INT64_C(1) << (p&31));
        }
        if (fwrite(coeff, sizeof coeff, 1, stdout)!=1) return 1;
    }
    return fflush(stdout)!=0;
}

int main(int argc,char **argv) {
    uint16_t one = 1;
    if (argc!=2 || *(unsigned char *)&one!=1) return 2;
    FILE *f = fopen(argv[1],"rb");
    if (!f) return 2;
    int rc = run(f);
    return fclose(f) ? 2 : rc;
}
