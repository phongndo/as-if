/* Predicted SGEMM outputs on a shared, 4096-wide BF16 lattice.
 * Two independent arithmetic implementations. Input framing matches
 * screen.c. Output is the one-query prediction followed by the sixteen
 * batch predictions, each in increasing row order, little-endian FP32. */
#define _FILE_OFFSET_BITS 64
#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WIDTH = 4096, MAX_ROWS = 151936, QUERIES = 16 };
typedef __int128 Wide;
typedef unsigned __int128 Mag;

/* Input units 2^-48. Count bits in the exact product lattice 2^-96.
 * Even 4096 terms of magnitude 2^103 with 4096 levels of relative
 * growth (1+2^-24)^4096 < 2 stay below 2^116. Every nonzero partial
 * has normal binary32 magnitude. */
static unsigned bits(Mag x) {
    uint64_t hi = (uint64_t)(x >> 64);
    return hi ? 128 - __builtin_clzll(hi) : 64 - __builtin_clzll((uint64_t)x);
}

static Wide rn(Wide z) {
    Mag x = z < 0 ? (Mag)-z : (Mag)z;
    if (x < ((Mag)1 << 24)) return z;
    unsigned d = bits(x) - 24;
    Mag unit = (Mag)1 << d;
    Mag k = x >> d;
    Mag r = x & (unit - 1);
    if (2*r > unit || (2*r == unit && (k & 1))) ++k;
    Wide y = (Wide)(k << d);
    return z < 0 ? -y : y;
}

static uint32_t encode(Wide z) {
    if (!z) return 0;
    Mag x = z < 0 ? (Mag)-z : (Mag)z;
    unsigned b = bits(x);
    Mag m = b <= 24 ? x << (24-b) : x >> (b-24);
    return ((uint32_t)(z < 0) << 31) | ((b + 30) << 23) | ((uint32_t)m & 0x7fffff);
}

typedef struct { int64_t z; float f; } Term;

static int load(FILE *fp, Term *out, uint16_t limit) {
    uint16_t raw[WIDTH];
    if (fread(raw, 2, WIDTH, fp) != WIDTH) return 0;
    for (size_t i = 0; i < WIDTH; ++i) {
        unsigned word = raw[i], x = word & 32767, e = x >> 7;
        if (x > limit || (x && e < 79)) return 0;
        uint64_t m = x ? (uint64_t)(128 + (x & 127)) << (e-79) : 0;
        if (m % 128) return 0;
        out[i].z = (int64_t)(m/128) * (word >> 15 ? -1 : 1);
        uint32_t u = word << 16;
        memcpy(&out[i].f, &u, 4);
    }
    return 1;
}

static uint32_t exact(const Term *w, const Term *x, int batch) {
    Wide a[32] = {0};
    for (int k = 0; k < WIDTH; ++k) {
        int i = batch ? (k % 32)/8 : k % 32;
        a[i] = rn(a[i] + (Wide)w[k].z*x[k].z);
    }
    if (batch) return encode(rn(rn(a[0]+a[1]) + rn(a[2]+a[3])));
    for (int d = 16; d; d >>= 1)
        for (int j = 0; j < d; ++j) a[j] = rn(a[j] + a[j+d]);
    return encode(a[0]);
}

static uint32_t native(const Term *w, const Term *x, int batch) {
    float a[32] = {0};
    if (batch) {
        for (int t = 0; t < 4; ++t)
            for (int k = 8*t; k < WIDTH; k += 32)
                for (int j = k; j < k+8; ++j) a[t] += w[j].f*x[j].f;
        a[0] = (a[0]+a[1]) + (a[2]+a[3]);
    } else {
        for (int k = 0; k < WIDTH; k += 32)
            for (int j = 0; j < 32; ++j) a[j] += w[k+j].f*x[k+j].f;
        for (int d = 16; d; d >>= 1)
            for (int j = 0; j < d; ++j) a[j] += a[j+d];
    }
    uint32_t value;
    memcpy(&value, a, 4);
    return value;
}

static int run(FILE *w, int integer) {
    uint64_t offset;
    uint32_t h[3];
    if (fread(&offset, 8, 1, stdin)!=1 || fread(h, 4, 3, stdin)!=3 ||
        offset>INT64_MAX || fseeko(w,(off_t)offset,SEEK_SET) ||
        h[0]==0 || h[0]>MAX_ROWS || h[1]!=WIDTH || h[2]!=QUERIES) return 1;
    static Term queries[QUERIES][WIDTH], row[WIDTH];
    static uint32_t result[QUERIES+1][MAX_ROWS];
    for (int j=0; j<QUERIES; ++j)
        if (!load(stdin, queries[j], 0x4300)) return 1;
    if (getchar()!=EOF || ferror(stdin)) return 1;
    for (uint32_t i=0; i<h[0]; ++i) {
        if (!load(w,row,0x3f80)) return 1;
        for (int j=0; j<=QUERIES; ++j) {
            const Term *x = queries[j ? j-1 : 0];
            result[j][i] = integer ? exact(row,x,j) : native(row,x,j);
        }
        if ((i+1)%16384==0) fprintf(stderr,"rows %u\n",i+1);
    }
    for (int j=0; j<=QUERIES; ++j)
        if (fwrite(result[j],4,h[0],stdout)!=h[0]) return 1;
    return fflush(stdout)!=0;
}

int main(int argc,char **argv) {
    uint32_t u=1;
    if (argc!=3 || !*(unsigned char *)&u || sizeof(float)!=4 || fegetround()!=FE_TONEAREST ||
        (strcmp(argv[2],"native") && strcmp(argv[2],"integer"))) return 2;
    FILE *w=fopen(argv[1],"rb");
    if (!w) return 2;
    int r=run(w,!strcmp(argv[2],"integer"));
    return fclose(w) || r;
}
