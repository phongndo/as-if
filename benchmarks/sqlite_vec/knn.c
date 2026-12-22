// Time whole nearest-neighbour queries in an in-memory SQLite table.
// Every arm links this object with its own build of sqlite-vec.c.
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "../clock.h"
#include "sqlite-vec.h"
#include "sqlite3.h"

enum { QUERIES = 10, K = 20 };
struct Index {
    sqlite3 *db;
    sqlite3_stmt *find;
    int dim;
    int8_t *queries;
};

static uint64_t word(uint64_t *s) {
    uint64_t z = *s += UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ z >> 30) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ z >> 27) * UINT64_C(0x94d049bb133111eb);
    return z ^ z >> 31;
}

static double normal(uint64_t *s) {
    double u = (double)((word(s) >> 11) + 1) * 0x1p-53, v = (double)(word(s) >> 11) * 0x1p-53;
    return sqrt(-2 * log(u)) * cos(6.283185307179586 * v);
}

// unit: a random direction quantized like vec_quantize_int8(x, 'unit').
// full: components that use the whole int8 range, with standard deviation 40.
static void vector(int8_t *x, int dim, int full, uint64_t *s) {
    double g[4096], sum = 0;
    for (int i = 0; i < dim; ++i) {
        g[i] = normal(s);
        sum += g[i] * g[i];
    }
    for (int i = 0; i < dim; ++i) {
        double t = full ? 40 * g[i] : (g[i] / sqrt(sum) + 1) / (2.0 / 255) - 128;
        x[i] = (int8_t)(t > 127 ? 127 : t < -128 ? -128 : t);
    }
}

static void check(int ok) {
    if (!ok) abort();
}

void *knn_open(int dim, int rows, const char *metric, int full, uint64_t seed) {
    struct Index *t = calloc(1, sizeof *t);
    check(t && dim <= 4096);
    t->dim = dim;
    check(sqlite3_open(":memory:", &t->db) == SQLITE_OK);
    check(sqlite3_vec_init(t->db, 0, 0) == SQLITE_OK);
    char *sql = sqlite3_mprintf(
        "create virtual table t using vec0(e int8[%d] distance_metric=%s)", dim, metric);
    check(sqlite3_exec(t->db, sql, 0, 0, 0) == SQLITE_OK);
    sqlite3_free(sql);
    check(sqlite3_exec(t->db, "begin", 0, 0, 0) == SQLITE_OK);
    sqlite3_stmt *put;
    check(sqlite3_prepare_v2(t->db, "insert into t(rowid, e) values (?, vec_int8(?))", -1, &put, 0) ==
          SQLITE_OK);
    int8_t *x = malloc((size_t)dim);
    for (int i = 0; i < rows; ++i) {
        vector(x, dim, full, &seed);
        sqlite3_bind_int(put, 1, i + 1);
        sqlite3_bind_blob(put, 2, x, dim, SQLITE_STATIC);
        check(sqlite3_step(put) == SQLITE_DONE && sqlite3_reset(put) == SQLITE_OK);
    }
    free(x);
    sqlite3_finalize(put);
    check(sqlite3_exec(t->db, "commit", 0, 0, 0) == SQLITE_OK);
    t->queries = malloc((size_t)dim * QUERIES);
    for (int q = 0; q < QUERIES; ++q) vector(t->queries + q * dim, dim, full, &seed);
    check(sqlite3_prepare_v2(t->db,
              "select rowid, distance from t where e match vec_int8(?) and k = 20 order by distance",
              -1, &t->find, 0) == SQLITE_OK);
    return t;
}

void knn_close(void *p) {
    struct Index *t = p;
    sqlite3_finalize(t->find);
    sqlite3_close(t->db);
    free(t->queries);
    free(t);
}

// out receives QUERIES * K pairs of a rowid and the bits of its distance.
uint64_t knn_measure(void *p, uint64_t *out, size_t reps) {
    struct Index *t = p;
    uint64_t begin = ns();
    for (size_t r = 0; r < reps; ++r)
        for (int q = 0; q < QUERIES; ++q) {
            sqlite3_bind_blob(t->find, 1, t->queries + q * t->dim, t->dim, SQLITE_STATIC);
            for (int k = 0; k < K; ++k) {
                check(sqlite3_step(t->find) == SQLITE_ROW);
                double d = sqlite3_column_double(t->find, 1);
                out[2 * (q * K + k)] = (uint64_t)sqlite3_column_int64(t->find, 0);
                memcpy(&out[2 * (q * K + k) + 1], &d, sizeof d);
            }
            check(sqlite3_step(t->find) == SQLITE_DONE && sqlite3_reset(t->find) == SQLITE_OK);
        }
    return ns() - begin;
}
