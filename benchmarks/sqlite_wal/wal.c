// Recovery of a SQLite database from its write-ahead log. The library holds an
// unmodified SQLite. The log is read from the page cache.
#include <sqlite3.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#include "../clock.h"

static int text(sqlite3 *d, const char *sql) { return sqlite3_exec(d, sql, 0, 0, 0); }

static int64_t number(sqlite3 *d, const char *sql) {
    sqlite3_stmt *q = 0;
    int64_t v = -1;
    if (sqlite3_prepare_v2(d, sql, -1, &q, 0) == SQLITE_OK && sqlite3_step(q) == SQLITE_ROW)
        v = sqlite3_column_int64(q, 0);
    sqlite3_finalize(q);
    return v;
}

// Leaves the database file empty of rows and every row in the log. Returns 0,
// or the line that failed.
int wal_make(const char *path, int page, int rows, int bytes, uint32_t seed) {
    static uint8_t blob[1 << 16];
    char sql[200];
    sqlite3 *d = 0;
    sqlite3_stmt *q = 0;
    seed |= 1;
    for (size_t i = 0; i < sizeof blob; ++i) {
        seed = seed * 1664525u + 1013904223u;
        blob[i] = (uint8_t)(seed >> 24);
    }
    if (bytes > 60000 || sqlite3_open(path, &d)) return __LINE__;
    // Closing must not move the log into the database.
    sqlite3_db_config(d, SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE, 1, 0);
    snprintf(sql, sizeof sql,
             "PRAGMA page_size=%d; PRAGMA journal_mode=WAL; PRAGMA synchronous=OFF;"
             "PRAGMA wal_autocheckpoint=0; CREATE TABLE t(a INTEGER PRIMARY KEY, b BLOB)", page);
    if (text(d, sql) || sqlite3_prepare_v2(d, "INSERT INTO t(b) VALUES(?)", -1, &q, 0)) return __LINE__;
    for (int i = 0; i < rows; ++i) {
        if (i % 100 == 0 && text(d, "BEGIN")) return __LINE__;
        sqlite3_bind_blob(q, 1, blob + i % 4999, bytes, SQLITE_STATIC);
        if (sqlite3_step(q) != SQLITE_DONE || sqlite3_reset(q)) return __LINE__;
        if ((i % 100 == 99 || i + 1 == rows) && text(d, "COMMIT")) return __LINE__;
    }
    sqlite3_finalize(q);
    return sqlite3_close(d) ? __LINE__ : 0;
}

// Opens the database without its shared index, so that SQLite must check every
// frame of the log. The page count comes from the last frame it accepts.
static uint64_t recover(const char *path, const char *index, int64_t *out, int full) {
    sqlite3 *d = 0;
    unlink(index);
    uint64_t begin = ns();
    int bad = sqlite3_open(path, &d);
    sqlite3_db_config(d, SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE, 1, 0);
    out[0] = bad ? -1 : number(d, "PRAGMA page_count");
    uint64_t t = ns() - begin;
    if (full) {
        out[0] = number(d, "SELECT count(*) FROM t");
        out[1] = number(d, "SELECT sum(length(b) + a * unicode(hex(b))) FROM t");
    }
    sqlite3_close(d);
    return t;
}

// Reads every row that recovery finds. Not timed.
void wal_rows(const char *path, int64_t out[2]) {
    char index[600];
    snprintf(index, sizeof index, "%s-shm", path);
    recover(path, index, out, 1);
}

uint64_t wal_measure(const char *path, int64_t *out, size_t reps) {
    char index[600];
    uint64_t t = 0;
    snprintf(index, sizeof index, "%s-shm", path);
    for (size_t r = 0; r < reps; ++r) t += recover(path, index, out, 0);
    return t;
}
