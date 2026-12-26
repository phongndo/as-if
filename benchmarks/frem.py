"""Time the FRem pass on fmod loops and on whole DuckDB queries.

See frem-plan.md. --check compares every output without timing. The DuckDB
libraries come from benchmarks/duckdb/build.sh.
"""

import argparse
import ctypes as ct
import os
import shutil
import time
from pathlib import Path

from trial import Buffer, Session, digest

BUILD = Path("build")
FRESH = BUILD / "fresh-frem"
SEEDS = (11, 29, 47)
LOOP_LIBS = [BUILD / "bench-frem.so", BUILD / "bench-frem-alt.so"]
LEVELS = {"sse2": 0, "avx2": 1, "znver5": 2}
ARMS = {"stock": 0, "pass": 1, "sleef": 2, "gcc": 3}
TYPES = {"f32": 0, "f64": 1}
KINDS = ("small", "below", "million", "large", "huge", "mixed", "invalid")
LENGTHS = (3, 4, 8, 16, 31, 64, 1024, 65536)
DUCK = BUILD / "duckdb"
DUCK_ARMS = ("stock", "pass", "sleef", "gcc")
# Plain x86-64, as released binaries are built, and x86-64-v3.
DUCK_TARGETS = ("v1", "v3")
DUCK_LIBS = [
    DUCK / t / f"duck-{t}-{a}{alt}.so"
    for t in DUCK_TARGETS
    for alt in ("", "-alt")
    for a in DUCK_ARMS
]
ROWS = 5_000_000


def loop_cells():
    """(loop, level, type, length, input kind, baseline)."""
    for level in LEVELS:
        for real in TYPES:
            for loop in ("take_two", "take_one", "take_wrap"):
                for n in LENGTHS:
                    for kind in KINDS if loop == "take_two" else KINDS[:1]:
                        # SLEEF returns NaNs of another sign.
                        for base in ("stock", "sleef")[: 1 if kind == "invalid" else 2]:
                            yield loop, level, real, n, kind, base
            yield "take_two", level, real, 1024, "small", "gcc"
            for n in (16, 1024):
                yield "keep_chain", level, real, n, "small", "stock"


def bind_loops(path):
    lib = ct.CDLL(str(path.resolve()))
    size, ptr = ct.c_size_t, ct.c_void_p
    lib.frem_inputs.argtypes = [ptr, ptr, size, ct.c_int, ct.c_int, ct.c_uint64]
    lib.frem_inputs.restype = None
    lib.frem_measure.argtypes = [ct.c_char_p, *[ct.c_int] * 3, *[ptr] * 3, *[size] * 3]
    lib.frem_measure.restype = ct.c_uint64
    return lib


def loop(session, lib, label, seed, cell):
    name, level, real, n, kind, base = cell
    wide = TYPES[real]
    rows = max(1, 2048 // n)
    count, size = n * rows, 8 if wide else 4
    x, d, out, want = (Buffer(count * size) for _ in range(4))
    lib.frem_inputs(x.ptr, d.ptr, count, wide, KINDS.index(kind), seed)

    def call(arm, to, reps):
        t = lib.frem_measure(
            name.encode(), LEVELS[level], wide, ARMS[arm], to.ptr, x.ptr, d.ptr, n, rows, reps
        )  # fmt: skip
        if not t:
            raise ValueError(f"no build {arm} of {name}")
        return t

    call("stock", want, 1)
    run(
        session,
        label,
        seed,
        f"{name}-{level}-{real}-{kind}-{n}x{rows}",
        digest(bytes(x.view) + bytes(d.view)),
        want.view,
        out,
        base,
        lambda arm, reps: call(arm, out, reps),
        count,
    )


# Name, expression over t(a, big, huge, d, f, k), and baselines. The last is a control.
QUERIES = (
    ("const", "sum(a % 360::DOUBLE) FROM t", ("stock", "sleef", "gcc")),
    ("column", "sum(a % d) FROM t", ("stock", "sleef")),
    ("float", "sum(f % 360::FLOAT) FROM t", ("stock", "sleef")),
    ("wrap", "sum((a + 180::DOUBLE) % 360::DOUBLE - 180::DOUBLE) FROM t", ("stock", "sleef")),
    ("big", "sum(big % 360::DOUBLE) FROM t", ("stock", "sleef")),
    ("huge", "sum(huge % 360::DOUBLE) FROM t", ("stock", "sleef")),
    ("filter", "count(*)::DOUBLE FROM t WHERE a % 360::DOUBLE < 10", ("stock", "sleef")),
    ("group", "max(s) FROM (SELECT sum(a % 360::DOUBLE) s FROM t GROUP BY k)", ("stock", "sleef")),
    ("nofmod", "sum(a + 360::DOUBLE) FROM t", ("stock",)),
)  # fmt: skip
TABLE = """CREATE TABLE t AS SELECT (random() * 7200 - 3600)::DOUBLE a,
  (random() * 1e6)::DOUBLE big, (random() * 1e17)::DOUBLE huge,
  (random() * 100 + 0.5)::DOUBLE d, (random() * 7200 - 3600)::FLOAT f, (i % 64)::INT k
  FROM range({rows}) r(i)"""
# Special values against each other, then drawn values with nulls and selections.
CHECKS = """CREATE TABLE s AS SELECT unnest([0, -0.0, 'inf', '-inf', 'nan', NULL, 5e-324,
  -5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, -1.7976931348623157e308, 1,
  -1, 3, 360, 0.1, -0.1, 1e300, 1e-300, 9007199254740992, 4503599627370497.5,
  521862.045173469, 31.048432006988875, 1e22, -7.5, 2.5]::DOUBLE[]) v;
CREATE TABLE r AS SELECT i,
  CASE WHEN i % 97 = 0 THEN NULL ELSE (random() - 0.5) * pow(10, random() * 40 - 20) END a,
  CASE WHEN i % 89 = 0 THEN 0 WHEN i % 83 = 0 THEN NULL
       ELSE (random() - 0.5) * pow(10, random() * 40 - 20) END d,
  (random() - 0.5) * 1e6 e, random() * 100 + 0.5 c FROM range(1000000) t(i)"""
CHECKED = (
    "SELECT x.v % y.v FROM s x, s y",
    "SELECT TRY_CAST(x.v AS FLOAT) % TRY_CAST(y.v AS FLOAT) FROM s x, s y",
    (
        "SELECT a % d, e % c, e % 360::DOUBLE, a % 1e-5::DOUBLE, 1e10::DOUBLE % c, "
        "e % 0::DOUBLE, a % 'inf'::DOUBLE FROM r"
    ),
    (
        "SELECT a::FLOAT % d::FLOAT, e::FLOAT % c::FLOAT, e::FLOAT % 360::FLOAT, "
        "e::FLOAT % 0::FLOAT FROM r"
    ),
    "SELECT e % c, e::FLOAT % c::FLOAT FROM r WHERE i % 3 = 1 AND a > 0",
)

FLOATS = (1, 9, 10, 11, 12, 14)


class Result(ct.Structure):
    _fields_ = (("counts", ct.c_uint64 * 3), ("pointers", ct.c_void_p * 3))


class Duck:
    """One in-memory database, single-threaded, through DuckDB's C interface."""

    def __init__(self, path):
        self.lib = lib = ct.CDLL(str(path.resolve()), mode=os.RTLD_LOCAL | os.RTLD_NOW)
        ptr, big = ct.c_void_p, ct.c_uint64
        for name, result, arguments in (
            ("open", ct.c_int, [ct.c_char_p, ptr]),
            ("connect", ct.c_int, [ptr, ptr]),
            ("query", ct.c_int, [ptr, ct.c_char_p, ptr]),
            ("result_error", ct.c_char_p, [ptr]),
            ("destroy_result", None, [ptr]),
            ("disconnect", None, [ptr]),
            ("close", None, [ptr]),
            ("column_count", big, [ptr]),
            ("fetch_chunk", ptr, [Result]),
            ("destroy_data_chunk", None, [ptr]),
            ("data_chunk_get_size", big, [ptr]),
            ("data_chunk_get_vector", ptr, [ptr, big]),
            ("vector_get_data", ptr, [ptr]),
            ("vector_get_validity", ptr, [ptr]),
            ("column_type", ct.c_int, [ptr, big]),
        ):
            f = getattr(lib, f"duckdb_{name}")
            f.restype, f.argtypes = result, arguments
        self.db, self.con = ptr(), ptr()
        if lib.duckdb_open(None, ct.byref(self.db)):
            raise ValueError("duckdb_open")
        if lib.duckdb_connect(self.db, ct.byref(self.con)):
            raise ValueError("duckdb_connect")
        self.columns("SET threads = 1")

    def close(self):
        self.lib.duckdb_disconnect(ct.byref(self.con))
        self.lib.duckdb_close(ct.byref(self.db))

    def columns(self, sql):
        """Run sql. Return the bytes of each column, with a mask of its nulls."""
        lib, r = self.lib, Result()
        if lib.duckdb_query(self.con, sql.encode(), ct.byref(r)):
            raise ValueError(lib.duckdb_result_error(ct.byref(r)).decode())
        n = lib.duckdb_column_count(ct.byref(r))
        # Sizes of FLOAT and DOUBLE. No other type is read.
        size = [
            {10: 4, 11: 8}.get(lib.duckdb_column_type(ct.byref(r), j), 0)
            for j in range(n)
        ]
        out = [bytearray() for _ in range(n)]
        while chunk := lib.duckdb_fetch_chunk(r):
            rows = lib.duckdb_data_chunk_get_size(chunk)
            for j in range(n):
                if size[j]:
                    v = lib.duckdb_data_chunk_get_vector(chunk, j)
                    data = ct.string_at(lib.duckdb_vector_get_data(v), rows * size[j])
                    mask = lib.duckdb_vector_get_validity(v)
                    if mask:
                        valid = ct.string_at(mask, (rows + 63) // 64 * 8)
                        data = b"".join(
                            data[i * size[j] :][: size[j]]
                            if valid[i // 8] >> i % 8 & 1
                            else b"NULL"
                            for i in range(rows)
                        )
                    out[j] += data
            c = ct.c_void_p(chunk)
            lib.duckdb_destroy_data_chunk(ct.byref(c))
        lib.duckdb_destroy_result(ct.byref(r))
        return [bytes(c) for c in out]

    def measure(self, sql, to, reps):
        begin = time.monotonic_ns()
        for _ in range(reps):
            answer = self.columns(sql)[0]
        elapsed = time.monotonic_ns() - begin
        to.view[:] = answer
        return elapsed


def different(want, found, size):
    """Count values with other bits, and those that are not just another NaN."""
    kind = "f" if size == 4 else "d"
    n = len(want) // size * size
    a, b = (memoryview(x[:n]).cast(kind) for x in (want, found))
    bits = "I" if size == 4 else "Q"
    u, v = (memoryview(x[:n]).cast(bits) for x in (want, found))
    other = [i for i in range(len(u)) if u[i] != v[i]]
    return len(other), sum(not (a[i] != a[i] and b[i] != b[i]) for i in other)


def duck_checks(copies):
    """Compare every row of every arm with stock.

    SLEEF's fmod has a limited range, so its differences are only counted.
    """
    want = None
    for path in copies:
        db = Duck(path)
        db.columns("SELECT setseed(0.25)")
        for statement in CHECKS.split(";"):
            db.columns(statement)
        found = [c for q in CHECKED for c in db.columns(q)]
        db.close()
        want = want or found
        if not found or not all(found):
            raise ValueError(f"{path}: an empty column")
        bad = [i for i, (a, b) in enumerate(zip(found, want, strict=True)) if a != b]
        if "sleef" in path.name:
            for i in bad:
                # Columns with nulls hold marks of another size.
                size = 4 if i in FLOATS else 8
                if b"NULL" in want[i]:
                    print(f"  {path.name} column {i}: differs, has nulls")
                else:
                    n, values = different(want[i], found[i], size)
                    print(
                        f"  {path.name} column {i}: {n} other words, {values} not NaN for NaN"
                    )
        elif bad:
            raise ValueError(f"{path}: columns {bad} differ")
    if not want:
        raise ValueError("no reference columns")
    print(
        f"duckdb: {len(want)} columns, {sum(map(len, want)):,} bytes equal except in SLEEF's arm"
    )


def duck(session, copies, target, alt, seed, rows):
    arms = {}
    for arm in DUCK_ARMS:
        db = arms[arm] = Duck(copies[f"duck-{target}-{arm}{alt}", seed])
        db.columns(f"SELECT setseed({seed / 100})")
        db.columns(TABLE.format(rows=rows))
    out = Buffer(8)
    for name, query, bases in QUERIES:
        want = arms["stock"].columns(f"SELECT {query}")[0]
        for base in bases:
            run(
                session,
                f"bench-duck{alt}",
                seed,
                f"{target}-{name}",
                digest(f"{query} {rows} {seed}".encode()),
                want,
                out,
                base,
                lambda arm, reps, q=query: arms[arm].measure(f"SELECT {q}", out, reps),
                rows,
            )
    for db in arms.values():
        db.close()


def run(session, label, seed, name, source, want, out, base, measure, units):
    if session is None:
        for arm in (base, "pass"):
            out.view[:] = bytes(255 - x for x in want)
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{label} {name} {arm} seed {seed}: outputs differ")
    else:
        session.pair(
            label, seed, name, source, want, out, base, "pass", measure, units=units
        )


def fresh(paths):
    """Copy each library once per seed. See exact-reduce-v3-plan.md."""
    shutil.rmtree(FRESH, ignore_errors=True)
    FRESH.mkdir()
    copies = {}
    for path in paths:
        for seed in SEEDS:
            to = FRESH / f"{path.stem}-s{seed}.so"
            with to.open("xb") as f:
                f.write(path.read_bytes())
                f.flush()
                os.fsync(f.fileno())
            copies[path.stem, seed] = to
    return copies


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("loops", "duck"))
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    libs = LOOP_LIBS if a.suite == "loops" else DUCK_LIBS
    copies = fresh(libs)
    session = None
    if a.out:
        session = Session(a.out, a.cpu, list(copies.values()), a.exploratory)
        session.metadata["artifacts"] = {
            str(f.relative_to(BUILD)): digest(f.read_bytes())
            for f in [BUILD / "FRem.so", BUILD / "FRemSleef.so",
                      *sorted(BUILD.glob("frem-*.o") if a.suite == "loops"
                              else DUCK.glob("*/ops-*.o"))]
        }  # fmt: skip
    if a.suite == "loops":
        for path in libs:
            for seed in SEEDS:
                lib = bind_loops(copies[path.stem, seed])
                for cell in loop_cells():
                    loop(session, lib, path.stem, seed, cell)
    else:
        if not session:
            duck_checks([v for k, v in copies.items() if k[1] == SEEDS[0]])
        for target in DUCK_TARGETS:
            for alt in ("", "-alt"):
                for seed in SEEDS:
                    duck(
                        session, copies, target, alt, seed, ROWS if session else 100_000
                    )
    if session:
        session.finish()
    else:
        print(f"{a.suite}: every output matches the stock build")


if __name__ == "__main__":
    main()
