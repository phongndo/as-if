"""Time DuckDB's array functions with rows summed side by side.

See array-tile-plan.md. --check compares every output without timing. The DuckDB
libraries come from benchmarks/duckdb/build-array.sh. The vectors are the token
embeddings of SmolLM2-135M (tools/reference.py smol), scaled to unit length.
"""

import argparse
import array
import ctypes as ct
import math
import sys
from pathlib import Path
from typing import TYPE_CHECKING

import frem
from frem import SEEDS, Duck
from trial import Buffer, Session, digest

if TYPE_CHECKING:
    from kernels.tpu.asif_smol_tpu import (
        SMOL_BF16_SHA256,
        check_gguf,
        parse_gguf_header,
    )
else:
    sys.path.insert(0, str(Path("kernels/tpu").resolve()))
    from asif_smol_tpu import SMOL_BF16_SHA256, check_gguf, parse_gguf_header

BUILD = Path("build")
frem.FRESH = BUILD / "fresh-array"
DUCK = BUILD / "duckdb-array"
MODEL = Path(".local/refs/smol-bf16.gguf")
WIDTH = 576
ARMS = ("stock", "tile", "lanes", "gcc")
TARGETS = ("v1", "v3")
ALTS = ("", "-alt")


def near(function, table="t", column="v", kind=f"FLOAT[{WIDTH}]", where=""):
    """The ten nearest rows. Rounding does not change the ids, so every arm returns them."""
    return (
        f"SELECT i FROM {table} {where} ORDER BY {function}({column}, "
        f"getvariable('{table}{column}')::{kind}), i LIMIT 10"
    )


# Name, query and baselines. The last is a control without an array function.
ALL = ("stock", "gcc", "lanes")
QUERIES = (
    ("cosine", near("array_cosine_distance"), ALL),
    ("l2", near("array_distance"), ALL),
    ("dot", near("array_negative_inner_product"), ALL),
    (
        "range",
        (
            "SELECT count(*)::DOUBLE FROM t WHERE array_cosine_similarity(v, "
            f"getvariable('tv')::FLOAT[{WIDTH}]) > 0.2"
        ),
        ("stock",),
    ),
    (
        "pairs",
        "SELECT count(*)::DOUBLE FROM t WHERE array_cosine_similarity(v, w) > 0.2",
        ("stock", "lanes"),
    ),
    ("filter", near("array_cosine_distance", where="WHERE k < 24"), ("stock",)),
    ("w384", near("array_cosine_distance", "u", "a", "FLOAT[384]"), ("stock", "lanes")),
    ("w128", near("array_cosine_distance", "u", "b", "FLOAT[128]"), ("stock", "lanes")),
    ("l2-w128", near("array_distance", "u", "b", "FLOAT[128]"), ("stock", "lanes")),
    ("w16", near("array_cosine_distance", "u", "c", "FLOAT[16]"), ("stock", "lanes")),
    ("l2-w16", near("array_distance", "u", "c", "FLOAT[16]"), ("stock", "lanes")),
    ("w3", near("array_distance", "u", "d", "FLOAT[3]"), ("stock",)),
    ("double", near("array_cosine_distance", "e", "v", f"DOUBLE[{WIDTH}]"), ("stock", "lanes")),
    ("double-l2", near("array_distance", "e", "v", f"DOUBLE[{WIDTH}]"), ("stock", "lanes")),
    ("double-w128", near("array_distance", "e", "b", "DOUBLE[128]"), ("stock",)),
    ("none", "SELECT sum(i + r) FROM t, range(16) s(r)", ("stock",)),
)  # fmt: skip
# t holds each vector and the one after it, u shorter pieces, e DOUBLE.
TABLES = f"""CREATE TABLE t AS SELECT x.i::DOUBLE i, (x.i % 64)::INT k, x.v v, y.v w
  FROM raw x JOIN raw y ON y.i = (x.i + 1) % (SELECT count(*) FROM raw) ORDER BY x.i;
CREATE TABLE u AS SELECT i, v[1:384]::FLOAT[384] a, v[1:128]::FLOAT[128] b,
  v[1:16]::FLOAT[16] c, v[1:3]::FLOAT[3] d FROM t;
CREATE TABLE e AS SELECT t.i, v::DOUBLE[{WIDTH}] v, b::DOUBLE[128] b FROM t JOIN u USING (i) ORDER BY i;
DROP TABLE raw;
SET VARIABLE tv = (SELECT v FROM t WHERE i = {{row}});
SET VARIABLE ua = (SELECT a FROM u WHERE i = {{row}});
SET VARIABLE ub = (SELECT b FROM u WHERE i = {{row}});
SET VARIABLE uc = (SELECT c FROM u WHERE i = {{row}});
SET VARIABLE ud = (SELECT d FROM u WHERE i = {{row}});
SET VARIABLE ev = (SELECT v FROM e WHERE i = {{row}});
SET VARIABLE eb = (SELECT b FROM e WHERE i = {{row}})"""


def vectors(path=MODEL):
    """The model's token embeddings as binary32 words, each row scaled to unit length."""
    check_gguf(path, (SMOL_BF16_SHA256,))
    _, tensors, start = parse_gguf_header(str(path))
    dims, _, offset = tensors["token_embd.weight"]
    if dims[0] != WIDTH:
        raise ValueError(f"unexpected width {dims}")
    with path.open("rb") as f:
        f.seek(start + offset)
        half = f.read(2 * math.prod(dims))
    wide = bytearray(2 * len(half))
    wide[2::4], wide[3::4] = half[0::2], half[1::2]
    x = array.array("f", bytes(wide))
    for r in range(0, len(x), WIDTH):
        row = x[r : r + WIDTH]
        norm = math.sqrt(math.sumprod(row, row)) or 1.0
        x[r : r + WIDTH] = array.array("f", [v / norm for v in row])
    return x


class Vectors(Duck):
    """A database that also takes rows of FLOAT[width] from memory."""

    def load(self, name, x, width):
        """CREATE TABLE name (i BIGINT, v FLOAT[width]) with the rows of x."""
        lib, ptr, big = self.lib, ct.c_void_p, ct.c_uint64
        for f, result, arguments in (
            ("create_logical_type", ptr, [ct.c_int]),
            ("create_array_type", ptr, [ptr, big]),
            ("create_data_chunk", ptr, [ptr, big]),
            ("data_chunk_set_size", None, [ptr, big]),
            ("array_vector_get_child", ptr, [ptr]),
            ("vector_size", big, []),
            ("appender_create", ct.c_int, [ptr, ct.c_char_p, ct.c_char_p, ptr]),
            ("append_data_chunk", ct.c_int, [ptr, ptr]),
            ("appender_destroy", ct.c_int, [ptr]),
        ):
            g = getattr(lib, f"duckdb_{f}")
            g.restype, g.argtypes = result, arguments
        self.columns(f"CREATE TABLE {name} (i BIGINT, v FLOAT[{width}])")
        real = ptr(lib.duckdb_create_logical_type(10))
        types = (ptr * 2)(
            lib.duckdb_create_logical_type(5), lib.duckdb_create_array_type(real, width)
        )
        chunk, appender = ptr(lib.duckdb_create_data_chunk(types, 2)), ptr()
        if lib.duckdb_appender_create(
            self.con, None, name.encode(), ct.byref(appender)
        ):
            raise ValueError("duckdb_appender_create")
        view, step = memoryview(x).cast("B"), lib.duckdb_vector_size()
        total = len(x) // width
        for at in range(0, total, step):
            rows = min(step, total - at)
            ids = lib.duckdb_data_chunk_get_vector(chunk, 0)
            words = array.array("q", range(at, at + rows)).tobytes()
            ct.memmove(lib.duckdb_vector_get_data(ids), words, len(words))
            child = lib.duckdb_array_vector_get_child(
                lib.duckdb_data_chunk_get_vector(chunk, 1)
            )
            part = bytes(view[4 * width * at : 4 * width * (at + rows)])
            ct.memmove(lib.duckdb_vector_get_data(child), part, len(part))
            lib.duckdb_data_chunk_set_size(chunk, rows)
            if lib.duckdb_append_data_chunk(appender, chunk):
                raise ValueError("duckdb_append_data_chunk")
        if lib.duckdb_appender_destroy(ct.byref(appender)):
            raise ValueError("duckdb_appender_destroy")
        lib.duckdb_destroy_data_chunk(ct.byref(chunk))


def libraries():
    return [
        DUCK / t / f"duck-{t}-{a}{alt}.so"
        for t in TARGETS
        for alt in ALTS
        for a in ARMS
    ]


def duck(session, copies, target, alt, seed, x, only):
    """One seed: another query vector and fresh copies of the libraries."""
    arms = {}
    source = digest(memoryview(x))
    row = seed * 997 % (len(x) // WIDTH)
    for arm in ARMS:
        db = arms[arm] = Vectors(copies[f"duck-{target}-{arm}{alt}", seed])
        db.load("raw", x, WIDTH)
        for statement in TABLES.format(row=row).split(";"):
            db.columns(statement)
    for name, query, bases in QUERIES:
        if only and name not in only:
            continue
        want = arms["stock"].columns(query)[0]
        out = Buffer(len(want))
        for base in bases:
            pair(
                session, f"bench-array{alt}", seed, f"{target}-{name}",
                digest(f"{query} {row} {source}".encode()), want, out, base, "tile",
                lambda arm, reps, q=query, to=out: arms[arm].measure(q, to, reps),
                len(x) // WIDTH,
            )  # fmt: skip
    for db in arms.values():
        db.close()


def pair(session, label, seed, name, source, want, out, base, new, measure, units):
    if session:
        session.pair(
            label, seed, name, source, want, out, base, new, measure, units=units
        )
        return
    for arm in (base, new):
        out.view[:] = bytes(255 - b for b in want)
        measure(arm, 1)
        if out.view != want:
            raise ValueError(f"{label} {name} {arm} seed {seed}: outputs differ")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument(
        "--only", nargs="*", help="names of queries, with --exploratory or --check"
    )
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if a.only and a.out and not a.exploratory:
        p.error("a session runs every query")
    x = vectors()
    if a.check:
        x = x[: 8192 * WIDTH]
    copies = frem.fresh(libraries())
    session = None
    if a.out:
        session = Session(a.out, a.cpu, list(copies.values()), a.exploratory)
        session.metadata["artifacts"] = {
            str(f.relative_to(BUILD)): digest(f.read_bytes())
            for f in sorted(DUCK.glob("*/array-*.o"))
        }
        session.metadata["vectors"] = digest(memoryview(x))
    for target in TARGETS:
        for alt in ALTS:
            for seed in SEEDS:
                duck(session, copies, target, alt, seed, x, a.only)
    if session:
        session.finish()
    else:
        print("every query returns the bytes of the stock build in every arm")


if __name__ == "__main__":
    main()
