"""Ask Alive2 whether whole nests from RowNest refine their source.

The pass runs with tiles of two rows and steps of two columns. Both counts are constants.
`expand_loops` copies the blocks of both sides for every iteration, and nothing is
simplified before the query. Three rows reach a last tile that starts early, three
columns the loop for the rest. Buffers may overlap in any way. Every planted defect must
be refuted. One of them swaps the rows of a tile and is asked for every nest, so an
answer cannot come from a tile that never runs. A timeout is unknown, not a pass.

Pointers may be poison. No argument is undef, for a load from an address that is undef
has no defined behaviour in the source either. Alive2 lets the function's memory hold
poison but never undef. So some queries take the inputs as arguments, one of which may
be undef, and store them in local arrays first.

Run inside `nix develop .#alive` after `make build/RowNest.so`.
"""

import argparse
import json
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from exact_refine import classify, limit, opt
from expand_loops import expand

PLUGIN = Path("build/RowNest.so").resolve()
PASSES = "function(as-if-row-nest-small)"
NEST = """target datalayout = "e-m:e-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define void @f({args}) {{
entry:
{stores}  br label %row
row:
  %i = phi i64 [ 0, %entry ], [ %i.next, %after ]
{head}  {enter}
pre:
  br label %body
body:
  %j = phi i64 [ 0, %pre ], [ %j.next, %body ]
  %s = phi {type} [ {start}, %pre ], [ %s.next, %body ]
{term}
  %j.next = add nuw i64 %j, 1
  %j.done = icmp eq i64 %j.next, {cols}
  br i1 %j.done, label %after, label %body
after:
  %last = phi {type} [ %s.next, %body ]{skipped}
  %o = getelementptr {type}, ptr %y, i64 %i
{store}  %i.next = add nuw i64 %i, 1
  %i.done = icmp eq i64 %i.next, {rows}
  br i1 %i.done, label %exit, label %row
exit:
  ret void
}}
declare float @llvm.fmuladd.f32(float, float, float)
"""
ROW = "  %r = mul i64 %i, {cols}\n"
LOAD = """  %k = add i64 %r, %j
  %p = getelementptr {type}, ptr %a, i64 %k
  %u = load {type}, ptr %p
"""
SIDE = """  %q = getelementptr {type}, ptr %x, i64 %j
  %v = load {type}, ptr %q
"""
MIX = "  %t = xor i8 %s, %u\n  %d = shl i8 %t, 1\n"
PLAIN = MIX + "  %s.next = add i8 %d, 3"
HASH = MIX + "  %s.next = add i8 %d, %v"
# Name: (head of the row, body of the inner loop, more arguments, other fields)
TERMS = {
    "hash": (ROW, LOAD + SIDE + HASH, "", {}),
    # A choice between states, and the condition may be poison
    "least": (
        ROW,
        LOAD
        + "  %c = icmp ult i8 %u, %s\n  %t = add i8 %s, 1\n"
        + "  %s.next = select i1 %c, i8 %u, i8 %t",
        "",
        {"start": "9"},
    ),
    # In the next two no load is transposed, so a step takes four columns.
    "neighbours": (ROW, LOAD.replace("%r", "%i") + SIDE + HASH, "", {"more": 2}),
    "one-by-one": (
        ROW,
        LOAD.replace("add i64 %r, %j", "add i64 %r, %jj") + PLAIN,
        "",
        {"twice": True, "more": 2},
    ),
    "falling": (
        ROW,
        "  %jj = sub i64 {last}, %j\n"
        + LOAD.replace("add i64 %r, %j", "add i64 %r, %jj")
        + PLAIN,
        "",
        {},
    ),
    "distance": (ROW.replace("{cols}", "%w"), LOAD + PLAIN, ", i64 noundef %w", {}),
    # An index of eight bits. It may wrap in the source.
    "narrow": (
        "  %i8 = trunc i64 %i to i8\n  %r = mul i8 %i8, %w\n",
        "  %j8 = trunc i64 %j to i8\n  %k8 = add i8 %r, %j8\n  %k = zext i8 %k8 to i64\n"
        + LOAD.split("\n", 1)[1]
        + PLAIN,
        ", i8 noundef %w",
        {},
    ),
    # y[i] is read first, in its own place.
    "start": (
        ROW + "  %z = getelementptr i8, ptr %y, i64 %i\n  %s0 = load i8, ptr %z\n",
        LOAD + PLAIN,
        "",
        {"start": "%s0"},
    ),
    # Without %go the inputs are not read, so they may be poison.
    "guard": (
        ROW,
        LOAD + PLAIN,
        ", i1 noundef %go",
        {"enter": "br i1 %go, label %pre, label %after", "skipped": ", [ 7, %row ]"},
    ),
    # Without %go nothing is written, so %y may be poison.
    "maybe": (ROW, LOAD + PLAIN, ", i1 noundef %go", {"store": "maybe"}),
    # The same for %z, but %y is written, and its test for overlap must still count.
    "two": (ROW, LOAD + PLAIN, ", ptr %z, i1 noundef %go", {"store": "two"}),
    "sum": (
        ROW,
        LOAD + "  %s.next = fadd float %s, %u",
        "",
        {"type": "float", "start": "0.0"},
    ),
    "fused": (
        ROW,
        LOAD + SIDE
        + "  %s.next = call float @llvm.fmuladd.f32(float %u, float %v, float %s)",
        "",
        {"type": "float", "start": "0.0"},
    ),
}  # fmt: skip
STORE = "  store {type} %last, ptr %o\n"
MAYBE = """  br i1 %go, label %write, label %skip
write:
  store {type} %last, ptr %o
  br label %skip
skip:
"""
TWO = MAYBE.replace("  br", "  %oz = getelementptr {type}, ptr %z, i64 %i\n  br", 1)
TWO = TWO.replace("ptr %o\n", "ptr %oz\n") + STORE

# Term, rows, columns and inputs
DEFECTS = {
    "overlap": ("least", 2, 2),
    "one-row": ("hash", 4, 2),
    "transpose": ("hash", 2, 2),
    "early": ("hash", 3, 2),
    "lane": ("hash", 3, 2),
    "rest": ("hash", 2, 3),
    "index": ("narrow", 2, 2),
    "guard": ("guard", 2, 2),
    "freeze": ("maybe", 2, 2),
    # The pass once froze only the answer of all tests.
    "late-freeze": ("two", 2, 2),
    # Two uses of one element differ if it is undef.
    "twice": ("falling", 2, 2, "undef a0"),
    # The output gets one iteration less than it needs. This one tests the query.
    "short": ("least", 2, 2),
}


def edit(name, ir):
    lines, done = ir.splitlines(), 0
    for i, line in enumerate(lines):
        new = line
        if name == "overlap" and re.search(r"= or i1 %\S+, %\S+$", line):
            new = re.sub(r"or i1 \S+,", "or i1 true,", line)
        elif name == "one-row" and "@llvm.smax.i64(" in line and not done:
            # The first range is the written one. It ends behind the first row.
            new = re.sub(r"call i64 @llvm.smax.*", "or i64 0, 0", line)
        elif name == "transpose" and line.endswith("<2 x i32> <i32 0, i32 2>"):
            new = line.replace("<i32 0, i32 2>", "<i32 0, i32 1>")
        elif name == "early" and "%rownest.each = phi" in line:
            # The last tile writes the rows again that it computed again.
            new = line.replace("[ %rownest.row,", "[ %rownest.base,")
        elif name == "lane" and re.search(r"sub i64 %rownest.each, ", line):
            new = line.replace("%rownest.base", "%rownest.row")
        elif name == "rest" and "br i1 false, label %rownest.close" in line:
            new = line.replace("i1 false", "i1 true")
        elif name == "swap" and line.endswith("poison, <2 x i32> <i32 0, i32 1>"):
            new = line.replace("<i32 0, i32 1>", "<i32 1, i32 0>")
        elif name == "index" and "= icmp sge i64" in line and line.endswith(", 0"):
            new = line[:-1] + "-65536"
        elif name == "guard" and re.search(r"= select i1 \S+, i1 %go, ", line):
            new = line.replace("i1 %go,", "i1 true,")
        elif name == "freeze" and line.endswith("= freeze ptr %y"):
            new = line.replace("freeze ptr %y", "getelementptr i8, ptr %y, i64 0")
        elif name == "late-freeze" and line.endswith("= freeze ptr %z"):
            new = line.replace("freeze ptr %z", "getelementptr i8, ptr %z, i64 0")
        elif name == "late-freeze" and "label %rownest.pick, label %rownest.sc" in line:
            answer = line.split()[2].rstrip(",")
            new = f"  %late = freeze i1 {answer}\n" + line.replace(answer, "%late")
        elif name == "twice" and line.endswith(", splat (i8 1)"):
            # The last step of the main loop, and that of the loop for the rest
            if "shl" in "".join(lines[i + 1 : i + 4]):
                continue
            new = re.sub(r"shl (<2 x i8>) (\S+), .*", r"add \1 \2, \2", line)
        done += new != line
        lines[i] = new
    if done != (2 if name in ("late-freeze", "twice") else 1):
        raise SystemExit(f"{name}: edited {done} places\n{ir}")
    return "\n".join(lines) + "\n"


def queries():
    def query(term, rows, cols, where="memory", defect=""):
        return {
            "term": term, "rows": rows, "cols": cols, "inputs": where, "defect": defect,
        }  # fmt: skip

    def more(term):
        return TERMS[term][3].get("more", 0)

    for name, planted in DEFECTS.items():
        yield query(*planted, defect=name)
    for term in TERMS:
        # For floats the solver finds no example, so it gets one: 1, 2, 3 and so on.
        where = "numbers" if TERMS[term][3].get("type") else "memory"
        yield query(term, 2, 2 + more(term), where, "swap")
    for term in TERMS:
        for m, n in ((2, 2), (3, 2), (2, 3), (3, 3)):
            if term not in ("sum", "fused") or (m, n) == (2, 2):
                yield query(term, m, n + more(term))
    # Four rows are the least where a tile shows a written range that is too short.
    for shape in ((4, 2), (4, 4)):
        yield query("hash", *shape)
    for term in ("hash", "least", "neighbours", "falling", "one-by-one"):
        yield query(term, 3, 3 + more(term), "local")
        for k in range(2):
            yield query(term, 2, 2 + more(term), f"undef a{k}")
            yield query(term, 3, 2 + more(term), f"undef a{k + 2}")
    for term in ("hash", "neighbours"):
        yield query(term, 2, 2 + more(term), "undef x0")
        yield query(term, 2, 3 + more(term), "undef x2")


def undefined(q):
    return q["inputs"].startswith("undef")


def nest(q):
    m, n = q["rows"], q["cols"]
    head, term, more, fields = TERMS[q["term"]]
    kind = fields.get("type", "i8")
    sizes = {"a": m * n}
    if fields.get("twice"):
        term = "  %jj = shl i64 %j, 1\n" + term
        sizes["a"] = m * n + n
    if q["term"] == "neighbours":
        sizes["a"] = m + n
    if "%x" in term:
        sizes["x"] = n
    args, stores = "", ""
    # Where one value may be undef, every other must be defined, or the solver is lost.
    sure = "noundef " if undefined(q) else ""
    for name, size in sizes.items():
        if q["inputs"] == "memory":
            args += f"ptr {sure}readonly %{name}, "
            continue
        stores += f"  %{name} = alloca [{size} x {kind}]\n"
        for i in range(size):
            known = "" if q["inputs"].split()[-1] == f"{name}{i}" else "noundef "
            item = f"{i + 1}.0" if q["inputs"] == "numbers" else f"%{name}{i}"
            if item[0] == "%":
                args += f"{kind} {known}{item}, "
            stores += f"  %{name}.{i} = getelementptr {kind}, ptr %{name}, i64 {i}\n"
            stores += f"  store {kind} {item}, ptr %{name}.{i}\n"
    store = {"maybe": MAYBE, "two": TWO}.get(fields.get("store"), STORE)
    ir = NEST.format(
        args=args + f"ptr {sure}%y" + more,
        stores=stores,
        head=head,
        enter=fields.get("enter", "br label %pre"),
        term=term,
        start=fields.get("start", "0"),
        skipped=fields.get("skipped", ""),
        store=store,
        type=kind,
        rows=m,
        cols="{cols}",
    )
    ir = ir.replace("{type}", kind).replace("{cols}", str(n))
    ir = ir.replace("{last}", str(n - 1))
    if fields.get("store"):
        ir = ir.replace("[ %i.next, %after ]", "[ %i.next, %skip ]")
    return ir


def flat(ir, most, sink):
    """The nest without loops. The hints for the cache and the loops have no meaning."""
    ir = re.sub(r"  call void @llvm.prefetch.*\n|, !llvm.loop !\d+", "", ir)
    ir = expand(opt(ir, "function(lcssa,instnamer)"), most, sink)
    opt(ir, "verify")
    return ir


def pair(q):
    """The source and the output of the pass, both without loops.

    Should a loop need more iterations than it gets, the query fails: the source would
    then return too early, and the output would be undefined.
    """
    source = nest(q)
    out = opt(source, PASSES, f"-load-pass-plugin={PLUGIN}")
    if "rownest.pick:" not in out:
        raise SystemExit(f"declined: {q}")
    short = q["defect"] == "short"
    if q["defect"] and not short:
        out = edit(q["defect"], out)
    most = max(q["rows"], q["cols"])
    return flat(source, most, "ret void"), flat(out, most - short, "unreachable")


def ask(q, seconds):
    a, b = pair(q)
    with tempfile.TemporaryDirectory() as d:
        Path(d, "a.ll").write_text(a)
        Path(d, "b.ll").write_text(b)
        begin = time.monotonic()
        rule = [] if undefined(q) else ["--disable-undef-input"]
        run = subprocess.run(
            ["alive-tv", f"--smt-to={seconds * 1000}", *rule, "a.ll", "b.ll"],
            cwd=d, capture_output=True, text=True, preexec_fn=limit, check=False,
        )  # fmt: skip
    text = run.stdout + run.stderr
    answer, why = classify(text)
    if not answer:
        raise SystemExit(f"no verdict: {q}\n{text[-2000:]}")
    spent = round(time.monotonic() - begin, 1)
    return {**q, "answer": answer, "why": why, "seconds": spent}


def verdict(rows):
    want = list(queries())
    got = [{k: r[k] for k in q} for r, q in zip(rows, want)]
    if got != want or len(rows) != len(want):
        raise SystemExit("record does not match the query list")
    for r in rows:
        if r["answer"] != "refuted" if r["defect"] else r["answer"] == "refuted":
            raise SystemExit(f"failed: {r}")
    count = {
        a: sum(r["answer"] == a for r in rows) for a in ("proved", "refuted", "unknown")
    }
    print(", ".join(f"{v} {k}" for k, v in count.items()))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--seconds", type=int, default=600)
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--write", type=Path)
    p.add_argument("--read", type=Path)
    p.add_argument("--list", action="store_true")
    a = p.parse_args()
    if a.list:
        for q in queries():
            pair(q)
            print(json.dumps(q))
        return
    if a.read:
        rows = [json.loads(line) for line in a.read.read_text().splitlines()]
    else:
        rows = []
        out = a.write.open("w") if a.write else None
        with ThreadPoolExecutor(a.jobs) as pool:
            for r in pool.map(lambda q: ask(q, a.seconds), queries()):
                print(json.dumps(r), flush=True)
                rows.append(r)
                if out:
                    print(json.dumps(r), file=out, flush=True)
    verdict(rows)


if __name__ == "__main__":
    main()
