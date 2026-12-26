"""Check RowNest: fixed nests, random nests, and code that it must leave alone."""

import argparse
import random
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CASES = HERE / "row_nest_cases.c"
PLUGIN = Path("build/RowNest.so").resolve()
FLAGS = ["-fno-lto", "-fno-strict-aliasing", "-fopenmp-simd", "-Wall", "-Wextra"]
FLAGS += ["-Werror", "-Wno-pass-failed", f"-I{HERE}"]
# LoopVectorize or LICM leaves no nest, there are too few columns, a call sets errno, or
# the price is too high.
KEPT = {
    "x86-64": {
        "l2root",
        "cosine",
        "add",
        "tiny",
        "update",
        "mixhash",
        "fnv",
        "pearson",
        "clampsum",
    },
    "x86-64-v3": {"l2root", "cosine", "add", "gap", "tiny", "update", "mixhash"},
    "znver5": {"l2root", "cosine", "add", "gap", "tiny", "update"},
}
DOUBLES = {"sub", "gemvd", "mixed", "firdown", "horner", "incx", "update", "mixhash"}
WHOLE = {"fnv": 4, "pearson": 1, "mixhash": 8, "clampsum": 2}
TIGHT = {"gemv", "llama", "l2", "col", "down", "back", "unsign"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*args, data=None):
    p = subprocess.run(
        [str(a) for a in args],
        input=data,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        p.returncode == 0, f"{args[0]} failed\n{p.stdout[-2000:]}{p.stderr[-2000:]}"
    )
    return p.stdout


def compare(source, target, out, table, runs, seed, most=70, extra=()):
    """Run each nest of a file with and without the pass. Returns the changed ones."""
    flags = ["clang", "-O3", *FLAGS, f"-march={target}"]
    plugin = [f"-fpass-plugin={PLUGIN}"]
    if any(
        "row-nest" in x for x in extra
    ):  # the option exists once the plugin is loaded
        plugin += ["-Xclang", "-load", "-Xclang", str(PLUGIN)]
    else:
        flags += extra
        extra = []
    run(*flags, "-DF(x)=x##_plain", "-c", source, "-o", out / "plain.o")
    run(*flags, *plugin, *extra, "-DF(x)=x##_pass", "-c", source, "-o", out / "pass.o")
    ir = run(*flags, *plugin, *extra, "-DF(x)=x", "-fno-discard-value-names", "-S",
             "-emit-llvm", source, "-o", "-")  # fmt: skip
    (out / "nests.h").write_text(table)
    run("clang", "-O2", "-Wall", "-Wextra", "-Werror", f"-I{out}", HERE / "row_nest.c",
        out / "plain.o", out / "pass.o", "-o", out / "driver", "-lm")  # fmt: skip
    text = run(out / "driver", runs, seed, most).strip()
    bodies = re.findall(r"^define [^@]*@(\w+)\((.*?)^}", ir, re.MULTILINE | re.DOTALL)
    return {n for n, body in bodies if "rownest." in body}, text


def fixed(target, out, runs):
    names = re.findall(r"^double F\((\w+)\)", CASES.read_text(), re.MULTILINE)
    table = "".join(
        f"X({n}, {8 if n in DOUBLES else WHOLE.get(n, 4)}, {int(n in WHOLE)}, {int(n in TIGHT)})\n"
        for n in names
    )
    used, text = compare(CASES, target, out, table, runs, 1)
    require(used == set(names) - KEPT[target],
            f"{target}: changed {sorted(used ^ (set(names) - KEPT[target]))} unexpectedly")  # fmt: skip
    print(f"{target}: {len(used)} changed, {text}")
    for extra, most in (
        (["-O2", "-fno-math-errno"], 70),
        (["-ffp-contract=off"], 70),
        # Tiles for the smallest nests too
        (["-mllvm", "-row-nest-min-work=0"], 24),
    ):
        used, text = compare(
            CASES, target, out, table, runs // 2, 2, most=most, extra=extra
        )
        print(f"{target} {' '.join(extra)}: {len(used)} changed, {text}")


# --- Random nests ---------------------------------------------------------------


def term(rng, leaves, depth, f):
    kind = rng.randrange(9) if depth else 0
    if kind < 3:
        return rng.choice(leaves)
    x, y = (term(rng, leaves, depth - 1, f) for _ in range(2))
    if kind == 3:
        return f"({x} * {rng.choice(['0.5', '-1.25', '3.0', '0.1'])}{f})"
    if kind == 4:
        return f"-({x})"
    if kind == 5:
        return f"__builtin_fabs{f}({x})"
    if kind == 6:
        return f"({x} < {y} ? {x} : {y} * 0.5{f})"
    return f"({x} {rng.choice('+-*')} {y})"


def nest(rng, k):
    """One function, and the size of an element of its output."""
    pick = rng.choice
    out = pick(["float", "float", "double"])
    size = 8 if out == "double" else 4
    ix = pick(["long", "long", "int", "unsigned"])
    down = ix != "unsigned" and rng.randrange(6) == 0
    small = ["float"] * 5 + ["int8_t", "short", "int"]
    small += ["double"] * 6 if size == 8 else []
    rows = [
        "i * N + j",
        "i * K + j",
        "i * K + j",
        "i * K + j + 1",
        "(M - 1 - i) * K + j",
    ]
    rows += ["i * K + 2 * j", "i + j", "j * K + i"]
    side = ["j", "j", "j", "N - 1 - j", "j * K", "i + j", "j * K + i"]
    t = pick(["float", "double"] if size == 8 else ["float", "float", "double"])
    f = "f" if t == "float" else ""
    leaves, body, before = [], "", ""
    for q in range(rng.randrange(1, 4)):
        a, at = pick([("A", rows), ("A", rows), ("B", side), ("C", side)])
        body += f"{t} v{q} = ({t})((const {pick(small)} *){a})[{pick(at)}]; "
        leaves.append(f"v{q}")
    if rng.randrange(3) == 0:
        place = pick(["i", "i", "2 * i"])
        before = f"{t} w = ({t})((const {pick(small[:5])} *)C)[{place}]; "
        leaves.append("w")
    if rng.randrange(4) == 0:
        leaves.append(f"({t})z")
    to = pick(["i", "i", "i", "M - 1 - i", "2 * i", "i * K"])
    states = [f"s{q}" for q in range(pick([1, 1, 2, 3]))]
    start = [pick(["0", "0", f"({t})z", "1"]) for _ in states]
    if rng.randrange(4) == 0:
        start[0] = f"((const {out} *)y)[{to}]"
    elif rng.randrange(5) == 0:
        start[0] = "((const float *)B)[i]"
    steps = ""
    for v in states:
        x = term(rng, leaves, 2, f)
        form = rng.randrange(8)
        if form < 4:
            steps += f"{v} += {x}; "
        elif form == 4:
            steps += f"{v} -= {x}; "
        elif form == 5:
            steps += f"{v} = {v} * {pick(leaves)} + {x}; "
        elif form == 6:
            steps += f"{v} = {v} * {pick(['0.5', '0.9'])}f + {x}; "
        else:
            steps += f"{v} = {x} < {v} ? {x} : {v} + {pick(states)}; "
    total = pick([" + ".join(states), " - ".join(states), " * ".join(states),
                  f"__builtin_fabs({states[0]})"])  # fmt: skip
    end = pick([
        *[f"y[{to}] = {total};"] * 3,
        f"if ({states[0]} > 0) y[{to}] = {total};",
        f"if ({states[0]} < best) {{ best = {states[0]}; at = i; }}",
        f"y[{to}] = {total}; all = all * 0.5 + {states[-1]};",
        f"y[{to}] = {total}; y[{to} + 1] = {states[-1]};",
    ])  # fmt: skip
    head = "i = M - 1; i >= 0; i--" if down else "i = 0; i < M; i++"
    decl = " ".join(f"{t} {v} = {x};" for v, x in zip(states, start, strict=True))
    first = pick(["", "", "", f"y[{to}] = 1; "])
    return size, (
        f"double F(r{k})(ARGS) {{ {out} *y = Y; double best = 1e30, all = 0; long at = -1; "
        f"{ix} M = ({ix})m, N = ({ix})n, K = ({ix})k; for ({ix} {head}) {{ {first}{before}{decl} "
        f"for ({ix} j = 0; j < N; j++) {{ {body}{steps}}} {end} }} return best + all + at; }}\n"
    )


def fuzz(target, out, seed, count, runs):
    rng = random.Random(seed)
    made = [nest(rng, k) for k in range(count)]
    source = out / "random.c"
    source.write_text('#include "row_nest_cases.c"\n' + "".join(t for _, t in made))
    source.write_text(source.read_text().replace(
        '#include "row_nest_cases.c"', CASES.read_text().split("#ifndef CONTROLS")[0]))  # fmt: skip
    table = "".join(f"X(r{k}, {size}, 0, 0)\n" for k, (size, _) in enumerate(made))
    used, text = compare(source, target, out, table, runs, seed, extra=["-w"])
    result = re.fullmatch(
        rf"{count} nests, (\d+) checks, {count * (runs // 2)} with overlap, bad 0, other NaN \d+",
        text,
    )
    if result is None or int(result[1]) != count * runs:
        raise SystemExit(f"{target} seed {seed}: unexpected check counts: {text}")
    return len(used), int(result[1])


# --- What must stay ---------------------------------------------------------------


def same(name, source, *flags):
    flags = ["clang", *FLAGS, "-DF(x)=x", "-w", *flags, "-S", source, "-o", "-"]
    require(run(*flags) == run(*flags, f"-fpass-plugin={PLUGIN}"), f"changed: {name}")


def untouched(target):
    for level in ("-O3", "-O2"):
        same(f"controls {level}", CASES, "-DCONTROLS", level, f"-march={target}")
    modes = (
        ["-Os"], ["-O1"], ["-O3", "-ffp-exception-behavior=strict"], ["-O3", "-frounding-math"],
        ["-O3", "-mno-implicit-float"], ["-O3", "-fsanitize=address"],
    )  # fmt: skip
    for mode in modes:
        same(" ".join(mode), CASES, f"-march={target}", *mode)
    kept = CASES.read_text().split("#else")[1]
    count = len(
        re.findall(
            r"^(?:__attribute__.*?\)\) )?(?:double \w+\(ARGS\)|TOLD\()",
            kept,
            re.MULTILINE,
        )
    )
    print(
        f"{target}: same assembly for {count} controls and for all nests in {len(modes)} modes"
    )


def debug(target, out):
    """Debug information changes no instruction."""
    code = []
    for extra in ([], ["-g"]):
        run("clang", "-O3", *FLAGS, "-DF(x)=x", f"-march={target}", f"-fpass-plugin={PLUGIN}",
            *extra, "-c", CASES, "-o", out / "g.o")  # fmt: skip
        run(
            "llvm-objcopy",
            "-O",
            "binary",
            "--only-section=.text",
            out / "g.o",
            out / "g.bin",
        )
        code.append((out / "g.bin").read_bytes())
    require(code[0] == code[1] != b"", "-g changes the code")


IR = """target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define void @f(ptr %a, ptr %b, ptr %y, i64 %m, i64 %n, <4 x i8> %w, i1 %go) {
entry:
  br label %row
row:
  %i = phi i64 [ 0, %entry ], [ %i.next, %after ]
  %r = mul i64 %i, %n
  %o = getelementptr float, ptr %y, i64 %i
  br label %pre
pre:
  br label %body
body:
  %j = phi i64 [ 0, %pre ], [ %j.next, %body ]
  %s = phi float [ 0.0, %pre ], [ %sum, %body ]
  %k = add i64 %r, %j
  %p = getelementptr float, ptr %a, i64 %k
  %u = load float, ptr %p, align 4
  %q = getelementptr float, ptr %b, i64 %j
  %v = load float, ptr %q, align 4
  %t = fmul float %u, %v
  %sum = fadd float %s, %t
  %j.next = add i64 %j, 1
  %j.done = icmp eq i64 %j.next, %n
  br i1 %j.done, label %after, label %body
after:
  %last = phi float [ %sum, %body ]
  store float %last, ptr %o, align 4
  %i.next = add i64 %i, 1
  %i.done = icmp eq i64 %i.next, %m
  br i1 %i.done, label %exit, label %row
exit:
  ret void
}
declare void @quiet() memory(none) nounwind willreturn
declare void @endless() memory(none) nounwind
declare void @writes(ptr) memory(argmem: write) nounwind willreturn
"""
STORE = "  store float %last, ptr %o, align 4\n"
START = "  %o = getelementptr float, ptr %y, i64 %i\n"
HEAD = "i1 %go) {"
LOOP = "label %after, label %body\n"
HINT = '!0 = distinct !{{!0, !1}}\n!1 = !{{!"llvm.loop.vectorize.{}"}}\n'


def transformed(ir, passes="as-if-row-nest"):
    return run("opt", f"-load-pass-plugin={PLUGIN}", f"-passes=function({passes})", "-verify-each",
               "-mcpu=x86-64-v3", "-S", "-", data=ir)  # fmt: skip


def address_widths():
    """Detect entry past the ABI guard before presenting an actual nest.

    Even on an empty function, RowNest requests LoopAnalysis immediately
    after target(). The supported layout calibrates that observation on
    the pinned opt. Keep the full x32 rejection in shapes() as well.
    """
    for layout, supported in (
        ("64:64", True),
        ("32:32", False),
        ("64:64:64:32", False),
    ):
        result = subprocess.run(
            [
                "opt",
                f"-load-pass-plugin={PLUGIN}",
                "-passes=function(as-if-row-nest)",
                "-verify-each",
                "-mcpu=x86-64-v3",
                "-debug-pass-manager",
                "-disable-output",
            ],
            input=(
                f'target datalayout = "e-m:e-p:{layout}-p270:32:32"\n'
                'target triple = "x86_64-unknown-linux-gnu"\n'
                "define void @probe() { ret void }\n"
            ),
            text=True,
            check=True,
            capture_output=True,
        )
        lines = result.stderr.splitlines()
        require(
            sum("::RowNest on probe " in s for s in lines) == 1, "missing RowNest trace"
        )
        analyses = lines.count("Running analysis: LoopAnalysis on probe")
        require(
            analyses == int(supported),
            f"RowNest p:{layout} loop analysis count={analyses}",
        )


def shapes():
    address_widths()

    def edited(edits):
        ir = IR
        for old, new in edits:
            require(ir.count(old) == 1, f"lost edit site {old!r}")
            ir = ir.replace(old, new)
        return ir

    def tiles(edits, passes="as-if-row-nest"):
        return transformed(edited(edits), passes).count("rownest.pick:")

    outer_start = [
        (START, START + "  %z = load float, ptr %o, align 4\n"),
        ("float [ 0.0, %pre ]", "float [ %z, %pre ]"),
    ]
    accept = [
        [],
        outer_start,
        [(STORE, STORE + "  call void @quiet()\n")],
        [("%k = add i64 %r, %j", "%k = sub i64 %r, %j")],
        # A row without an inner loop, but the same for all rows
        [
            ("  br label %pre\n", "  br i1 %go, label %pre, label %after\n"),
            ("[ %sum, %body ]\n  store", "[ %sum, %body ], [ 1.0, %row ]\n  store"),
        ],
    ]
    volatile = "volatile float"
    decline = [
        [("%u = load float", f"%u = load {volatile}")],
        [("%u = load float, ptr %p, align 4", "%u = load atomic float, ptr %p unordered, align 4")],
        [("store float", f"store {volatile}")],
        [("store float %last, ptr %o, align 4", "store atomic float %last, ptr %o release, align 4")],
        [(STORE, STORE + "  fence acquire\n")],
        # The outer body
        [(STORE, STORE + "  call void @endless()\n")],
        [(STORE, STORE + "  call void @writes(ptr %a)\n")],
        [(STORE, STORE + "  call void @quiet() convergent\n")],
        [(STORE, STORE + "  call void @quiet() noduplicate\n")],
        [(START, START + "  %x = alloca float\n")],
        [(START, START + "  %x = load atomic i32, ptr %b acquire, align 4\n")],
        [("  br label %pre\n", "  %c = icmp ult i64 %i, 3\n  br i1 %c, label %pre, label %after\n"),
         ("[ %sum, %body ]\n  store", "[ %sum, %body ], [ 1.0, %row ]\n  store")],
        # Values that are not one per row
        [("float [ 0.0, %pre ]", "float [ %old, %pre ]"),
         ("  %r = mul", "  %old = phi float [ 0.0, %entry ], [ %last, %after ]\n  %r = mul")],
        [("%t = fmul float %u, %v", "%x = uitofp i64 %j to float\n  %t = fmul float %u, %x")],
        [("  %last = phi float [ %sum, %body ]\n", "  %last = phi float [ %t, %body ]\n")],
        # The store goes to the address that the inner loop reaches.
        [("  %last = phi float [ %sum, %body ]\n",
          "  %last = phi float [ %sum, %body ]\n  %end = phi ptr [ %p, %body ]\n"),
         ("ptr %o, align 4\n", "ptr %end, align 4\n")],
        # Counts and addresses
        [("%j.done = icmp eq i64 %j.next, %n", "%j.done = icmp ugt i64 %j.next, %i")],
        [("%j.done = icmp eq i64 %j.next, %n", "%j.done = fcmp uno float %u, 0.0")],
        [("%k = add i64 %r, %j", "%k = mul i64 %i, %j")],
        # LoopVectorize may reorder this one.
        [("%sum = fadd float", "%sum = fadd reassoc float")],
        # An operand from outside that is a vector: there is no vector of vectors.
        [("%t = fmul float %u, %v", "%x = bitcast <4 x i8> %w to float\n  %t = fmul float %u, %x")],
        [(HEAD, HEAD.replace("{", "optsize {"))],
        [(HEAD, HEAD.replace("{", "noimplicitfloat {"))],
        [(HEAD, HEAD.replace("{", "sanitize_address {"))],
        [(HEAD, HEAD.replace("{", "sanitize_hwaddress {"))],
        # Pointers of 32 bits, as in the x32 ABI
        [("e-m:e-p270", "e-m:e-p:32:32-p270")],
    ]  # fmt: skip
    for hint in (
        'enable", i1 true',
        'enable", i1 false',
        'width", i32 1',
        'width", i32 8',
    ):
        tail = HINT.replace('{}"', hint).replace("{{", "{").replace("}}", "}")
        decline.append(
            [
                (LOOP, LOOP.replace("\n", ", !llvm.loop !0\n")),
                ("declare void @quiet()", tail + "declare void @quiet()"),
            ]
        )
    for want, cases in ((1, accept), (0, decline)):
        for edits in cases:
            require(
                tiles(edits) == want, f"{'declined' if want else 'accepted'}: {edits}"
            )
    # An address without an object
    transformed(IR.replace("ptr %a, i64 %k", "ptr null, i64 %k"))
    space = [
        ("ptr %a, ptr", "ptr addrspace(1) %a, ptr"),
        ("float, ptr %a,", "float, ptr addrspace(1) %a,"),
        ("load float, ptr %p", "load float, ptr addrspace(1) %p"),
    ]
    require(tiles(space) == 0, "accepted another address space")
    # Each address is frozen, not the answer of the tests. Only Alive2 can show why.
    out = transformed(IR)
    require(
        out.count("= freeze ptr") == 3 and "= freeze i1" not in out,
        "an address may be poison or undef",
    )
    # A second run finds nothing to do.
    twice = "as-if-row-nest,as-if-row-nest"
    require(tiles([], twice) == 1, "the second run changes the nest again")

    # y[i] = y[i] + ... needs no range test, unless rows can meet again modulo 2^64.
    def ranges(shift):
        move = (START, f"  %e = shl i64 %i, {shift}\n  %o = getelementptr i8, ptr %y, i64 %e\n"
                + outer_start[0][1].removeprefix(START))  # fmt: skip
        return transformed(edited([move, outer_start[1]])).count("icmp ule i64")

    require(ranges(63) > ranges(2), "rows 2^63 bytes apart share a place")
    print(f"IR: {len(accept)} accepted, {len(decline) + 1} declined, 3 more checks")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("target", nargs="?", default="x86-64", choices=KEPT)
    p.add_argument("--runs", type=int, default=200)
    p.add_argument("--seeds", type=int, default=2)
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--count", type=int, default=40)
    a = p.parse_args()
    shapes()
    untouched(a.target)
    with tempfile.TemporaryDirectory() as d:
        out = Path(d)
        debug(a.target, out)
        fixed(a.target, out, a.runs)
        used = checks = 0
        for seed in range(a.first, a.first + a.seeds):
            n, done = fuzz(a.target, out, seed, a.count, a.runs)
            used, checks = used + n, checks + done
        if a.seeds:
            require(used > a.seeds, "the random nests never reach the pass")
            print(
                f"{a.target} random: {a.seeds * a.count} nests, {used} changed, {checks} checks bad 0"
            )


if __name__ == "__main__":
    main()
