"""Check LinRec: fixed loops, random loops, and loops it must decline."""

import argparse
import random
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PLUGIN = Path("build/LinRec.so").resolve()
FLAGS = ["-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror", "-Wno-unused-variable"]
# Loops that the pass declines on a target. At x86-64 two 64-bit lanes are too few
# for a block. Running sums need more than four words in one. The others cost too much,
# mostly for products of wide words.
COSTLY = {
    "x86-64": {
        "sum64", "horner64", "first64", "lcg64",
        "sum32", "in_place", "delta",
        "minus", "late8", "late32", "first8", "first32", "horner", "lcg32", "pointers",
        "fletcher4", "cascade32", "cascade64", "wal", "rolling", "digits",
    },
    "x86-64-v3": {"sum64", "horner64", "first64", "lcg64", "cascade64"},
    "znver5": set(),
}  # fmt: skip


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


def build(source, target, out):
    """Objects without and with the pass, and the functions that it changed."""
    objects = []
    for name, extra in (("plain", []), ("pass", [f"-fpass-plugin={PLUGIN}"])):
        objects.append(out / f"{source.stem}-{name}.o")
        run("clang", *FLAGS, f"-march={target}", f"-DF(x)=x##_{name}", *extra,
            "-c", source, "-o", objects[-1])  # fmt: skip
    ir = run("clang", *FLAGS, f"-march={target}", "-DF(x)=x", f"-fpass-plugin={PLUGIN}",
             "-fno-discard-value-names", "-S", "-emit-llvm", source, "-o", "-")  # fmt: skip
    bodies = re.findall(r"^define [^@]*@(\w+)\(.*?^}", ir, re.MULTILINE | re.DOTALL)
    texts = re.findall(r"^define .*?^}", ir, re.MULTILINE | re.DOTALL)
    return objects, {n for n, t in zip(bodies, texts, strict=True) if "linrec" in t}


def execute(driver, objects, out):
    run("clang", "-O2", "-Wall", "-Wextra", "-Werror", driver, *objects,
        "-o", out / "driver")  # fmt: skip
    return run(out / "driver").strip()


def fixed(target, out):
    objects, used = build(HERE / "lin_rec_cases.c", target, out)
    driver = (HERE / "lin_rec.c").read_text()
    names = set(re.findall(r"X\((\w+), \d\)", driver))
    want = {n for n in names if not n.startswith("no_")} - COSTLY[target]
    require(used == want, f"{target}: changed {sorted(used ^ want)} unexpectedly")
    print(
        f"{target}: {len(used)} loops changed, {execute(HERE / 'lin_rec.c', objects, out)}"
    )


# Random loops. States and elements are combined by +, -, and constants.
def tree(rng, leaves, depth):
    kind = rng.randrange(6 if depth else 2)
    if kind < 2:
        return rng.choice(leaves)
    x = tree(rng, leaves, depth - 1)
    if kind == 2:
        return f"({x} * {rng.choice([2, 3, 5, 31, 33, 255, 65599, 16777619])}u)"
    if kind == 3:
        return f"({x} << {rng.randrange(1, 7)})"
    return f"({x} {rng.choice('+-')} {tree(rng, leaves, depth - 1)})"


def loop(rng, k):
    """One function, and the width of its elements."""
    bits = rng.choice([8, 16, 32, 32, 64])
    t = f"uint{bits}_t"
    if rng.randrange(3) == 0:
        x = rng.choice(["a[i]", "a[i] + (T)n", f"{rng.randrange(1, 99)}u * a[i]"])
        update = f"t = (T)(t * {rng.choice([1, 1, 3, 31, 65599])}u + {x});".replace(
            "(T)", f"({t})"
        )
        parts = [update, rng.choice(["o[i] = t;", "o[i] = t;"])]
        rng.shuffle(parts)
        body = f"IN(u{bits}); OUT(u{bits}); {t} t = ({t})s; EACH {{ {' '.join(parts)} }} return t;"
        return f"uint64_t F(r{k})(ARGS) {{ {body} }}\n", bits // 8
    wide = rng.choice([w for w in (8, 16, 32, 64) if w <= bits])
    sign = "u" if wide > 8 else rng.choice("ui")
    count, step = rng.choice([1, 2, 2, 3, 4]), rng.choice([1, 1, 2, 4])
    states = [f"s{j}" for j in range(count)]
    leaves = (
        states
        + [f"x{j}" for j in range(step)] * 2
        + [f"{rng.randrange(1, 100)}u", f"({t})n"]
    )
    body = [f"{t} x{j} = ({t})a[i + {j}];" for j in range(step)]
    for v in rng.sample(states, count):
        body.append(f"{v} = ({t})({v} + {tree(rng, leaves, 2)});")
    start = " ".join(f"{t} {v} = ({t})(s >> {7 * j});" for j, v in enumerate(states))
    result = " ^ ".join(f"(uint64_t){v} * {2 * j + 1}u" for j, v in enumerate(states))
    return (
        (
            f"uint64_t F(r{k})(ARGS) {{ IN({sign}{wide}); {start} "
            f"for (size_t i = 0; i + {step} <= n; i += {step}) "
            f"{{ {' '.join(body)} }} return {result}; }}\n"
        ),
        wide // 8,
    )


def fuzz(target, out, seed, count):
    rng = random.Random(seed)
    head = (HERE / "lin_rec_cases.c").read_text().split("// Every partial state")[0]
    made = [loop(rng, k) for k in range(count)]
    source = out / f"random{seed}.c"
    source.write_text(head + "".join(text for text, _ in made))
    objects, used = build(source, target, out)
    driver = (HERE / "lin_rec.c").read_text()
    begin, end = driver.index("#define LOOPS(X)"), driver.index("#define DECLARE")
    rows = " ".join(f"X(r{k}, {w})" for k, (_, w) in enumerate(made))
    driver = f"{driver[:begin]}#define LOOPS(X) {rows}\n{driver[end:]}"
    main = out / "random.c"
    main.write_text(driver.replace("RUNS = 6000", "RUNS = 1200"))
    return execute(main, objects, out), len(used)


IR = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define i32 @f(ptr %a, ptr %b, i64 noundef %n, i32 %z) {
entry:
  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %s = phi i32 [ %z, %entry ], [ %sum, %body ]
  %p = getelementptr inbounds i32, ptr %a, i64 %i
  %x = load i32, ptr %p, align 4
  %m = mul i32 %s, 31
  %sum = add i32 %m, %x
  %next = add nuw i64 %i, 1
  %done = icmp eq i64 %next, %n
  br i1 %done, label %exit, label %body
exit:
  %r = phi i32 [ %sum, %body ]
  ret i32 %r
}
declare void @g()
"""
HEAD = "@f(ptr %a, ptr %b, i64 noundef %n, i32 %z) {"
STORE = "  %q = getelementptr inbounds i32, ptr %b, i64 %i\n  store i32 {}, ptr %q, align 4\n  %next = add"


def transformed(ir, name="as-if-lin-rec"):
    # The cost test needs a processor with vector multiplication.
    return run("opt", f"-load-pass-plugin={PLUGIN}", f"-passes={name}", "-verify-each",
               "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=znver5", "-S", "-", data=ir)  # fmt: skip


def changed(ir, *name):
    return "linrec.body:" in transformed(ir, *name)


def controls():
    require(changed(IR), "the plain loop was declined")
    accept = [
        ("mul i32 %s, 31", "shl i32 %s, 5"),
        ("mul i32 %s, 31", "sub i32 %z, %s"),
        ("add i32 %m, %x", "sub i32 %m, %x"),
        ("phi i32 [ %sum, %body ]", "phi i32 [ %x, %body ]"),
        ("phi i32 [ %sum, %body ]", "phi i32 [ %s, %body ]"),
        ("  %next = add", STORE.format("%sum")),
        ("  %next = add", STORE.format("%s")),
    ]
    decline = [
        # Not linear in the state
        ("mul i32 %s, 31", "mul i32 %s, %s"),
        ("mul i32 %s, 31", "mul i32 %s, %z"),
        ("mul i32 %s, 31", "xor i32 %s, 31"),
        ("mul i32 %s, 31", "lshr i32 %s, 1"),
        ("mul i32 %s, 31", "or i32 %s, 31"),
        ("add i32 %m, %x", "mul i32 %m, %x"),
        # LoopVectorize takes a plain sum
        ("mul i32 %s, 31", "add i32 %s, 0"),
        # Another value is stored, or another place
        ("  %next = add", STORE.format("%m")),
        ("  %next = add", STORE.format("%sum").replace("i64 %i", "i64 0")),
        (
            "  %next = add",
            STORE.format("%sum").replace("store i32", "store volatile i32"),
        ),
        ("  %next = add", "  call void @g()\n  %next = add"),
        ("load i32", "load volatile i32"),
        ("load i32, ptr %p, align 4", "load atomic i32, ptr %p unordered, align 4"),
        ("i32, ptr %a, i64 %i\n", "i64, ptr %a, i64 %i\n"),
        # The trip count is not computable
        ("icmp eq i64 %next, %n", "icmp eq i32 %x, 0"),
        (HEAD, HEAD.replace("{", "optsize {")),
        (HEAD, HEAD.replace("{", "noimplicitfloat {")),
        (HEAD, HEAD.replace("{", "sanitize_address {")),
        (HEAD, HEAD.replace("{", "sanitize_hwaddress {")),
        ("label %exit, label %body\n", "label %exit, label %body, !llvm.loop !0\n"),
    ]
    tail = '!0 = distinct !{!0, !1}\n!1 = !{!"llvm.loop.vectorize.width", i32 1}\n'
    for want, edits in ((True, accept), (False, decline)):
        for old, new in edits:
            require(IR.count(old) == 1, f"lost edit site {old!r}")
            ir = IR.replace(old, new) + (tail if "!llvm.loop" in new else "")
            require(
                changed(ir) == want, f"{'declined' if want else 'accepted'}: {new!r}"
            )
    # No overlap test may turn a pointer into an integer if a collector moves it.
    scan = IR.replace("  %next = add", STORE.format("%sum"))
    layout = scan.replace("-S128", "-S128-ni:1")
    for name, access in (("%a", "%p"), ("%b", "%q")):
        moved = layout.replace(f"ptr {name},", f"ptr addrspace(1) {name},")
        moved = moved.replace(f"ptr {access},", f"ptr addrspace(1) {access},")
        require(moved.count("addrspace(1)") == 3, "lost a pointer")
        require(not changed(moved), "accepted a non-integral pointer")
    require(changed(layout), "declined for the layout alone")
    # t adds the old s, so the last element of a block has no weight in t. If it
    # is poison, t must stay clean.
    late = IR.replace("  %p = ", "  %t = phi i32 [ 0, %entry ], [ %u, %body ]\n  %p = ")
    late = late.replace("  %sum = ", "  %u = add i32 %t, %s\n  %sum = ")
    late = late.replace(
        "phi i32 [ %sum, %body ]\n  ret", "phi i32 [ %u, %body ]\n  ret"
    )
    require("freeze <" in transformed(late), "poison spreads to another state")
    # A state that forgets the last one. A scan would carry poison to the next lane
    # through a product with zero. The small pass ignores the price of a block.
    small = "as-if-lin-rec-small"
    require(changed(scan, small), "the small pass declined a scan")
    forget = IR.replace("[ %sum, %body ]", "[ %x, %body ]")
    for value in ("%x", "%s"):
        ir = forget.replace("  %next = add", STORE.format(value))
        require(not changed(ir, small), f"a forgotten state is scanned: {value}")
    space = IR.replace("ptr %a,", "ptr addrspace(1) %a,").replace(
        "ptr %p,", "ptr addrspace(1) %p,"
    )
    require(space != IR and not changed(space), "accepted another address space")
    print(f"IR: {len(accept) + 2} accepted, {len(decline) + 5} declined")


# Stock LLVM vectorizes all of these, so the pass must not change one instruction.
PLAIN = """
uint64_t sum(ARGS) { IN(u32); uint32_t t = s; EACH t += a[i]; return t; }
uint64_t wide(ARGS) { IN(u8); uint32_t t = s; EACH t += a[i]; return t; }
uint64_t two(ARGS) { IN(u32); uint32_t t = s, x = 0; EACH { t += a[i]; x -= a[i] * 3; } return t ^ x; }
uint64_t odd(ARGS) { IN(u32); uint32_t t = s; EACH t += a[i] * 5 + 7; return t; }
uint64_t unrolled(ARGS) { IN(u32); uint32_t t = s; for (size_t i = 0; i + 1 < n; i += 2) { t += a[i]; t += 2 * a[i + 1]; } return t; }
uint64_t dot(ARGS) { const u16 *a = (const u16 *)p, *b = (const u16 *)d; uint32_t t = s; EACH t += a[i] * b[i]; return t; }
uint64_t flip(ARGS) { IN(u32); uint32_t t = s; EACH t ^= a[i]; return t; }
uint64_t most(ARGS) { IN(u32); uint32_t t = s; EACH t = a[i] > t ? a[i] : t; return t; }
uint64_t count(ARGS) { IN(u8); uint64_t t = 0; EACH t += a[i] == (u8)s; return t; }
uint64_t map(ARGS) { const u32 *a = (const u32 *)p; OUT(u32); EACH o[i] = a[i] * 31 + (u32)s; return 0; }
uint64_t fill(ARGS) { OUT(u32); u32 t = s; EACH { o[i] = t; t += 3; } return 0; }
uint64_t shift(ARGS) { OUT(u32); EACH o[i] = o[i + 1] + 1; return s; }
"""


def untouched(target, out):
    source = out / "plain.c"
    head = (HERE / "lin_rec_cases.c").read_text().split("// Every partial state")[0]
    source.write_text(head + PLAIN)
    flags = [*FLAGS, f"-march={target}", "-S", source, "-o", "-"]
    ir = run("clang", *flags, "-emit-llvm", "-fno-discard-value-names")
    bodies = re.findall(r"^define .*?@(\w+)\((.*?)^}", ir, re.MULTILINE | re.DOTALL)
    scalar = [name for name, body in bodies if "vector.body:" not in body]
    require(len(bodies) == 12 and not scalar, f"stock LLVM leaves {scalar} scalar")
    require(
        run("clang", *flags) == run("clang", *flags, f"-fpass-plugin={PLUGIN}"),
        f"{target}: the pass changed a loop that LLVM vectorizes",
    )
    print(f"{target}: same assembly for {len(bodies)} loops that LLVM vectorizes")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("target", nargs="?", default="x86-64", choices=COSTLY)
    p.add_argument("--seeds", type=int, default=2)
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--count", type=int, default=60)
    a = p.parse_args()
    controls()
    with tempfile.TemporaryDirectory() as d:
        out = Path(d)
        untouched(a.target, out)
        fixed(a.target, out)
        total = used = 0
        for seed in range(a.first, a.first + a.seeds):
            text, n = fuzz(a.target, out, seed, a.count)
            total, used = total + int(text.split()[1]), used + n
        require(used > a.seeds, "the random loops never reach the pass")
        print(
            f"{a.target} random: {a.seeds * a.count} functions, {used} changed, {total} checks bad 0"
        )


if __name__ == "__main__":
    main()
