"""Check ExactReduce: fixed loops, random loops, and loops it must decline."""

import argparse
import random
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PLUGIN = Path("build/ExactReduce.so").resolve()
FLAGS = [
    "-O3",
    "-fno-fast-math",
    "-fno-lto",
    "-Wall",
    "-Wextra",
    "-Wno-unused-parameter",
]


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
    return p.stdout + p.stderr


def pair(source, target, out, contract):
    """Compile one source with and without the pass."""
    objects = []
    for name, extra in (("plain", []), ("exact", [f"-fpass-plugin={PLUGIN}"])):
        o = out / f"{source.stem}-{name}.o"
        run(
            "clang",
            *FLAGS,
            f"-march={target}",
            f"-ffp-contract={contract}",
            f"-DF(x)=x##_{name}",
            "-DCHECK_ONLY",
            *extra,
            "-c",
            source,
            "-o",
            o,
        )
        objects.append(o)
    return objects


def fixed(target, out):
    for contract in ("off", "on"):
        objects = pair(HERE / "exact_reduce_cases.c", target, out, contract)
        run(
            "clang",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            HERE / "exact_reduce.c",
            *objects,
            "-lm",
            "-o",
            out / "fixed",
        )
        print(f"{target} contract={contract}: {run(out / 'fixed').strip()}")


# Random loops. Leaves are converted integers, small constants or conditions.
INTS = {
    "a[i]": 255,
    "b[i]": 255,
    "I8(a)[i]": 128,
    "I8(b)[i]": 128,
    "I16(a)[i]": 32768,
    "I16(b)[i]": 32768,
    "(a[i] - b[i])": 255,
    "(a[i] * b[i])": 65025,
    "(I8(a)[i] * b[i])": 32640,
    "(a[i] >> 3)": 31,
    "(a[i] & 1)": 1,
}


def tree(rng, ty, depth):
    kind = rng.randrange(8 if depth else 3)
    if kind < 2:
        return f"({ty}){rng.choice(list(INTS))}"
    if kind == 2:
        return rng.choice(["1", "2", "3", "7", "0.5", "-4", "100"])
    x, y = tree(rng, ty, depth - 1), tree(rng, ty, depth - 1)
    if kind == 3:
        return f"({ty})({x} + {y})"
    if kind == 4:
        return f"({ty})({x} - {y})"
    if kind == 5:
        return f"({ty})(({ty})({x}) * ({ty})({y}))"
    if kind == 6:
        return f"(a[i] > b[i] ? {x} : {y})"
    return f"(-({ty})({x}))"


def loop(rng, k):
    sums, body, result = [], [], []
    for j in range(rng.choice([1, 1, 1, 2, 3])):
        ty = rng.choice(["float", "double"])
        start = rng.choice(["0", "0", "0", "3", "-0.0", f"({ty})z"])
        sums.append(f"{ty} s{j} = {start};")
        for _ in range(rng.choice([1, 1, 2])):
            t = tree(rng, ty, rng.randrange(3))
            form = rng.randrange(6)
            if form == 0:
                body.append(
                    f"if (a[i] {rng.choice(['<', '==', '>'])} b[i]) s{j} += {t};"
                )
            elif form == 1:
                body.append(f"s{j} -= {t};")
            elif form == 2:
                body.append(f"{{ {ty} t = {t}; s{j} += t * t; }}")
            else:
                body.append(f"s{j} += {t};")
        result.append(f"{2 * j + 1}.0 * s{j}")
    return (
        f"double F(r{k})(ARGS) {{ {' '.join(sums)} n /= 2; "
        f"EACH {{ {' '.join(body)} }} return {' + '.join(result)}; }}\n"
    )


def fuzz(target, out, seed, count):
    rng = random.Random(seed)
    head = (HERE / "exact_reduce_cases.c").read_text().split("double F(")[0]
    names = [f"r{k}" for k in range(count)]
    source = out / f"random{seed}.c"
    source.write_text(head + "".join(loop(rng, k) for k in range(count)))
    objects = pair(source, target, out, rng.choice(["off", "on"]))
    driver = (HERE / "exact_reduce.c").read_text()
    begin = driver.index("#define LOOPS(X)")
    end = driver.index("#define DECLARE")
    driver = (
        driver[:begin]
        + "#define LOOPS(X) "
        + " ".join(f"X({n})" for n in names)
        + "\n"
        + driver[end:]
    )
    driver = driver.replace("k < 500", "k < 120").replace(
        "k < 200 ? k : k < 491", "k < 60 ? k : k < 111"
    )
    driver = driver.replace("k - 491", "k - 111")
    main = out / "driver.c"
    main.write_text(driver)
    run("clang", "-O2", main, *objects, "-lm", "-o", out / "random")
    text = run(out / "random").strip()
    ir = run(
        "clang",
        *FLAGS,
        f"-march={target}",
        "-DF(x)=x",
        f"-fpass-plugin={PLUGIN}",
        "-S",
        "-emit-llvm",
        source,
        "-o",
        "-",
    )
    used = ir.count("!asif.exact.versioned")
    return text, used


IR = """target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
define float @f(ptr %a, ptr %b, i64 noundef %n, float %z) {
entry:
  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %s = phi float [ 0.0, %entry ], [ %sum, %body ]
  %p = getelementptr inbounds i8, ptr %a, i64 %i
  %x = load i8, ptr %p, align 1
  %t = uitofp i8 %x to float
  %sum = fadd float %s, %t
  %next = add nuw i64 %i, 1
  %done = icmp eq i64 %next, %n
  br i1 %done, label %exit, label %body
exit:
  %r = phi float [ %sum, %body ]
  ret float %r
}
declare void @g()
"""


def changed(ir):
    text = run(
        "opt",
        f"-load-pass-plugin={PLUGIN}",
        "-passes=as-if-exact-reduce",
        "-verify-each",
        "-S",
        "-",
        data=ir,
    )
    return "exact.chunk:" in text


def controls():
    require(changed(IR), "the plain loop was declined")
    accept = [
        ("[ 0.0, %entry ]", "[ %z, %entry ]"),
        ("fadd float %s, %t", "fsub float %s, %t"),
        ("fadd float %s, %t", "fadd nnan float %t, %s"),
        ("add nuw i64 %i, 1", "add nuw i64 %i, 3"),
    ]
    decline = [
        # The order of terms may already change, or the result is not an integer sum
        ("fadd float %s, %t", "fadd reassoc float %s, %t"),
        ("fadd float %s, %t", "fmul float %s, %t"),
        ("fadd float %s, %t", "fsub float %t, %s"),
        ("fadd float %s, %t", "fadd float %s, %s"),
        ("uitofp i8 %x to float", "bitcast i32 1 to float"),
        (
            "  %sum = fadd",
            "  %u = fmul float %t, 0.5\n  %sum = fadd float %u, %s\n  %v = fadd",
        ),
        # Too wide for an exact conversion
        (
            "  %t = uitofp i8 %x to float",
            "  %y = load i32, ptr %p, align 1\n  %t = uitofp i32 %y to float",
        ),
        # An intermediate sum is visible, or another read or write is
        ("  %next = add", "  store float %sum, ptr %b\n  %next = add"),
        ("  %next = add", "  store i8 %x, ptr %b\n  %next = add"),
        ("  %next = add", "  call void @g()\n  %next = add"),
        ("load i8", "load volatile i8"),
        ("load i8, ptr %p, align 1", "load atomic i8, ptr %p unordered, align 1"),
        ("  %next = add", "  %q = fcmp olt float %s, 9.0\n  %next = add"),
        ("phi float [ %sum, %body ]", "phi float [ %s, %body ]"),
        # The trip count is not computable
        ("icmp eq i64 %next, %n", "icmp eq i8 %x, 0"),
        (
            "@f(ptr %a, ptr %b, i64 noundef %n, float %z) {",
            "@f(ptr %a, ptr %b, i64 noundef %n, float %z) strictfp {",
        ),
        (
            "@f(ptr %a, ptr %b, i64 noundef %n, float %z) {",
            "@f(ptr %a, ptr %b, i64 noundef %n, float %z) optsize {",
        ),
        (
            "@f(ptr %a, ptr %b, i64 noundef %n, float %z) {",
            "@f(ptr %a, ptr %b, i64 noundef %n, float %z) sanitize_memory {",
        ),
        ("label %exit, label %body\n", "label %exit, label %body, !llvm.loop !0\n"),
    ]
    tail = '!0 = distinct !{!0, !1}\n!1 = !{!"llvm.loop.vectorize.enable", i1 false}\n'
    for want, edits in ((True, accept), (False, decline)):
        for old, new in edits:
            require(IR.count(old) == 1, f"lost edit site {old!r}")
            ir = IR.replace(old, new) + (tail if "!llvm.loop" in new else "")
            require(
                changed(ir) == want, f"{'declined' if want else 'accepted'}: {new!r}"
            )
    print(f"IR: {len(accept) + 1} accepted, {len(decline)} declined")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("target", nargs="?", default="x86-64")
    p.add_argument("--seeds", type=int, default=2)
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--count", type=int, default=60)
    a = p.parse_args()
    controls()
    with tempfile.TemporaryDirectory() as d:
        out = Path(d)
        fixed(a.target, out)
        total = used = 0
        for seed in range(a.first, a.first + a.seeds):
            text, n = fuzz(a.target, out, seed, a.count)
            total, used = total + int(text.split()[1]), used + n
        require(used > a.seeds, "the random loops never reach the pass")
        print(
            f"{a.target} random: {a.seeds * a.count} functions, {used} versioned, {total} checks bad 0"
        )


if __name__ == "__main__":
    main()
