"""Check both paths, forced failures, Clang codegen and declines of OrderedSum."""

import argparse
import hashlib
import re
import struct
import tempfile
from pathlib import Path

from ordered_llvm import FEATURES, HERE, change, require, run, target_changes
from ordered_sum import cases
from ordered_sum_ref import DNAN, QNAN, SUM, WIDE, guard, narrow, reductions
from square_mean import verify

PLUGIN = Path("build/OrderedSum.so").resolve()
PASS = "as-if-ordered-sum"
C = HERE / "ordered_sum.c"
IR = (HERE / "ordered_sum.ll").read_text()


def opt(ir, passes):
    return run(
        "opt",
        f"-load-pass-plugin={PLUGIN}",
        f"-passes={passes}",
        "-verify-each",
        "-S",
        "-o",
        "-",
        "-",
        data=ir.encode(),
    ).decode()


def forms():
    tail = IR[IR.index("  %q =") : IR.index("  %sum =")]
    yield change(IR, tail, "  %term = fpext float %x to double\n")
    yield change(
        IR,
        tail,
        tail[: tail.index("  %u =")]
        + "  %prod = fmul float %x, %y\n  %term = fpext float %prod to double\n",
    )
    yield IR
    yield change(
        IR,
        "  %term = fmul double %u, %v\n  %sum = fadd double %s, %term",
        "  %sum = call double @llvm.fmuladd.f64(double %u, double %v, double %s)",
    )


def controls():
    single, product, wide, madd = forms()
    bad = [
        change(wide, old, new)
        for old, new in [
            ("icmp eq i64 %next, %n", "icmp eq i64 %next, %i"),
            ("%i = phi i64 [ 0", "%i = phi i64 [ 1"),
            ("phi double [ 0.0", "phi double [ -0.0"),
            ("phi double [ 0.0", "phi double [ 1.0"),
            ("%p = getelementptr inbounds", "%p = getelementptr"),
            ("float, ptr %b, i64", "double, ptr %b, i64"),
            ("float, ptr %b, i64 %i", "float, ptr %b, i64 0"),
            ("load float, ptr %p", "load volatile float, ptr %p"),
            (
                "load float, ptr %q, align 1",
                "load atomic float, ptr %q unordered, align 4",
            ),
            ("fmul double %u, %v", "fmul double %u, %u"),
            ("fmul double %u, %v", "fmul double %u, %s"),
            ("fadd double", "fsub double"),
            ("fmul double", "fdiv double"),
            ("add i64 %i, 1", "add i64 %i, 2"),
            ("icmp eq i64 %next", "icmp ne i64 %next"),
            ("icmp eq i64 %next", "icmp ult i64 %next"),
            ("icmp eq i64 %next", "icmp eq i64 %i"),
            ("%next = add", "store float %x, ptr %p\n  %next = add"),
            ("%result = fptrunc", "store double %live, ptr %b\n  %result = fptrunc"),
            ("%result = fptrunc", "store float %x, ptr %b\n  %result = fptrunc"),
            ("%result = fptrunc", "store double %sum, ptr %b\n  %result = fptrunc"),
            (
                "%result = fptrunc",
                "%total = phi double [ %s, %loop ]\n  %result = fptrunc",
            ),
            ("double %s, %term", "double %s, %term, !fpmath !0"),
            ("label %end, label %loop", "label %end, label %loop, !llvm.loop !1"),
        ]
    ]
    # Keep the original instruction count but substitute an observable store.
    bad += [
        change(
            change(
                product, "%y = load float, ptr %q, align 1", "store float %x, ptr %q"
            ),
            "fmul float %x, %y",
            "fmul float %x, %x",
        ),
        change(single, "fpext float %x", "fpext float 1.0"),
        change(madd, "double %v, double %s)", "double %s, double %v)"),
        change(madd, "double %s)", 'double %s) [ "deopt"(i64 %i) ]'),
        change(madd, "double %s)", "double %s) convergent"),
        change(madd, "double %s)", "double %s) strictfp"),
    ]
    for src, inst in (
        (single, "fpext"),
        (product, "fmul"),
        (wide, "fmul"),
        (wide, "fadd"),
        (madd, "call"),
        (wide, "fptrunc"),
        (wide, "fpext float %y"),
        (wide, "phi double [ 0.0"),
        (wide, "phi double [ %sum"),
    ):
        for flag in (
            "fast",
            "reassoc",
            "nnan",
            "ninf",
            "nsz",
            "arcp",
            "contract",
            "afn",
        ):
            op = inst.split()[0]
            old = "= " + inst
            bad.append(change(src, old, old.replace(op, f"{op} {flag}")))
    for attr in (
        "strictfp",
        "optsize",
        "noimplicitfloat",
        "sanitize_address",
        "sanitize_memory",
        "sanitize_thread",
        "sanitize_hwaddress",
        "denormal_fpenv(dynamic)",
        "denormal_fpenv(preservesign)",
        "denormal_fpenv(ieee, float: preservesign)",
        "denormal_fpenv(ieee, float: dynamic)",
        '"unsafe-fp-math"="true"',
        '"no-signed-zeros-fp-math"="true"',
        '"no-nans-fp-math"="true"',
        '"no-infs-fp-math"="true"',
        '"use-soft-float"="true"',
    ):
        bad.append(change(wide, FEATURES, f"{attr} {FEATURES}"))
    bad.extend(change(wide, old, new) for old, new in target_changes())
    prefix = wide[: wide.index("define float")]
    suffix = wide[wide.index("!0 =") :]
    batch = (
        prefix
        + "".join(
            change(s[len(prefix) : -len(suffix)], "@test(", f"@bad{i}(")
            for i, s in enumerate(bad)
        )
        + suffix
    )
    others = [
        wide.replace("x86_64", "aarch64"),
        wide.replace("entry:\n", "unused:\n  ret float 0.0\nentry:\n"),
        wide.replace(
            "target triple", 'target datalayout = "e-p:64:64:64:32"\ntarget triple'
        ),
    ]
    for s in [batch, *others]:
        require(opt(s, PASS) == opt(s, "verify"), "transformed negative control")
    # A GGML-like extent is loaded and then masked by the frontend.
    # For an unannotated count verify a *single* frozen choice, shared
    # by all new uses and by the original scalar exit on rejection.
    loaded = change(wide, "i64 noundef %n", "ptr %size").replace(
        "entry:\n",
        "entry:\n  %raw = load i64, ptr %size\n  %n = and i64 %raw, 2147483647\n",
    )
    for s in [
        *forms(),
        loaded,
        change(wide, "noundef %n", "%n"),
        change(wide, "double %s, %term", "double %term, %s"),
        change(wide, "ptr noundef %a", "ptr %a"),
        change(wide, "icmp eq i64 %next", "icmp ne i64 %next").replace(
            "label %end, label %loop", "label %loop, label %end"
        ),
    ]:
        ir = opt(s, PASS)
        require(opt(s, PASS + "," + PASS) == ir, "versioned twice")
        frozen = re.findall(r"  (%[.\w]+) = freeze i64 %n\n", ir)
        require(
            len(frozen) == 1
            and len(re.findall(r"%n\b", ir.split("pre:")[1])) == 1
            and f"i64 %next, {frozen[0]}\n" in ir,
            "unfrozen or inconsistent count",
        )
        inputs = 1 if s == single else 2
        require(
            ir.count("signed.stripes:") == 1
            and ir.count("freeze ptr") == inputs
            and ir.count("freeze <32 x float>") == inputs
            and ir.count("freeze float") == inputs,
            "lost transformation or freeze",
        )
    return len(bad) + len(others)


def probes(tmp):
    # Observe the transformed CFG at its two decisions. Also produce an
    # intentionally wrong variant which accepts every attempted tree,
    # and isolate the length branch to test counts beyond available RAM.
    for op, src in enumerate(forms()):
        ir = opt(src, PASS)
        shape = re.search(
            r"  br i1 (%\w+), label %signed.stripes, label %signed.slow\n", ir
        )
        decision = re.search(r"  br i1 %\w+, label %end, label %signed.slow\n", ir)
        if shape is None or decision is None:
            raise ValueError("changed branch structure")
        head, body = ir.split("define float @test")
        body, tail = body.split("\n}", 1)
        limit = (
            body.split(shape[0])[0]
            + f"  %hit = uitofp i1 {shape[1]} to float\n  ret float %hit"
        )
        forced = change(
            body, decision[0], "  br i1 true, label %end, label %signed.slow\n"
        )
        phis = re.findall(
            r"  (%\d+) = phi (float|double) ", body.split("signed.guard:")[1]
        )
        (tree, kind), (norm, precision) = phis
        require(kind == "double", phis)
        hook = f"  store double {tree}, ptr @tree\n"
        if precision == "float":
            hook += f"  %ext = fpext float {norm} to double\n"
            norm = "%ext"
        hook += f"  store double {norm}, ptr @magnitude\n  store i32 2, ptr @path\n"
        hook_slow = """
  %prev = load i32, ptr @path
  %slow = or i32 %prev, 1
  store i32 %slow, ptr @path
"""
        observed = change(
            change(body, decision[0], hook + decision[0]),
            "signed.slow:",
            "signed.slow:" + hook_slow,
        )
        module = (
            head
            + "@path = external global i32\n@tree = external global double\n@magnitude = external global double\n"
        )
        for name, code in (("probe", observed), ("force", forced), ("length", limit)):
            module += f"\ndefine float @{name}{op}" + code + "\n}"
        p = tmp / f"trace-{op}.ll"
        p.write_text(module + tail)
        yield p


def packet():
    sizes = (
        0,
        1,
        31,
        32,
        33,
        1 << 26,
        (1 << 26) + 1,
        (1 << 32) - 1,
        1 << 32,
        (1 << 32) + 32,
        1 << 63,
        (1 << 64) - 1,
    )
    rows = list(cases())
    stream = bytearray(struct.pack("=I", len(sizes)))
    want = bytearray()
    nan32, nan64 = [], []
    for n in sizes:
        stream.extend(struct.pack("=Q", n))
        for cap in (1 << 26, 1 << 26, (1 << 32) - 1, (1 << 32) - 1):
            want.extend(struct.pack("=f", float(32 <= n <= cap)))
    stream.extend(struct.pack("=I", len(rows)))

    def result(w):
        if w == QNAN:
            nan32.append(len(want))
        want.extend(struct.pack("=I", w))

    counts = [[0] * 4 for _ in range(3)]
    errors = [0] * 3
    fusions = 0
    gemv = 0
    for op, x, y in rows:
        n, alias = len(x), (op != SUM and x is y)
        stream.extend(struct.pack("=III", op, n, alias))
        stream.extend(struct.pack(f"={n}I", *x))
        if op != SUM and not alias:
            stream.extend(struct.pack(f"={n}I", *y))
        s, t, u = reductions(op, x, y)
        hit, value = guard(op, n, t, u, 0)
        path = 0 if n == 0 else 1 if n < 32 else 2 if hit else 3
        truth, candidate = narrow(s), narrow(t)
        counts[op][path] += 1
        errors[op] += truth != candidate
        fusions += hit != guard(op, n, t, u, 3)[0]
        require(not hit or value == candidate == truth, "unsafe reference")
        for _ in range(2 if op == WIDE else 1):
            want.extend(struct.pack("=I", path))
            for w in (t, u):
                if n < 32:
                    want.extend(struct.pack("=d", -1.0))
                else:
                    if w == DNAN:
                        nan64.append(len(want))
                    want.extend(struct.pack("=Q", w))
            result(truth)
            result(candidate)
        extra = []
        if op == WIDE and n % 3 == 0:
            m = n // 3
            gemv += m >= 32
            extra = [
                narrow(reductions(WIDE, x[j * m : (j + 1) * m], y[:m])[0])
                for j in range(3)
            ]
        for _ in range(3):
            result(truth)
            if op == SUM:
                result(truth)
                result(0)
            for w in extra:
                result(w)
    want.extend(struct.pack("=I", len(rows)))
    require(
        all(all(p) for p in counts) and all(errors) and fusions and gemv, "vacuous test"
    )
    digest = hashlib.sha256(stream)
    digest.update(want)
    stats = f"paths={counts} forced={errors} contraction={fusions} rows64={gemv} sha256={digest.hexdigest()}"
    return stream, want, nan32, nan64, stats


def build(tmp, cpu):
    flags = [
        "-O3",
        f"-march={cpu}",
        "-fno-fast-math",
        "-ffp-contract=off",
        "-fno-lto",
        "-Xclang",
        "-llvm-verify-each",
    ]
    plugin = f"-fpass-plugin={PLUGIN}"
    symbols = ("row_sum", "dot32", "dot64", "rows64", "extent_sum")
    link = []
    for which, mode in (
        ("stock", []),
        ("split", [plugin]),
        ("default", [plugin, "-ffp-contract=on"]),
    ):
        enabled = bool(mode)
        args = [
            "clang",
            *flags,
            *mode,
            "-fno-discard-value-names",
            *(f"-D{k}={which}_{k}" for k in symbols),
            C,
        ]
        ir = run(*args, "-S", "-emit-llvm", "-o", "-").decode()
        require(
            ir.count("signed.stripes:") == len(symbols) * enabled, (which, "versioning")
        )
        obj = tmp / f"{which}.o"
        run(*args, "-c", "-o", obj)
        asm = run("llvm-objdump", "-d", obj).decode()
        for symbol in symbols:
            body = asm.split(f"<{which}_{symbol}>:")[1].split("\n\n")[0]
            require(
                bool(re.search(r"\bv?addpd\b", body)) == enabled,
                (which, symbol, "packed code"),
            )
        link.append(obj)
    for disable in (
        "-O2",
        "-ffast-math",
        "-fdenormal-fp-math=preserve-sign",
        "-ffp-model=strict",
        "-fsanitize=address",
    ):
        ir = run(
            "clang",
            *flags,
            plugin,
            disable,
            "-fno-discard-value-names",
            "-S",
            "-emit-llvm",
            C,
            "-o",
            "-",
        ).decode()
        require("signed.stripes:" not in ir, ("unexpected transformation", disable))
    exe = tmp / "check"
    run(
        "clang",
        *flags,
        "-Ikernels",
        "-Itests/kernels",
        HERE / "signed_driver.c",
        *link,
        *probes(tmp),
        "-lm",
        "-o",
        exe,
    )
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cpu", choices=("x86-64", "x86-64-v3", "znver5"))
    args = parser.parse_args()
    count = controls()
    with tempfile.TemporaryDirectory() as d:
        exe = build(Path(d), args.cpu)
        stream, want, nan32, nan64, stats = packet()
        verify(run(exe, data=stream), want, nan32, nan64)
    print(f"Signed LLVM {args.cpu} declined={count} {stats}")


if __name__ == "__main__":
    main()
