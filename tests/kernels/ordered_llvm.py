"""Exercise the opt matcher, Clang pipeline, live paths and generated code."""

import argparse
import hashlib
import random
import re
import struct
import subprocess
import tempfile
from pathlib import Path

import square_mean as sq
from square_mean_ref import DINF, EPS, INF, QNAN, SIGN, mean, reference, square_total

HERE = Path(__file__).resolve().parents[1] / "llvm"
PLUGIN = Path("build/OrderedMean.so").resolve()
PASS = "as-if-ordered"
IR = (HERE / "ordered_mean.ll").read_text()
C = HERE / "ordered_mean.c"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*args, data=b""):
    return subprocess.check_output(args, input=data, timeout=45)


def opt(ir, pipeline):
    return run(
        "opt",
        f"-load-pass-plugin={PLUGIN}",
        "-passes=" + pipeline,
        "-verify-each",
        "-S",
        "-o",
        "-",
        "-",
        data=ir.encode(),
    ).decode()


def change(ir, old, new):
    require(ir.count(old) == 1, f"lost mutation site {old!r}")
    return ir.replace(old, new)


FEATURES = '"target-features"="+sse,+sse2"'
EXCLUDED = (
    "",
    "+sse",
    "+sse2",
    "+sse,-sse2",
    "+sse,+sse2,-sse",
    "-sse2,+sse,+sse2",
    "+sse,+sse2,+soft-float",
)


def target_changes():
    for features in EXCLUDED:
        yield FEATURES, f'"target-features"="{features}"' if features else ""


def controls():
    # Every module is verified before and after the pass. Grouping cases
    # also exercises invalidation and worklist lifetime across functions.
    bad = [
        ("noundef %n", "%n"),
        ("%i = phi i64 [ 0", "%i = phi i64 [ 1"),
        ("%s = phi double [ 0.0", "%s = phi double [ -0.0"),
        ("%s = phi double [ 0.0", "%s = phi double [ 1.0"),
        ("%s = phi double", "%s = phi nnan double"),
        ("live = phi double", "live = phi ninf double"),
        ("%addr = getelementptr inbounds", "%addr = getelementptr"),
        ("inbounds float", "inbounds double"),
        ("load float", "load volatile float"),
        (
            "load float, ptr %addr, align 4",
            "load atomic float, ptr %addr unordered, align 4",
        ),
        ("fmul float %x, %x", "fmul float %x, 2.0"),
        ("fmul float", "fsub float"),
        ("fadd double", "fsub double"),
        ("fadd double", "fmul double"),
        ("add i64 %i, 1", "add i64 %i, 2"),
        ("icmp eq i64 %next", "icmp uge i64 %next"),
        ("icmp eq i64 %next", "icmp ne i64 %next"),
        ("icmp eq i64 %next", "icmp eq i64 %i"),
        ("uitofp i64 %n", "sitofp i64 %n"),
        ("uitofp i64 %n", "uitofp i64 %other"),
        ("fdiv double %live, %d", "fdiv double %d, %live"),
        ("fdiv double %live, %d", "fmul double %live, %d"),
        ("%d = uitofp", "store double %live, ptr %p\n  %d = uitofp"),
        ("%d = uitofp", "store double %sum, ptr %p\n  %d = uitofp"),
        ("%next = add", "store float %x, ptr %addr\n  %next = add"),
        ("%result = fptrunc", "store double %q, ptr %p\n  %result = fptrunc"),
        ("fadd double %s, %term", "fadd double %s, %term, !fpmath !0"),
        ("fdiv double %live, %d", "fdiv double %live, %d, !fpmath !0"),
    ]
    for op in ("fmul", "fpext", "fadd", "uitofp", "fdiv", "fptrunc"):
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
            bad.append((f"= {op} ", f"= {op} {flag} "))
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
        bad.append((FEATURES, f"{attr} {FEATURES}"))
    bad.extend(target_changes())
    prefix, body = IR.split("define float")
    body, suffix = body.split("!0 =")
    mod = (
        prefix
        + "".join(
            "define float" + change(body, old, new).replace("@test(", f"@n{i}(")
            for i, (old, new) in enumerate(bad)
        )
        + "!0 ="
        + suffix
    )
    plain = opt(mod, "verify")
    after = opt(mod, PASS)
    if plain != after:
        names = re.findall(r"define float @n(\d+)[^}]+ordered\.stripes:", after)
        raise ValueError(("transformed negatives", [bad[int(i)] for i in names]))
    for ir in (
        IR.replace("x86_64", "aarch64"),
        IR.replace("target triple", 'target datalayout = "e-p:32:32"\ntarget triple'),
        IR.replace("entry:\n", "unused:\n  ret float 0.0\nentry:\n"),
    ):
        require(opt(ir, "verify") == opt(ir, PASS), "target or unreachable loop")
    for ir in (
        IR,
        IR.replace("double %s, %term", "double %term, %s"),
        IR.replace("icmp eq i64 %next", "icmp ne i64 %next").replace(
            "label %end, label %loop", "label %loop, label %end"
        ),
        IR.replace("ptr noundef %p", "ptr %p"),
    ):
        transformed = opt(ir, PASS)
        require(transformed == opt(ir, PASS + "," + PASS), "re-versioned a slow path")
        require(
            transformed.count("ordered.stripes:") == 1
            and transformed.count("freeze <8 x float>") == 4
            and "freeze ptr %p" in transformed
            and "fdiv <2 x double>" in transformed,
            "matcher failed to fire or lost a freeze",
        )
    return len(bad) + 3


def observe(path):
    ir = opt(IR, PASS)
    ir = change(
        ir,
        "ordered.slow:",
        "ordered.slow:\n  %old = load i32, ptr @path\n  %bit = or i32 %old, 2\n  store i32 %bit, ptr @path\n",
    )
    site = re.search(r"  br i1 %\w+, label %end, label %ordered.slow\n", ir)
    if not site:
        raise ValueError("missing guard branch")
    probe = change(ir, site.group(), "  store i32 1, ptr @path\n" + site.group())
    path.joinpath("observe.ll").write_text(probe + "\n@path = global i32 0\n")
    mutant = change(
        opt(IR, PASS), site.group(), "  br i1 true, label %end, label %ordered.slow\n"
    )
    path.joinpath("force.ll").write_text(change(mutant, "@test(", "@force("))


def inside(n):
    """Raise the tree by about 3/4 of the guard's n-1 word radius.

    A correct guard must still decline. Half the radius would accept.
    """
    row = sq.boundary(n)
    x = (0.75 * (n - 1)) ** 0.5 * 2**-26
    row[33] = struct.unpack("=I", struct.pack("=f", x))[0]
    return row


def jobs():
    for row, eps in sq.cases():
        yield [row], eps or 1
    for n in sq.PANEL:
        yield [inside(n)], EPS
    rng = random.Random(512)
    for n in (32, 48, 64, 65, 127, 128, 2304, 2305):
        values = [
            [
                rng.randrange(103 << 23, 130 << 23) | rng.getrandbits(1) * SIGN
                for _ in range(n)
            ]
            for _ in range(13)
        ]
        if n in sq.PANEL:
            values[2] = sq.boundary(n)
        values[6] = [0] * n
        values[9][-1] = INF + 1
        yield values, EPS


def packet():
    cases = list(jobs())
    stream = bytearray(struct.pack("=I", len(cases)))
    want = bytearray()
    nans = []
    counts = [0] * 4
    wrong = 0

    def out(values):
        start = len(want)
        nans.extend(start + 4 * i for i, w in enumerate(values) if w & (SIGN - 1) > INF)
        want.extend(struct.pack(f"={len(values)}I", *values))

    for rows, eps in cases:
        n, m = len(rows[0]), len(rows)
        stream.extend(struct.pack("=III", n, m, eps))
        outputs = []
        for row in rows:
            stream.extend(struct.pack(f"={n}I", *row))
            t = sq.tree(row)
            if n:
                y, _, result = reference(row, eps)
                outputs.extend(result)
            else:
                y = 0
            serial = mean(square_total(row), 1)
            path = 2 if n else 0
            candidate = y
            if n >= 32:
                candidate = mean(t, n)
                path = 1 if t < DINF - (n - 1) and sq.guard(t, n)[0] else 3
            counts[path] += 1
            wrong += candidate != y
            out((path, serial, y, y, candidate))
        stream.extend(struct.pack(f"={n * m}I", *(v ^ 0xFFFFFFFF for v in outputs)))
        for row in rows:
            want.extend(struct.pack(f"={n}I", *row))
        out(outputs)
    want.extend(struct.pack("=I", len(cases)))
    require(all(counts) and wrong > 0, "vacuous path test")
    h = hashlib.sha256(stream)
    h.update(want)
    return stream, want, nans, counts, wrong, h.hexdigest()


def verify(data, want, nans):
    require(len(data) == len(want), "incomplete ordered output")
    normalized = bytearray(data)
    for i in nans:
        require(struct.unpack_from("=I", data, i)[0] & QNAN == QNAN, ("NaN", i))
        struct.pack_into("=I", normalized, i, QNAN)
    if normalized != want:
        i = (
            next(
                i
                for i, (x, y) in enumerate(zip(normalized, want, strict=True))
                if x != y
            )
            & ~3
        )
        raise ValueError(
            ("word", i // 4, normalized[i : i + 4].hex(), want[i : i + 4].hex())
        )


def compile_pair(tmp, cpu):
    flags = [
        "-O3",
        "-march=" + cpu,
        "-fno-fast-math",
        "-ffp-contract=off",
        "-fno-math-errno",
        "-fno-lto",
        "-Xclang",
        "-llvm-verify-each",
    ]
    plugin = [f"-fpass-plugin={PLUGIN}"]
    for enabled in (False, True):
        extra = plugin if enabled else []
        llvm = run(
            "clang",
            *flags,
            *extra,
            "-fno-discard-value-names",
            "-S",
            "-emit-llvm",
            C,
            "-o",
            "-",
        ).decode()
        require(
            llvm.count("ordered.stripes:") == 3 * enabled
            and llvm.count("fdiv <2 x double>") == 2 * enabled,
            "Clang did not version the expected loops",
        )
        obj = tmp / ("versioned.o" if enabled else "ordinary.o")
        run("clang", *flags, *extra, "-c", C, "-o", obj)
        asm = run("llvm-objdump", "-d", obj).decode()
        require(
            bool(re.search(r"\bv?addpd\b", asm)) == enabled,
            "packed accumulation in machine code",
        )
        exe = tmp / ("versioned" if enabled else "ordinary")
        run(
            "clang",
            *flags,
            HERE / "ordered_driver.c",
            obj,
            tmp / "observe.ll",
            tmp / "force.ll",
            "-lm",
            "-o",
            exe,
        )
        yield exe
    for optout in (
        ["-O2"],
        ["-ffast-math"],
        ["-ffp-model=strict"],
        ["-fdenormal-fp-math=preserve-sign"],
    ):
        text = run(
            "clang",
            *flags,
            *plugin,
            *optout,
            "-fno-discard-value-names",
            "-S",
            "-emit-llvm",
            C,
            "-o",
            "-",
        ).decode()
        require("ordered.stripes:" not in text, ("unexpected pipeline change", optout))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cpu", choices=("x86-64", "x86-64-v3", "znver5"))
    args = parser.parse_args()
    decline = controls()
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        observe(tmp)
        data, want, nans, counts, wrong, sha = packet()
        programs = list(compile_pair(tmp, args.cpu))
        require(
            [p.name for p in programs] == ["ordinary", "versioned"], "incomplete build"
        )
        for exe in programs:
            verify(run(exe, data=data), want, nans)
    print(
        f"Ordered LLVM {args.cpu} declined={decline} empty={counts[0]} fast={counts[1]} slow={counts[2]} replay={counts[3]} forced-errors={wrong} sha256={sha}"
    )


if __name__ == "__main__":
    main()
