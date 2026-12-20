"""Compile comparison preimages. Select inputs from the generated cuts and an independent grid."""

import argparse
import hashlib
import re
import struct
import subprocess
from pathlib import Path

from contracts import PURE, TAG, transform

GROUPS = {
    "cbrt": "cbrtf",
    "explog": "expf exp2f logf log2f",
    "actgate": "tanhf erff composite",
    "sigmoid": "sigmoidf composite",
    "rsqrt": "reciprocal",
    "atan": "atanf",
    "asin-acos": "asinf acosf",
    "sinh-cosh": "sinhf coshf",
    "asinh-atanh": "asinhf atanhf",
    "expm1-log1p": "expm1f log1pf",
    "exp2m1-log2p1": "exp2m1f log2p1f",
    "exp10m1-log10p1": "exp10m1f log10p1f",
    "inv-trigpi": "asinpif acospif atanpif",
    "softplus": "softplusf logsigmoidf",
    "normcdf": "normcdff erfcxf",
    "erfinv": "erfinvf normcdfinvf",
    "rcbrt": "rcbrtf erfcinvf",
    "lgamma": "lgammaf",
    "bessel-i": "i0f i0ef i1f",
    "bessel-k": "k0f k0ef k1f k1ef",
    "logit": "logitf log1mexpf",
    "trigamma": "trigammaf logndtrf exprelf logerfcf",
    "lambertw": "lambert_w0f cloglogf invcloglogf softsignf",
    "expint": "e1f e1ef eluf seluf",
    "gaussian": "exp_neg_sqf invsoftplusf logcoshf",
    "charbonnier": "rsqrt1pf sqrt1pm1f hypot1f",
    "cardinal": "log1p_div_xf atan_over_xf tanh_over_xf sinh_over_xf",
    "prob": "sigmoid_derivf tanh_derivf coshm1f lorentz_gammaf",
    "dist": "norm_pdf_f log_norm_pdf_f cauchy_cdff cauchy_pdff",
    "century": "log_cauchy_pdff laplace_cdff gumbel_cdff sechf",
    "exp10-log10": "exp10f log10f",
    "acosh": "acoshf",
    "erfc": "erfcf",
    "tanh-erf": "tanhf erff",
}
PRED = [
    "false",
    "oeq",
    "ogt",
    "oge",
    "olt",
    "ole",
    "one",
    "ord",
    "uno",
    "ueq",
    "ugt",
    "uge",
    "ult",
    "ule",
    "une",
    "true",
]
SWAP = [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15]
NAMES = re.findall(r"FUNCTION\((\w+)\)", Path("tests/oracle/functions.inc").read_text())
THRESHOLDS = [
    0,
    1,
    0x007FFFFF,
    0x00800000,
    0x3E800000,
    0x3EFFFFFF,
    0x3F000000,
    0x3F000001,
    0x3F7FFFFF,
    0x3F800000,
    0x3F800001,
    0x40000000,
    0x41000000,
    0x7F7FFFFF,
    0x7F800000,
    0x7FC00001,
    0x80000000,
    0x80000001,
    0xBF000000,
    0xBF800000,
    0xC0000000,
    0xFF7FFFFF,
    0xFF800000,
]
SOURCE = Path(__file__).parent
BUILD = Path("build/preimages")


def symbol(group, name):
    if name == "composite":
        return "expf"
    if name == "reciprocal":
        return "llvm.sqrt.f32"
    if group in ("explog", "actgate", "tanh-erf", "cbrt"):
        return name
    return f"as_if_{name}_cr"


def constant(w):
    value = struct.unpack(">f", struct.pack(">I", w))[0]
    return "0x" + struct.pack(">d", value).hex().upper()


def function(i, name, callee, threshold):
    t = constant(threshold)
    ops = [f"define i32 @probe_{i}(float noundef %x) {{"]
    prev = "0"
    for k in range(16):
        arg = "%x"
        if name == "composite":
            arg = f"%neg{k}"
            ops.append(f"{arg} = fneg float %x")
        if name == "lgammaf":
            arg = f"%abs{k}"
            ops.append(f"{arg} = call float @llvm.fabs.f32(float %x)")
        result = f"%call{k}"
        ops.append(f"{result} = call float @{callee}(float {arg})")
        if name == "composite":
            ops.append(f"%den{k} = fadd float 1.0, {result}")
            result = f"%den{k}"
        if name in ("composite", "reciprocal"):
            ops.append(f"%div{k} = fdiv float 1.0, {result}")
            result = f"%div{k}"
        if (i + k) & 1:
            ops.append(f"%c{k} = fcmp {PRED[SWAP[k]]} float {t}, {result}")
        else:
            ops.append(f"%c{k} = fcmp {PRED[k]} float {result}, {t}")
        ops += [
            f"%z{k} = zext i1 %c{k} to i32",
            f"%m{k} = shl i32 %z{k}, {k}",
            f"%r{k} = or i32 {prev}, %m{k}",
        ]
        prev = f"%r{k}"
    return "\n  ".join(ops + [f"ret i32 {prev}"]) + "\n}\n"


def edges(ir):
    # Include signed reflections, integer rank encodings and adjacent words.
    for val in re.findall(r"fcmp \w+ float [^,]+, ([-+\w.]+)", ir):
        if val.startswith("f0x"):
            yield int(val[1:], 16)
            continue
        if val.startswith("0x"):
            f = struct.unpack(">d", bytes.fromhex(val[2:]))[0]
        else:
            f = float(val)
        yield struct.unpack(">I", struct.pack(">f", f))[0]
    for word in re.findall(r"(?:icmp \w+|add|sub|and) i32 [^,]+, (-?\d+)", ir):
        w = int(word)
        yield w
        yield -w
        yield w - 0x7F800000
        yield 0x7F800000 - w


def grid(ir):
    seeds = set(edges(ir)) | set(THRESHOLDS)
    seeds.update(e << 23 for e in range(256))
    seeds.update(
        [
            0x7F800001,
            0x7FBFFFFF,
            0x7FC00000,
            0x7FFFFFFF,
            0x3EBC5AB2,
            0x3FBB16C3,
            0x3F8F54EB,
        ]
    )
    return sorted(
        {
            ((w + d) & 0x7FFFFFFF) | s
            for d in (-2, -1, 0, 1, 2)
            for w in seeds
            for s in (0, 0x80000000)
        }
    )


def run(args):
    BUILD.mkdir(exist_ok=True, parents=True)
    modules, probes, cases, wrappers, words = [], [], [], {}, []
    for group in args.groups or list(GROUPS):
        names = GROUPS[group].split()
        lo = len(probes)
        raw = ["declare float @llvm.fabs.f32(float)"]
        for name in names:
            sym = symbol(group, name)
            attr = "" if sym.startswith("llvm.") else f" {PURE} {TAG}"
            raw.append(f"declare float @{sym}(float){attr}")
            for threshold in THRESHOLDS:
                raw.append(function(len(probes), name, sym, threshold))
                probes.append(f"probe_{len(probes)}")
        source = "\n".join(raw)
        result = transform(args.plugin, "as-if-" + group, source)
        bodies = dict(
            re.findall(r"define i32 @(probe_\d+)\([^\n]+\{(.*?)\n\}", result, re.DOTALL)
        )
        if len(bodies) != len(probes) - lo:
            raise ValueError("missing probes")
        for name in names:
            sym = symbol(group, name)
            segment = probes[lo : lo + len(THRESHOLDS)]
            body = "\n".join(bodies[f] for f in segment)
            removed = len(segment) * 16 - body.count(f"@{sym}(")
            if removed < 1:
                raise ValueError(f"no {group} {name} predicates rewritten")
            mode = {"lgammaf": 1, "composite": 2, "reciprocal": 3}.get(name, 0)
            fn = {2: "expf", 3: "rsqrtf"}.get(mode, name)
            if mode != 3:
                idx = NAMES.index(fn)
                result = result.replace(f"@{sym}(", f"@ref_{idx}(")
                wrappers[idx] = (
                    f"float ref_{idx}(float x) {{return candidate({idx}, x);}}"
                )
            xs = grid(body)
            print(
                f"{group} {name} folded={removed}/{len(segment) * 16} words={len(xs)}",
                flush=True,
            )
            cases.append(f'{{"{group}/{name}", {lo}, {mode}, {len(xs)}}}')
            for x in xs:
                wantx = (
                    x & 0x7FFFFFFF if mode == 1 else x ^ 0x80000000 if mode == 2 else x
                )
                words.append((fn, wantx, x))
            lo += len(segment)
        path = BUILD / f"{group}.ll"
        path.write_text(result)
        modules.append(path)
    src = "".join(f"{fn} {w:08x}\n" for fn, w, _ in words)
    ref = subprocess.run(
        [args.oracle, "--vectors"],
        input=src,
        text=True,
        capture_output=True,
        check=False,
    )
    if ref.returncode:
        raise ValueError(ref.stderr[:1000])
    lines = ref.stdout.splitlines()
    if lines.pop() != f"end {len(words)}":
        raise ValueError("oracle count mismatch")
    with (BUILD / "inputs").open("w") as out:
        for (name, w, x), line in zip(words, lines, strict=True):
            fn, value, y = line.split()
            if fn != name or int(value, 16) != w:
                raise ValueError("oracle reordered inputs")
            print(f"{x:08x} {y}", file=out)
    print(
        "inputs and references",
        hashlib.sha256((BUILD / "inputs").read_bytes()).hexdigest(),
        flush=True,
    )
    (BUILD / "cases.h").write_text(
        "\n".join(wrappers.values())
        + "\n"
        + "\n".join(f"extern uint32_t {p}(float);" for p in probes)
        + "\n"
        + "static uint32_t (*const probe[])(float)={"
        + ",\n".join(probes)
        + "};\n"
        + "static const uint32_t thresholds[]={"
        + ",".join(map(hex, THRESHOLDS))
        + "};\n"
        + "static const struct test cases[]={"
        + ",\n".join(cases)
        + "};\n"
    )
    module = BUILD / "combined.bc"
    subprocess.run(["llvm-link", *modules, "-o", module], check=True)
    for level in args.level:
        optimized = BUILD / f"opt-{level}.bc"
        subprocess.run(
            [
                "opt",
                f"-passes=verify,default<{level}>,verify",
                module,
                "-o",
                optimized,
            ],
            check=True,
        )
        obj = optimized.with_suffix(".o")
        subprocess.run(
            [
                "llc",
                "-O2" if level == "Os" else f"-{level}",
                "-filetype=obj",
                "-relocation-model=pic",
                optimized,
                "-o",
                obj,
            ],
            check=True,
        )
        binary = BUILD / f"check-{level}"
        subprocess.run(
            [
                "clang",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wno-override-module",
                "-fno-fast-math",
                "-ffp-contract=off",
                "-fno-lto",
                f"-I{BUILD}",
                SOURCE / "predicates.c",
                obj,
                "build/oracle-candidate.o",
                "-lm",
                "-o",
                binary,
            ],
            check=True,
        )
        with (BUILD / "inputs").open() as stream:
            print(level, flush=True)
            subprocess.run([binary], stdin=stream, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plugin", default="build/AsIf.so")
    parser.add_argument("--oracle", default="build/oracle")
    parser.add_argument("--groups", nargs="+", choices=GROUPS)
    parser.add_argument(
        "--level", nargs="+", default=["O3"], choices=["O0", "O1", "O2", "O3", "Os"]
    )
    run(parser.parse_args())
