"""Call all eight predicates of each reflected quotient comparison.

Compile the fixtures and callers independently. The C ABI uses pointers
to raw bytes; the LLVM ABI inside the experiment includes i1 vectors.
"""

import subprocess
from pathlib import Path

from divide import FORMATS, cases, promoted_cases, residual_cases, ty


def wrapper(name, f, j, n, prefix, symbols):
    t, b, result = ty(f.ty, n), ty("i8", n), ty("i1", n)
    names = []
    for inc in (False, True):
        for inv in (False, True):
            for swap in (False, True):
                p = ((4 if swap else 2) + inc) ^ (15 if inv else 0)
                symbol = f"div_{f.suffix}_{j}_{int(swap)}_{p}_{n}"
                symbols.append(f"{symbol} {prefix}{symbol}")
                names.append(prefix + symbol)
                yield f"declare {result} @{names[-1]}({t}, {t})"
    yield f"define void @{prefix}{name}(ptr %a, ptr %b, ptr %out) {{"
    yield f"  %x = load {t}, ptr %a, align 1"
    yield f"  %y = load {t}, ptr %b, align 1"
    mask = "zeroinitializer" if n else "0"
    for i, fn in enumerate(names):
        k = f"splat (i8 {i})" if n else str(i)
        yield f"  %c{i} = call {result} @{fn}({t} %x, {t} %y)"
        yield f"  %v{i} = zext {result} %c{i} to {b}"
        yield f"  %s{i} = shl {b} %v{i}, {k}"
        yield f"  %m{i} = or {b} %s{i}, {mask}"
        mask = f"%m{i}"
    yield f"  store {b} {mask}, ptr %out, align 1"
    yield "  ret void"
    yield "}"


def build(stem, thresholds):
    ir, decls, tests = [], [], []
    symbols = {"stock_": [], "opt_": []}
    for k, f in enumerate(FORMATS):
        for j, c in enumerate(thresholds(f)):
            for n in (0, 128 // f.width, 512 // f.width):
                name = f"batch_{f.suffix}_{j}_{n}"
                for prefix, syms in symbols.items():
                    ir.extend(wrapper(name, f, j, n, prefix, syms))
                    decls.append(f"extern batch {prefix}{name};")
                tests.append(
                    f'    {{"{name}", {k}, {n or 1}, {c:#x}ull, '
                    f"stock_{name}, opt_{name}}},"
                )
    Path(f"build/{stem}-call.ll").write_text("\n".join(ir) + "\n")
    header = decls + ["static const struct test tests[] = {"] + tests + ["};"]
    Path(f"build/{stem}-table.h").write_text("\n".join(header) + "\n")
    modules = [
        (stem, "stock", "fixture"),
        (stem, "opt", "fixture.after"),
        (stem, "call", "call"),
    ]
    partner = {"residual": "mixed", "promote_fma": "promote_bits"}.get(stem)
    if partner:
        if (
            Path(f"build/{stem}-fixture.ll").read_bytes()
            != Path(f"build/{partner}-fixture.ll").read_bytes()
        ):
            raise ValueError("cannot share input and caller across different programs")
        modules.append((partner, "opt", "fixture.after"))
    for name, label, source in modules:
        obj = Path(f"build/{name}-{label}.o")
        subprocess.run(
            [
                "llc",
                "-O3",
                "-mtriple=x86_64-unknown-linux-gnu",
                "-mcpu=native",
                "-relocation-model=pic",
                "-filetype=obj",
                f"build/{name}-{source}.ll",
                "-o",
                obj,
            ],
            check=True,
        )
        if label != "call":
            syms = obj.with_suffix(".syms")
            syms.write_text("\n".join(symbols[label + "_"]) + "\n")
            subprocess.run(["llvm-objcopy", f"--redefine-syms={syms}", obj], check=True)
        dis = subprocess.check_output(["llvm-objdump", "-dr", obj], text=True)
        obj.with_suffix(".dis").write_text(dis)
        if label == "opt" and ("vdiv" in dis or "__div" in dis):
            raise ValueError("remaining division")
        if label == "stock" and "vdiv" not in dis:
            raise ValueError("missing baseline")
        if (partner or stem.startswith("difference")) and label == "opt":
            if "vcvt" in dis or "callq" in dis:
                raise ValueError("unexpected format conversion or library call")
            if stem.startswith("difference") and "vsub" in dis:
                raise ValueError("remaining standalone subtraction")
            both = stem in ("residual", "difference")
            for suffix in ("ps", "pd", "ss", "sd") if both else ("ps", "ss"):
                if not any(
                    ("vfm" in line or "vfnm" in line) and suffix in line
                    for line in dis.splitlines()
                ):
                    raise ValueError(f"missing fused instruction ({suffix})")


if __name__ == "__main__":
    build("divide", cases)
    build("residual", residual_cases)
    build("promote", promoted_cases)
    build("promote_fma", lambda f: promoted_cases(f, True))
