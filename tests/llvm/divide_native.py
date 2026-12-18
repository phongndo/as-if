"""Call all eight predicates of each reflected quotient comparison.

Compile the fixtures and callers independently. The C ABI uses pointers
to raw bytes; the LLVM ABI inside the experiment includes i1 vectors.
"""

from pathlib import Path
import subprocess

from divide import FORMATS, cases, ty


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


def main():
    ir, decls, tests = [], [], []
    symbols = {"stock_": [], "opt_": []}
    for k, f in enumerate(FORMATS):
        for j, c in enumerate(cases(f)):
            for n in (0, 128//f.width, 512//f.width):
                name = f"batch_{f.suffix}_{j}_{n}"
                for prefix, syms in symbols.items():
                    ir.extend(wrapper(name, f, j, n, prefix, syms))
                    decls.append(f"extern batch {prefix}{name};")
                tests.append(f'    {{"{name}", {k}, {n or 1}, {c:#x}ull, '
                             f'stock_{name}, opt_{name}}},')
    Path("build/divide-call.ll").write_text("\n".join(ir) + "\n")
    header = decls + ["static const struct test tests[] = {"] + tests + ["};"]
    Path("build/divide-table.h").write_text("\n".join(header) + "\n")
    for label, source in (("stock", "fixture"), ("opt", "fixture.after"), ("call", "call")):
        obj = Path(f"build/divide-{label}.o")
        subprocess.run(["llc", "-O3", "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=native",
                        "-relocation-model=pic", "-filetype=obj", f"build/divide-{source}.ll",
                        "-o", obj], check=True)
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


if __name__ == "__main__":
    main()
