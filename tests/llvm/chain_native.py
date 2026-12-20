"""Build integer-ABI callers for the 16 independent scalar predicates.

Keep each emitted comparison function in a separate object from the
caller. The oracle uses the input edges in the kernel-checked witnesses.
"""

import subprocess
from pathlib import Path

from chains import FORMATS, cases, key, witness


def caller(f, j, prefix):
    # Return a mask whose bit p is the result of predicate p.
    name = f"{prefix}chain_{f.suffix}_{j}"
    for p in range(16):
        yield f"declare i1 @{name}_{p}({f.ty})"
    yield f"define i32 @{name}(i64 %in) {{"
    x = "%in"
    if f.width < 64:
        yield f"  %bits = trunc i64 %in to i{f.width}"
        x = "%bits"
    yield f"  %x = bitcast i{f.width} {x} to {f.ty}"
    mask = "0"
    for p in range(16):
        yield f"  %c{p} = call i1 @{name}_{p}({f.ty} %x)"
        yield f"  %v{p} = zext i1 %c{p} to i32"
        yield f"  %b{p} = shl i32 %v{p}, {p}"
        yield f"  %m{p} = or i32 %b{p}, {mask}"
        mask = f"%m{p}"
    yield f"  ret i32 {mask}"
    yield "}"


def main():
    ir, decls, rows = [], [], []
    for f in FORMATS:
        for j, (ops, y) in enumerate(cases(f)):
            name = f"chain_{f.suffix}_{j}"
            symbols = []
            for prefix in ("stock_", "cuts_", "soft_"):
                if prefix == "soft_" and f.suffix != "bf16":
                    symbols.append("NULL")
                    continue
                ir.extend(caller(f, j, prefix))
                decls.append(f"extern uint32_t {prefix}{name}(uint64_t);")
                symbols.append(prefix + name)
            a, b, c = (ws[0] for ws in witness(f, ops, y))
            if not key(f, y):
                a = b = c = 2 * f.inf + 1
            constants = [f"{x:#x}ull" for x in (f.sign, f.inf, a, b, c)]
            program = "NULL"
            if f.suffix == "bf16":
                program = f"steps_{name}"
                decls.append(f"static const struct step {program}[] = {{")
                for op, *args in ops:
                    x, y0 = (args + [0, 0])[:2]
                    decls.append(f"    {{ OP_{op}, {x:#x}, {y0:#x} }},")
                decls.append("    { OP_end, 0, 0 }\n};")
            args = ", ".join([f'"{name}"', *symbols, *constants, program, f"{y:#x}ull"])
            rows.append(f"    {{ {args} }},")
    Path("build/chain-call.ll").write_text("\n".join(ir) + "\n")
    header = decls + ["static const struct test tests[] = {"] + rows + ["};"]
    Path("build/chain-table.h").write_text("\n".join(header) + "\n")
    for prefix, source, flags in [
        ("stock", "chains", []),
        ("cuts", "chains.after", []),
        ("soft", "chains", ["-mattr=-avx512bf16"]),
        ("call", "chain-call", []),
    ]:
        obj = Path(f"build/chain-{prefix}.o")
        common = [
            "llc",
            "-O3",
            "-mtriple=x86_64-unknown-linux-gnu",
            "-mcpu=native",
            "-relocation-model=pic",
            "-filetype=obj",
        ]
        subprocess.run([*common, *flags, f"build/{source}.ll", "-o", obj], check=True)
        if prefix != "call":
            subprocess.run(
                [
                    "llvm-objcopy",
                    *[
                        f"--redefine-sym={n}={prefix}_{n}"
                        for n in subprocess.check_output(
                            ["llvm-nm", "--defined-only", "-j", obj], text=True
                        ).split()
                        if n.startswith("chain_")
                    ],
                    obj,
                ],
                check=True,
            )
        with obj.with_suffix(".dis").open("w") as dis:
            subprocess.run(["llvm-objdump", "-dr", obj], stdout=dis, check=True)


if __name__ == "__main__":
    main()
