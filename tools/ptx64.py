"""The PTX of the math functions: build it, compare it with the tracked files, list its instructions.

  python3 -B tools/ptx64.py build               write the tracked modules of kernels/ptx
  python3 -B tools/ptx64.py check               build again and compare every byte
  python3 -B tools/ptx64.py forms [FILE]        every instruction form with its count

The modules come from Clang alone, without the CUDA SDK. NVIDIA's `ptxas` makes the code of a GPU from
them, and this file says nothing about that step. `check` also reads the text: arithmetic rounds to
nearest and keeps subnormal numbers, and a module imports only what it should. It then changes one
instruction and one constant, and fails if a comparison does not see it. See docs/ptx.md.
"""

import argparse
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PTX = "kernels/ptx"
CLANG = "clang version 23.1.5"
FLAGS = [
    "--target=nvptx64-nvidia-cuda", "-march=sm_75", "-Xclang", "-target-feature", "-Xclang", "+ptx63",
    "-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-fno-math-errno", "-ffreestanding",
    "-fno-vectorize", "-fno-slp-vectorize", "-fno-unroll-loops", "-fno-jump-tables",
    "-fno-ident", "-nostdlibinc", "-Wall", "-Wextra", "-Werror", "-Wno-unused-function",
    "-Wno-ignored-attributes",
]  # fmt: skip
# Each module, and what it takes from another one.
IMPORTS = {
    "math64/library": {"asif_ptx_calloc", "asif_ptx_free", "asif_ptx_abort"},
    "math64/memory": {"malloc", "free"},
    "math32/library": set(),
}
# An instruction: a guard, the name with its suffixes, and the operands.
LINE = re.compile(r"(?:@(!?)%p\d+ )?([a-z][\w.]*)(?:[ \t]+([^;]*))?")
ROUNDED = re.compile(r"(add|sub|mul|fma|div|rcp|sqrt)\.(?:\w+\.)*f(32|64)")
INTEGRAL = {"cvt.rni.f64.f64", "cvt.rmi.f64.f64", "cvt.rzi.f64.f64", "cvt.rni.f32.f32",
            "cvt.rmi.f32.f32", "cvt.rzi.f32.f32"}  # fmt: skip


def compiler():
    """Clang without the wrapper of Nix, whose flags are for the host."""
    text = subprocess.run(
        ["clang", "--version"], check=True, capture_output=True, text=True
    ).stdout
    folder = re.search(r"^InstalledDir: (.*)$", text, re.MULTILINE)
    if not text.startswith(CLANG) or not folder:
        sys.exit(f"{CLANG} is needed, and this is {text.splitlines()[0]}")
    return Path(folder[1]) / "clang"


def compile_ptx(source, out, more=()):
    include = ["-I", ROOT / PTX / "math64/include"]
    command = [compiler(), *FLAGS, *include, *more, "-S", source, "-o", out]
    subprocess.run([str(c) for c in command], check=True, cwd=ROOT)


def modules():
    """The text of each module, built from the headers of this checkout."""
    with tempfile.TemporaryDirectory() as tmp:
        for name in IMPORTS:
            out = Path(tmp) / "out.ptx"
            compile_ptx(f"{PTX}/{name}.c", out)
            yield name, out.read_text()


def instructions(text):
    """The number of the line, guard, name and operands of each instruction."""
    for number, line in enumerate(text.splitlines(), 1):
        code = line.split("//")[0].strip()
        if (
            not line.startswith("\t")
            or not code
            or code[0] in ".{}()"
            or line.startswith("\t.")
        ):
            continue
        for part in code.removesuffix(";").split("; "):
            m = LINE.fullmatch(part)
            if not m or not code.endswith(";"):
                sys.exit(
                    f"line {number} is not an instruction that this program knows: {line}"
                )
            guard = "" if m[1] is None else f"@{m[1]}P "
            yield number, guard, m[2], m[3] or ""


def operand(text):
    """The kind of an operand."""
    for kind, pattern in (
        ("P", r"%p\d+"), ("R", r"%r\d+"), ("D", r"%rd\d+"), ("H", r"%rs\d+"), ("SP", r"%SPL?"),
        ("f64", r"0d[0-9A-F]{16}"), ("f32", r"0f[0-9A-F]{8}"), ("int", r"-?\d+"),
        ("[D]", r"\[%rd\d+(\+?-?\d+)?\]"), ("[SP]", r"\[%SPL?(\+?-?\d+)?\]"),
        ("[param]", r"\[(func_retval|param|retval)\d+(\+\d+)?\]"), ("[arg]", r"\[\w+_param_\d+(\+\d+)?\]"),
        ("label", r"\$L\w+"), ("depot", r"__local_depot\d+"), ("symbol", r"[A-Za-z_][\w$]*"),
    ):  # fmt: skip
        if re.fullmatch(pattern, text):
            return kind
    sys.exit(f"unknown operand {text!r}")


def form(name, operands):
    if name.startswith("call"):
        m = re.fullmatch(r"(?:\((\w+)\), )?(\w+), \(([\w, ]*)\)", operands)
        if not m:
            sys.exit(f"unknown call {operands!r}")
        count = len(m[3].split(", ")) if m[3] else 0
        return f"{name} {'(result), ' if m[1] else ''}symbol, ({count} arguments)"
    kinds = []
    for part in re.findall(r"\{[^}]*\}|[^,\s][^,]*", operands):
        if part.startswith("{"):
            kinds.append(
                "{" + ", ".join(operand(p.strip()) for p in part[1:-1].split(",")) + "}"
            )
        else:
            kinds.append(operand(part.strip()))
    return " ".join([name, ", ".join(kinds)]).strip()


def forms(text):
    """Every form with its count and the first line that has it."""
    count, first = Counter(), {}
    for number, guard, name, operands in instructions(text):
        key = guard + form(name, operands)
        count[key] += 1
        first.setdefault(key, number)
    return count, first


def read(name, text):
    """What the text of a module must be, apart from the code itself."""
    found = set(
        re.findall(r"^\.extern \.func (?:\s*\([^)]*\) )?(\w+)", text, re.MULTILINE)
    )
    if found != IMPORTS[name]:
        return f"imports {sorted(found)}"
    if ".ftz" in text or ".sat" in text or ".approx" in text:
        return "a result is flushed, clamped or approximate"
    for number, _, op, _ in instructions(text):
        rounding = re.findall(r"\.(r[nzmp]i?)\b", op)
        if ROUNDED.fullmatch(op) and rounding != ["rn"]:
            return f"line {number}: {op} does not say that it rounds to nearest"
        if (
            rounding
            and rounding != ["rn"]
            and op not in INTEGRAL
            and not re.fullmatch(r"cvt\.rzi\.[su](32|64)\.f(32|64)", op)
        ):
            return f"line {number}: {op} has another rounding"
        if re.fullmatch(r"(mad|sin|cos|lg2|ex2|tanh|rsqrt|copysign_)\.f(32|64)", op):
            return f"line {number}: {op}"
    return ""


def planted(text):
    """The text with one other instruction, and with one other constant."""
    old = next(m for m in re.finditer(r"\tfma\.rn\.f(64|32) \t", text))
    yield (
        "fma.rm for fma.rn",
        text[: old.start()] + old[0].replace(".rn", ".rm") + text[old.end() :],
    )
    old = list(re.finditer(r", 0[df][0-9A-F]*([0-9A-F]);", text))[-1]
    digit = f"{int(old[1], 16) ^ 1:X}"
    yield (
        "the last bit of a constant",
        text[: old.start(1)] + digit + text[old.end(1) :],
    )


def differs(name, built, tracked):
    if built == tracked:
        return read(name, tracked)
    pairs = zip(built.splitlines(), tracked.splitlines(), strict=False)
    line = next((i for i, (a, b) in enumerate(pairs, 1) if a != b), "the end")
    return f"the tracked text differs from the build from line {line}"


def check():
    bad = []
    for name, built in modules():
        path = ROOT / PTX / f"{name}.ptx"
        why = (
            differs(name, built, path.read_text())
            if path.exists()
            else "there is no file"
        )
        if why:
            bad.append(f"{name}: {why}")
            continue
        if name != "math64/memory":
            for what, text in planted(built):
                why = differs(name, built, text)
                if not why:
                    bad.append(f"{name}: nobody saw {what}")
                print(f"{name}: planted {what}: {why}")
        print(f"{name}: {sum(1 for _ in instructions(built))} instructions as tracked")
    if bad:
        sys.exit("\n".join(bad))


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("command", choices=("build", "check", "forms"))
    parser.add_argument("file", nargs="?", type=Path)
    args = parser.parse_args()
    if args.command == "check":
        check()
    elif args.command == "build":
        for name, text in modules():
            if why := read(name, text):
                sys.exit(f"{name}: {why}")
            (ROOT / PTX / f"{name}.ptx").write_text(text)
            print(
                f"{name}: {len(text)} bytes, {sum(1 for _ in instructions(text))} instructions"
            )
    else:
        names = [args.file] if args.file else [ROOT / PTX / f"{n}.ptx" for n in IMPORTS]
        for path in names:
            text = path.read_text()
            count, first = forms(text)
            print(f"{path.relative_to(ROOT) if path.is_absolute() else path}: "
                  f"{sum(count.values())} instructions, {len(count)} forms. Count, first line, form:")  # fmt: skip
            for key, n in sorted(count.items()):
                print(f"{n:7} {first[key]:6} {key}")


if __name__ == "__main__":
    main()
