"""Check each sweep predicate between Clang -O1 and LLVM default<O3>.

Make runs just the designated function pass between these two verified IR
dumps. This checks elimination in the returned predicate. The native sweep
checks the values. Neither check establishes correctness of the math core.
"""

import argparse
import re
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING or __package__:
    from tests.llvm.native_check import calls, functions, require
else:
    from native_check import calls, functions, require


# Clang lowers these C calls to intrinsics in the input to the plugin.
INTRINSICS = {
    f"{op}f": f"llvm.{op}.f32"
    for op in ["asin", "acos", "atan", "sinh", "cosh", "sqrt", "tanh", "exp", "log10"]
} | {"__builtin_exp10f": "llvm.exp10.f32", "sqrt": "llvm.sqrt.f64"}
CONSTANT = ("exp10log10", "k_exp10_lt_0")


def predicates(source):
    """Read the designated call for each scalar predicate, excluding array loops."""
    source = re.sub(r"/\*.*?\*/|//[^\n]*", "", source, flags=re.DOTALL)
    _, kernels = source.split("#ifdef BUILD_KERNELS")
    rows = re.findall(
        r"\bint\s+(\w+)\s*\(\s*(float|double)\s+\w+\s*\)\s*\{([^{}]+)\}",
        kernels.split("#else", 1)[0],
    )
    expected = {}
    for name, width, body in rows:
        ops = [
            op
            for op in re.findall(r"\b(\w+)\s*\(", body)
            if op not in {"return", "__builtin_inff", "fabsf"}
        ]
        require(len(ops) == 1 and name not in expected, f"{name} input expression")
        expected[name] = (width, INTRINSICS.get(ops[0], ops[0]))
    require(expected, "no sweep predicates")
    return expected


def read_ir(family, text, expected):
    require(
        re.findall(r'^source_filename = "([^"]+)"$', text, re.MULTILINE)
        == [f"tests/llvm/{family}_native.c"],
        f"{family} wrong input file",
    )
    signatures = re.findall(
        r"^define [^\n@]*\bi32 @(\w+)\((float|double) noundef %0\)",
        text,
        re.MULTILINE,
    )
    require(
        sorted(signatures) == sorted((k, w) for k, (w, _) in expected.items()),
        f"{family} wrong scalar predicate set or argument type",
    )
    return functions(text)


def returned(name, body):
    """Follow the result backwards in a single basic block of canonical SSA."""
    lines = body.strip().splitlines()
    result = re.fullmatch(r"ret i32 (%[\w.]+)", lines[-1].strip()) if lines else None
    if not result:
        raise ValueError(f"{name} missing predicate return")
    pending = {result[1]}
    live = []
    for line in reversed(lines[:-1]):
        value, sep, rhs = line.strip().partition(" = ")
        require(sep and value.startswith("%"), f"{name} unexpected control flow")
        if value in pending:
            pending.remove(value)
            pending.update(re.findall(r"%[\w.]+", rhs))
            live.append(rhs)
    require(pending <= {"%0"}, f"{name} unresolved return operand")
    return "\n".join(live)


def verify(family, source, before, after):
    # Keep accidentally substituted dumps (for example, a disassembly of
    # the final optimized bitcode) out. Make selects the pass and its flags.
    require(
        before.startswith(f"; ModuleID = 'tests/llvm/{family}_native.c'\n")
        and after.startswith(f"; ModuleID = 'build/{family}_native.before.ll'\n"),
        f"{family} wrong IR stage",
    )
    expected = predicates(source)
    old = read_ir(family, before, expected)
    new = read_ir(family, after, expected)
    require(old.keys() == new.keys(), f"{family} changed definition set")
    transformed = constant = f64 = 0
    for name, (width, op) in expected.items():
        if (family, name) == CONSTANT:
            # Clang already proved exp10(x) < 0 false before the pass.
            require(
                op == "llvm.exp10.f32"
                and old[name].strip() == new[name].strip() == "ret i32 0",
                f"{name} changed constant control",
            )
            constant += 1
            continue
        original = returned(name, old[name])
        require(
            [c for c in calls(old[name]) if c != "llvm.fabs.f32"] == [op]
            and f"@{op}(" in original
            and "fcmp " in original,
            f"{name} missing live input comparison of {op}",
        )
        require(
            all(c == "llvm.fabs.f32" for c in calls(new[name])),
            f"{name} uneliminated or unexpected call",
        )
        replacement = returned(name, new[name])
        require(
            re.search(r"\b(?:fcmp|icmp) ", replacement)
            or "zext i1 false to i32" in replacement,
            f"{name} missing replacement predicate",
        )
        if width == "float":
            transformed += 1
        else:
            f64 += 1
    return transformed, constant, f64


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family")
    family = parser.parse_args().family
    if not re.fullmatch("[a-z0-9]+", family):
        parser.error("expected a sweep fixture name")
    source = Path("tests/llvm", family + "_native.c").read_text()
    prefix = Path("build", family + "_native")
    before = prefix.with_suffix(".before.ll").read_text()
    after = prefix.with_suffix(".pass.ll").read_text()
    changed, controls, extra = verify(family, source, before, after)
    print(
        f"LLVM sweep {family}-native transformed={changed} constant={controls} f64={extra}"
    )


if __name__ == "__main__":
    main()
