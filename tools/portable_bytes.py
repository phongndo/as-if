"""Check the object side of every kernel byte binding in one Lean invocation.

Every recipe still owns its linked and mapped comparisons. These checks
never execute the symbol. Bind literal arguments including any linked checks.
"""

import argparse
import re
import subprocess
from collections import Counter
from pathlib import Path

if __package__:
    from tools.check_text import ARCH_ELF, text
else:
    from check_text import ARCH_ELF, text

INVENTORY = Path(__file__).with_name("byte-bindings.txt")
Binding = tuple[str, str, str, Path]

# Only these recipes take a conditional or caller-supplied binary list.
LINK_PARAMETERS = {
    "AsIf.X86.BF16Scalar.bytes": "$(X86_CPU)",
    "AsIf.X86.Dot.bytes": "$(1)",
    "AsIf.X86.Dot.Narrow.bytes": "$(1)",
}


def collect(source: str) -> tuple[str, list[Binding]]:
    entries = []
    records = []
    constants, symbols = set(), set()
    for line in source.splitlines():
        if "tools/check_text.py" not in line:
            continue
        python, script, constant, symbol, path, *linked = line.split()
        match = re.fullmatch(r"AsIf\.(X86|AArch64|RISCV)(?:\.[a-zA-Z]\w*)+", constant)
        if (
            (python, script) != ("python3", "tools/check_text.py")
            or not match
            or not re.fullmatch(r"[a-zA-Z_]\w*", symbol)
            or not re.fullmatch(r"build/[a-z0-9_-]+\.o", path)
            or len(linked) != len(set(linked))
            or (
                linked != [LINK_PARAMETERS[constant]]
                if constant in LINK_PARAMETERS
                else not all(re.fullmatch(r"build/[a-z0-9_-]+", p) for p in linked)
            )
            or constant in constants
            or symbol in symbols
        ):
            raise ValueError(f"ambiguous byte binding {line!r}")
        arch = match[1]
        constants.add(constant)
        symbols.add(symbol)
        entries.append(" ".join([constant, symbol, path, *linked]) + "\n")
        records.append((arch, constant, symbol, Path(path)))
    if {arch for arch, *_ in records} != set(ARCH_ELF):
        raise ValueError("incomplete architecture coverage")
    return "".join(sorted(entries)), records


def bindings(source: str) -> list[Binding]:
    actual, records = collect(source)
    expected = INVENTORY.read_text()
    if actual != expected:
        changed = set(actual.splitlines()) ^ set(expected.splitlines())
        raise ValueError(
            f"review changed byte bindings or inventory order: {sorted(changed)}"
        )
    return records


def equality(constant: str, symbol: str, data: bytes) -> str:
    return (
        f"theorem object_{symbol} : {constant} = {list(data)} := by decide +kernel\n"
        f"#print axioms object_{symbol}\n"
    )


def receipts(records: list[Binding], output: str) -> None:
    expected = Counter(
        f"'object_{symbol}' does not depend on any axioms"
        for _, _, symbol, _ in records
    )
    actual = Counter(output.splitlines())
    if not expected or actual != expected:
        raise ValueError(
            f"Lean object receipts missing={list(expected - actual)[:3]}, "
            f"unexpected={list(actual - expected)[:3]}"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print proposed inventory")
    source = Path("kernels/targets.mk").read_text()
    if parser.parse_args().list:
        print(collect(source)[0], end="")
        return
    records = bindings(source)
    objects = sorted({path for *_, path in records})
    subprocess.run(["make", "-j1", "--no-print-directory", *objects], check=True)
    proof = Path("build/CheckObjects.lean")
    lines = []
    for arch, constant, symbol, path in records:
        data = text(path, symbol, ARCH_ELF[arch])
        lines.append(equality(constant, symbol, data))
    proof.write_text("import AsIf\n" + "".join(lines))
    lean = ["lake", "env", "lean", "-j1", "-DwarningAsError=true"]
    checked = subprocess.run(
        [*lean, proof],
        check=False,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if checked.returncode:
        raise ValueError(f"could not prove object equalities: {checked.stdout}")
    receipts(records, checked.stdout)
    # A successful no-op, empty checker or accidentally ignored input must
    # not look like a valid replay. Flip one bit in an otherwise valid input.
    bad = Path("build/CorruptObject.lean")
    arch, constant, symbol, path = records[0]
    data = text(path, symbol, ARCH_ELF[arch])
    bad.write_text(
        "import AsIf\n" + equality(constant, symbol, bytes([data[0] ^ 1]) + data[1:])
    )
    run = subprocess.run(
        [*lean, bad],
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if run.returncode != 1 or "decide" not in run.stdout or constant not in run.stdout:
        raise ValueError(f"expected rejection of corrupted {symbol}: {run.stdout}")
    counts = {arch: sum(a == arch for a, *_ in records) for arch in ARCH_ELF}
    print(f"Lean vs ELF objects {counts}, single-bit control rejected (no execution)")


if __name__ == "__main__":
    main()
