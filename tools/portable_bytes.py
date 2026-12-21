"""Check the object side of every kernel byte binding in one Lean invocation.

Every recipe still owns its linked and mapped comparisons. These checks
never execute the symbol. A missing recipe must change the reviewed census.
"""

import re
import subprocess
from collections import Counter
from pathlib import Path

from check_text import ARCH_ELF, text

EXPECTED = {"X86": 51, "AArch64": 41, "RISCV": 41}


def bindings(source: str) -> list[tuple[str, str, str, Path]]:
    counts = Counter()
    records = []
    constants, symbols = set(), set()
    for line in source.splitlines():
        if "tools/check_text.py" not in line:
            continue
        python, script, constant, symbol, path, *_ = line.split()
        match = re.fullmatch(r"AsIf\.(X86|AArch64|RISCV)(?:\.[a-zA-Z]\w*)+", constant)
        if (
            (python, script) != ("python3", "tools/check_text.py")
            or not match
            or not re.fullmatch(r"[a-zA-Z_]\w*", symbol)
            or not re.fullmatch(r"build/[a-z0-9_-]+\.o", path)
            or constant in constants
            or symbol in symbols
        ):
            raise ValueError(f"ambiguous byte binding {line!r}")
        arch = match[1]
        constants.add(constant)
        symbols.add(symbol)
        counts[arch] += 1
        records.append((arch, constant, symbol, Path(path)))
    if counts != EXPECTED:
        raise ValueError(f"byte bindings {counts}, expected {EXPECTED}")
    return records


def equality(constant: str, symbol: str, data: bytes) -> str:
    return f"theorem object_{symbol} : {constant} = {list(data)} := by decide +kernel\n"


def main() -> None:
    records = bindings(Path("kernels/targets.mk").read_text())
    objects = sorted({path for *_, path in records})
    subprocess.run(["make", "-j1", "--no-print-directory", *objects], check=True)
    proof = Path("build/CheckObjects.lean")
    lines = []
    for arch, constant, symbol, path in records:
        data = text(path, symbol, ARCH_ELF[arch])
        lines.append(equality(constant, symbol, data))
    proof.write_text("import AsIf\n" + "".join(lines))
    lean = ["lake", "env", "lean", "-j1", "-DwarningAsError=true"]
    subprocess.run([*lean, proof], check=True)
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
    print(f"Lean vs ELF objects {EXPECTED}, single-bit control rejected (no execution)")


if __name__ == "__main__":
    main()
