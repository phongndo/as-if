"""Instantiate each kernel execution theorem with the bytes of its ELF symbol.

Every recipe still owns its linked and mapped comparisons. These checks
never execute the symbol. Bind literal arguments including any linked checks.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from contextlib import contextmanager
from pathlib import Path

if __package__:
    from tools import leaf_contracts
    from tools.check_text import ARCH_ELF, text
else:
    import leaf_contracts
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


def receipts(records: list[Binding], contracts, output: str) -> None:
    expected = Counter(
        f"'object_{symbol}' does not depend on any axioms"
        for _, _, symbol, _ in records
    )
    expected.update(
        f"Extracted.{symbol} uses {contracts[symbol].execution}"
        for _, _, symbol, _ in records
    )
    actual = Counter(output.splitlines())
    if not expected or actual != expected:
        raise ValueError(
            f"Lean object receipts missing={list(expected - actual)[:3]}, "
            f"unexpected={list(actual - expected)[:3]}"
        )


@contextmanager
def assemble(records, contracts, root: Path):
    """Keep the objects private and live until after the independent extraction.

    A dry run can print every expected recipe without producing an object.
    Expose the checkout's Make inputs but start with no build directory.
    """
    objects = sorted({path for *_, path in records})
    root = root.resolve()
    (root / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="leaf-", dir=root / "build") as tmp:
        work = Path(tmp)
        for entry in (
            "Makefile",
            "kernels",
            "llvm",
            "tests",
            "tools",
            "benchmarks",
            "experiments",
        ):
            (work / entry).symlink_to(root / entry)
        result = subprocess.run(
            ["make", "-B", "-j1", "--no-print-directory", *objects],
            cwd=work,
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        leaf_contracts.match_build(contracts, records, result.stdout)
        for relative in objects:
            output = work / relative
            if not output.is_file() or output.resolve() != output:
                raise ValueError(f"missing fresh object {relative}")
        yield [(a, c, s, work / path) for a, c, s, path in records]


def generate(records, contracts):
    lines = ["import LeafContracts", "import LeafReturns"]
    lines.extend(
        "import " + name for name in sorted({c.module for c in contracts.values()})
    )
    lines.append("")
    for arch, constant, symbol, path in records:
        data = text(path, symbol, ARCH_ELF[arch])
        contract = contracts[symbol]
        contract.check_code(symbol, data)
        decoder = f"(some `{contract.decoder})" if contract.decoder else "none"
        lines.append(
            equality(constant, symbol, data)
            + f"run_cmd LeafContracts.link `{symbol} `{contract.module} "
            + f"`{contract.execution} {decoder}"
        )
        # Two norm guards prove successful flat decoding directly inside
        # their execution statements. All other flat leaves use a bridge.
        if contract.decoder or symbol in {
            "as_if_hypotf_lt_block4",
            "as_if_hypotf_lt_rvv",
        }:
            lines.append(
                f"theorem Returns.{symbol} : LeafReturns.{arch}.Finishes {list(data)} := "
                f"LeafReturns.{arch}.prove _ (by decide +kernel)"
            )
    return "\n".join(lines) + "\n"


def replay(records, contracts):
    build = Path("build/leaf")
    build.mkdir(exist_ok=True)
    proof = build / "CheckObjects.lean"
    proof.write_text(generate(records, contracts))
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    lake = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True)
    env = dict(
        os.environ,
        LEAN_NUM_THREADS="1",
        LEAN_PATH=os.pathsep.join([lake.strip(), str(build.resolve())]),
    )
    tools = Path(prefix) / "bin"
    lean = [tools / "lean", "-j1", "-DwarningAsError=true"]

    def run(args, *, success=True):
        result = subprocess.run(
            args,
            check=False,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if success and result.returncode:
            raise ValueError(f"{args} failed: {result.stdout}")
        return result

    def compile_module(source):
        dest = (build / source.name).with_suffix(".olean")
        dest.unlink(missing_ok=True)
        return run([*lean, f"--root={source.parent}", "-o", dest, source]).stdout

    compile_module(Path("tests/isa/LeafContracts.lean"))
    compile_module(Path("tests/isa/LeafReturns.lean"))
    receipts(records, contracts, compile_module(proof))
    audit = run([*lean, "tests/isa/AuditObjects.lean"]).stdout
    decoded = sum(c.decoder is not None for c in contracts.values())
    expected = (
        f"ELF contracts checked {len(records) - decoded} byte statements "
        f"and {decoded} decoded lists, {decoded + 2} final returns, rejected 6 wrong links"
    )
    # Re-open the objects after elaboration. Compare the closed lists
    # exported by Lean, without trusting the source generator or a hash.
    literals = []
    for arch, _, symbol, path in records:
        data = text(path, symbol, ARCH_ELF[arch])
        literals.append(f"ELF literal {symbol} {','.join(map(str, data))}")
    if audit.splitlines() != [*sorted(literals), expected]:
        raise ValueError("exported execution statements disagree with the ELF objects")
    print(expected, flush=True)
    # A fresh replay includes the imported LeafContracts theorems.
    report = run([tools / "leanchecker", "--fresh", "--verbose", "CheckObjects"]).stdout
    if report.splitlines() != ["replaying CheckObjects with --fresh"]:
        raise ValueError(f"unexpected replay: {report!r}")
    print(report, end="", flush=True)

    failures = run(
        [sys.executable, "-BO", "tests/isa/leaf_controls.py", lean[0]]
    ).stdout
    if failures.splitlines() != ["CheckObjects rejected 5 altered theorem statements"]:
        raise ValueError(f"unexpected transport controls: {failures!r}")
    print(failures, end="", flush=True)

    # A one-bit change must fail at the byte comparison before transport.
    bad = build / "CorruptObject.lean"
    arch, constant, symbol, path = records[0]
    data = text(path, symbol, ARCH_ELF[arch])
    bad.write_text(
        f"import {contracts[symbol].module}\n"
        + equality(constant, symbol, bytes([data[0] ^ 1]) + data[1:])
    )
    error = run([*lean, bad], success=False)
    if (
        error.returncode != 1
        or "decide" not in error.stdout
        or constant not in error.stdout
    ):
        raise ValueError(f"expected rejection of corrupted {symbol}: {error.stdout}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print proposed inventory")
    source = Path("kernels/targets.mk").read_text()
    if parser.parse_args().list:
        print(collect(source)[0], end="")
        return
    records = bindings(source)
    contracts = leaf_contracts.read(Path.cwd())
    with assemble(records, contracts, Path.cwd()) as fresh:
        replay(fresh, contracts)
    counts = {arch: sum(a == arch for a, *_ in records) for arch in ARCH_ELF}
    print(f"Lean vs ELF objects {counts}, single-bit control rejected (no execution)")


if __name__ == "__main__":
    main()
