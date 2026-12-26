"""The reviewed execution theorem and assembly input for each ELF symbol.

The object paths and byte constants live in byte-bindings.txt. This file
joins them by symbol and supplies the roots for the source review. Never
import a proof generator or run Make while computing the review inventory.
"""

import hashlib
import re
from collections import Counter
from pathlib import Path
from typing import NamedTuple

TABLE = Path("tools/leaf-contracts.txt")
ARCH = {"x86_64": "X86", "aarch64": "AArch64", "riscv": "RISCV", "riscv64": "RISCV"}
ROW = re.compile(
    r"(as_if_[a-z0-9_]+) ([a-f0-9]{64}) (kernels/[a-z0-9_]+/[a-z0-9_]+\.S) "
    r"(AsIf(?:\.[a-zA-Z]\w*)+) (AsIf(?:\.[a-zA-Z]\w*)+)"
    r"(?: (AsIf(?:\.[a-zA-Z]\w*)+))?",
    re.ASCII,
)


class Contract(NamedTuple):
    sha256: str
    source: Path
    module: str
    execution: str
    decoder: str | None

    def check_code(self, symbol: str, code: bytes) -> None:
        digest = hashlib.sha256(code).hexdigest()
        if not code or digest != self.sha256:
            raise ValueError(
                f"{symbol}: review changed bytes in {self.source} ({digest})"
            )

    @property
    def proof(self) -> Path:
        return Path(self.module.replace(".", "/") + ".lean")


def read(root: Path) -> dict[str, Contract]:
    contracts = {}
    seen = set()
    for line in (root / TABLE).read_text().splitlines():
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f"invalid leaf contract {line!r}")
        symbol, digest, source, module, execution, decoder = match.groups()
        if Path(source).parent.name not in ARCH:
            raise ValueError(f"unknown architecture for {symbol}")
        if symbol in contracts or execution in seen:
            raise ValueError(f"duplicate leaf symbol or theorem for {symbol}")
        contract = Contract(digest, Path(source), module, execution, decoder)
        for path in (contract.source, contract.proof):
            file = root / path
            if not file.is_file() or file.resolve() != file.absolute():
                raise ValueError(f"missing or indirect leaf source {path}")
        contracts[symbol] = contract
        seen.add(execution)
    if not contracts or list(contracts) != sorted(contracts):
        raise ValueError("expected nonempty leaf contracts sorted by symbol")
    return contracts


def match_build(contracts, records, output):
    """An object can hold several symbols, but must be built exactly once."""
    if set(contracts) != {symbol for _, _, symbol, _ in records}:
        raise ValueError("leaf contracts and byte bindings have different symbols")
    sources = {}
    for arch, _, symbol, obj in records:
        _, source, _, execution, decoder = contracts[symbol]
        if ARCH.get(source.parent.name) != arch or any(
            name.split(".")[1] != arch for name in (execution, decoder) if name
        ):
            raise ValueError(f"wrong architecture for {symbol}")
        if sources.setdefault(obj, source) != source:
            raise ValueError(f"conflicting sources for {obj}")
    expected = Counter((source, obj) for obj, source in sources.items())
    compiled = Counter(
        (Path(src), Path(obj))
        for src, obj in re.findall(
            r" -c (\S+\.S) -o (build/\S+\.o)$", output, re.MULTILINE
        )
    )
    if compiled != expected:
        raise ValueError(
            f"assembly inputs differ: missing {expected - compiled}, "
            f"unexpected {compiled - expected}"
        )
