"""Check the pinned opt output for sigmoidf_eq_half against the staged gate.

The four exp words are the assumptions of AsIf.ActivationGate.HalfExp.
Enclose exp independently using exact rationals, then round each operation
to nearest-even. This checks one IR fixture and four reference evaluations.
Monotonicity of the library exponential is a separate obligation.
"""

import argparse
import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HALF = 0x3F000000
# x -> RN(exp(-x)), RN(1 + that word), RN(1 / that sum)
CASES = {
    0xB43FFFFF: (0x3F800002, 0x40000001, 0x3EFFFFFE),
    0xB43FFFFE: (0x3F800001, 0x40000000, HALF),
    0x33C00000: (0x3F7FFFFF, 0x40000000, HALF),
    0x33C00001: (0x3F7FFFFE, 0x3FFFFFFF, 0x3F000001),
}


def value(word: int) -> Fraction:
    exponent = (word >> 23) & 255
    if not 0 < exponent < 255:
        raise ValueError(f"expected a finite normal boundary word, got {word:08x}")
    mantissa = (1 << 23) | (word & 0x7FFFFF)
    return (-mantissa if word >> 31 else mantissa) * Fraction(2) ** (exponent - 150)


def nearest(x: Fraction) -> int:
    """Bisect the positive grid from 1/4 to 4, covering all three stages."""
    lo, hi = 0x3E800000, 0x40800000
    if not value(lo) <= x <= value(hi):
        raise ValueError("stage outside rounding grid")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if value(mid) <= x:
            lo = mid
        else:
            hi = mid
    below, above = x - value(lo), value(hi) - x
    return lo if (below, lo % 2) < (above, hi % 2) else hi


def stages(word: int) -> tuple[int, int, int]:
    x = -value(word)
    if abs(x) >= 1:
        raise ValueError("argument outside Taylor bound")
    # Starting at the cubic, consecutive magnitudes have ratio at most |x|/4.
    center = 1 + x + x * x / 2
    radius = abs(x) ** 3 / (6 * (1 - abs(x) / 4))
    e = nearest(center - radius)
    if e != nearest(center + radius):
        raise ValueError(f"unresolved exponential at {word:08x}")
    d = nearest(1 + value(e))
    return e, d, nearest(1 / value(d))


# Match the complete straight-line body from opt -verify-each. Both operands
# must refer to the same freeze, and the return must use both comparisons.
SSA = r"%[-a-zA-Z$._0-9]+"
SHAPE = re.compile(
    rf"define i1 @sigmoidf_eq_half\(float (?P<x>{SSA})\) \{{\n"
    rf"  (?P<frozen>{SSA}) = freeze float (?P=x)\n"
    rf"  (?P<gt>{SSA}) = fcmp ogt float (?P=frozen), f0x(?P<lo>[0-9a-fA-F]{{8}})\n"
    rf"  (?P<le>{SSA}) = fcmp ole float (?P=frozen), f0x(?P<hi>[0-9a-fA-F]{{8}})\n"
    rf"  (?P<both>{SSA}) = and i1 (?P=gt), (?P=le)\n"
    r"  ret i1 (?P=both)\n}"
)


def check(function: str) -> re.Match[str]:
    match = SHAPE.fullmatch(function)
    if not match or len(set(match.group("x", "frozen", "gt", "le", "both"))) != 5:
        raise ValueError(
            "expected two ordered comparisons of one frozen input and their conjunction"
        )
    lo, hi = (value(int(match[k], 16)) for k in ("lo", "hi"))
    for word, (_, _, result) in CASES.items():
        if (lo < value(word) <= hi) != (result == HALF):
            raise ValueError(f"wrong interval at {word:08x}")
    return match


def controls(match: re.Match[str]) -> int:
    """Displacing either endpoint in either direction must change a result."""
    original = match.string
    faults = []
    for field, witnesses in (
        ("lo", (0xB43FFFFE, 0xB43FFFFF)),
        ("hi", (0x33C00000, 0x33C00001)),
    ):
        start, end = match.span(field)
        for delta, witness in zip((-1, 1), witnesses, strict=True):
            changed = int(match[field], 16) + delta
            faults.append(
                (
                    original[:start] + f"{changed:08X}" + original[end:],
                    f"wrong interval at {witness:08x}",
                )
            )
    second = f"  {match['le']} = fcmp ole float "
    split = original.replace(second, f"  %other = freeze float {match['x']}\n" + second)
    faults.extend(
        [
            (
                split.replace(second + match["frozen"], second + "%other"),
                "expected two ordered",
            ),
            (
                original.replace(second + match["frozen"], second + match["x"]),
                "expected two ordered",
            ),
            (original.replace(" = and i1 ", " = or i1 "), "expected two ordered"),
        ]
    )
    for mutant, why in faults:
        try:
            check(mutant)
        except ValueError as exc:
            if not str(exc).startswith(why):
                raise
        else:
            raise ValueError(f"missed defect, expected {why}")
    return len(faults)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ir", type=Path, nargs="?", default=ROOT / "build/actgate.after.ll"
    )
    ir = parser.parse_args().ir.read_text()
    functions = re.findall(
        r"^define [^\n@]*@sigmoidf_eq_half\(.*?^}$", ir, re.DOTALL | re.MULTILINE
    )
    if len(functions) != 1:
        raise ValueError("expected one sigmoidf_eq_half definition")
    for word, expected in CASES.items():
        if stages(word) != expected:
            raise ValueError(f"incorrect staged witness at {word:08x}")
    match = check(functions[0])
    count = controls(match)
    print(
        f"ActGate sigmoidf_eq_half cuts={match['lo'].lower()},{match['hi'].lower()} "
        f"shared_freeze=1 boundaries={len(CASES)} rejected={count}"
    )


if __name__ == "__main__":
    main()
