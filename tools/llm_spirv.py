"""Expand the shared binary32 operations and check inference shader rounding sites."""

import argparse
import re
from pathlib import Path

INCLUDE = "; @include rn32.spvinc"


def expand(path: Path) -> str:
    source = path.read_text()
    decorated = set(re.findall(r"OpDecorate (%\w+) NoContraction", source))
    operations = set(
        re.findall(
            r"(%\w+)\s*= (?:OpF(?:Mul|Sub|Add)|OpExtInst %f32 %ext Fma) ", source
        )
    )
    if operations != decorated:
        raise ValueError(
            f"{path}: check NoContraction {sorted(operations ^ decorated)}"
        )
    if "OpFDiv " in source or "%ext Sqrt " in source:
        raise ValueError(f"{path}: expected calls to rn32.spvinc")
    if "OpFunctionCall %f32 %rn_" in source:
        if source.count(INCLUDE) != 1:
            raise ValueError(f"{path}: expected one {INCLUDE}")
        source = source.replace(INCLUDE, path.with_name("rn32.spvinc").read_text())
    return source


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    print(expand(args.source), end="")
