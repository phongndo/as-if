"""Move every function of an assembly file inside its cache line, for a second layout.

usage: python3 shift_half.py OBJECT ASSEMBLY >MOVED
OBJECT holds the same functions in the first layout. In MOVED each one begins 32 bytes further inside a
line of 64. Padding in front of the file is not enough: the compiler aligns some loops to 64 bytes, and
behind such a loop every function is at its old place again. The code itself does not change.
"""

import re
import sys
from pathlib import Path

from unchanged import FUNCTION, Object

LINE, STEP = 64, 32


def offsets(path):
    """Where the functions in the section .text begin inside a cache line."""
    found = Object(Path(path))
    return {
        name: at % LINE
        for name, kind, section, at, _ in found.symbols
        if kind == FUNCTION and section and found.names[section] == ".text"
    }


def moved(assembly, places):
    """The assembly with an alignment and a gap in front of each of these functions."""
    for name, at in places.items():
        label = f"\n{name}:\n"
        if assembly.count(label) != 1:
            raise ValueError(f"{assembly.count(label)} labels {name}")
        gap = (at + STEP) % LINE
        skip = f"\n\t.skip {gap}, 0xcc" if gap else ""
        assembly = assembly.replace(label, f"\n\t.p2align 6{skip}{label}")
    return assembly


def check(old, new):
    """The functions of the first layout, which must all have moved by the step in the second one."""
    for name, at in old.items():
        if new.get(name) != (at + STEP) % LINE:
            raise ValueError(f"{name} is at {at} and {new.get(name)}")


if __name__ == "__main__":
    first, assembly = map(Path, sys.argv[1:])
    text = assembly.read_text()
    if re.search(r"^\s*\.section\s+\.text\.[^u]", text, re.MULTILINE):
        raise SystemExit("functions in sections of their own")
    sys.stdout.write(moved(text, offsets(first)))
