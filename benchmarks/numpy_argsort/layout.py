"""Set where the functions of an assembly file begin in a cache line of 64 bytes.

GCC aligns a function to 16 bytes, so its place in a line depends on the code before it. A
patch moves it by accident, and timsort's merge then takes up to 12% more or less time.

layout.py OFFSET <in.s >out.s       48 or 16
layout.py check A.so B.so A.s B.s   functions of both files begin at one offset in both libraries
"""

import re
import subprocess
import sys
from pathlib import Path

FUNCTION = re.compile(
    r"\t\.p2align 4\n((?:\t\.(?:globl|weak|hidden|type)[^\n]*\n)+)(_[\w.]+):\n(.*?)\n\t\.size\t\2,",
    re.DOTALL,
)


def place(text, offset):
    """A function begins at OFFSET, rounded down to the alignment that its loops need."""

    def move(found):
        need = max(map(int, re.findall(r"\t\.p2align (\d+)", found[3])), default=0)
        at = offset & -(1 << need)
        begin = "\t.p2align 6\n" + f"\t.skip {at}, 0xcc\n" * (at > 0)
        return found[0].replace("\t.p2align 4\n", begin, 1)

    return FUNCTION.sub(move, text)


def offsets(library):
    out = subprocess.run(["nm", library], check=True, capture_output=True, text=True)
    found = {}
    for line in out.stdout.splitlines():
        *at, kind, name = line.split()
        if kind in "tT" and at:
            found.setdefault(name, []).append(int(at[0], 16) % 64)
    return {name: at[0] for name, at in found.items() if len(at) == 1}


def check(a, b, *files):
    names = [{f[2] for f in FUNCTION.finditer(Path(p).read_text())} for p in files]
    a, b = offsets(a), offsets(b)
    both = sorted(names[0] & names[1] & set(a) & set(b))
    moved = [n for n in both if a[n] != b[n]]
    merges = {a[n] for n in both if n.startswith("_Z10amerge_at_")}
    if moved or not merges:
        raise SystemExit(
            f"{len(moved)} of {len(both)} functions differ in place: {moved[:3]}"
        )
    print(
        f"{len(both)} functions begin at the same place, the merges at {sorted(merges)}"
    )


if __name__ == "__main__":
    if sys.argv[1] == "check":
        check(*sys.argv[2:])
    else:
        sys.stdout.write(place(sys.stdin.read(), int(sys.argv[1])))
