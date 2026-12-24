"""Give every function another place in a cache line of 64 bytes, for a second layout.

GCC aligns functions to 16 bytes and small loops to 64, so the code of each file begins at a
multiple of 64. Code in front of it moves a function to another line, never within its line.

shift.py OBJECT <in.s >out.s   functions begin 16 bytes later than in OBJECT, modulo 64.
                               Loops keep the alignment that the compiler asked for.
shift.py check A.so B.so OBJECTS   fails unless that holds for every function of the objects
"""

import re
import subprocess
import sys

SHIFT = 16
FUNCTION = re.compile(
    r"^\t\.p2align 4\n((?:\t\.(?:globl|hidden|type)\t[^\n]*\n)+)([\w.]+):\n",
    re.MULTILINE,
)


def places(file):
    """Where the functions of each name begin in their line. Parts that GCC calls cold,
    outside of .text, have no alignment and are left out."""
    out = subprocess.run(["nm", file], check=True, capture_output=True, text=True)
    found = {}
    for line in out.stdout.splitlines():
        *at, kind, name = line.split()
        if kind in "tT" and not name.endswith(".cold"):
            found.setdefault(name, []).append(int(at[0], 16) % 64)
    return found


def moved(text, before):
    """The assembly with every function at its new place."""
    names = [m[2] for m in FUNCTION.finditer(text)]
    if sorted(names) != sorted(before):
        raise SystemExit(f"other functions: {sorted({*names} ^ {*before})}")

    def move(m):
        (at,) = before[m[2]]
        skip = (at + SHIFT) % 64
        pad = f"\t.skip {skip}, 0xcc\n" if skip else ""
        return f"\t.p2align 6\n{pad}{m[1]}{m[2]}:\n"

    return FUNCTION.sub(move, text)


def check(a, b, names):
    """The number of functions, all of them SHIFT bytes later in B than in A."""
    same = [
        name
        for name in sorted(names)
        if sorted((at + SHIFT) % 64 for at in a.get(name, ()))
        != sorted(b.get(name, "?"))
    ]
    if same or not names:
        raise SystemExit(f"{len(same)} of {len(names)} functions not moved: {same[:5]}")
    return len(names)


if __name__ == "__main__":
    if sys.argv[1] == "check":
        a, b, *objects = map(places, sys.argv[2:])
        count = check(a, b, {name for found in objects for name in found})
        print(
            f"{count} functions begin {SHIFT} bytes later in {sys.argv[3]}, modulo 64"
        )
    else:
        sys.stdout.write(moved(sys.stdin.read(), places(sys.argv[1])))
