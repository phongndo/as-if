"""Enumerate left shifts *after* C promotions and insert unsigned observers.

The signed counterpart of (a << b) is a cast of a to the same width
signed type, the shift, then a cast back to the original unsigned type.
It is only parsed and translated. Never run that potentially undefined C.
The measured observer computes the original unsigned value and records
when the corresponding signed operation would fail. See shift_probe.c.
"""

import re
import sys
from dataclasses import dataclass
from itertools import pairwise
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as c
from tools.math32_history import SCALAR


@dataclass(frozen=True)
class Site:
    owner: str
    width: int
    start: int
    stop: int
    split: int
    left: str
    right: str

    def row(self, source):
        line = source.count(b"\n", 0, self.split) + 1
        column = self.split - source.rfind(b"\n", 0, self.split)
        return [self.owner, self.width, line, column, self.left, self.right]

    def observed(self, index):
        return f"probe{self.width}({index}, ({self.left}), ({self.right}))"

    def signed(self):
        return f"((uint{self.width}_t)((int{self.width}_t)({self.left}) << ({self.right})))"


def extent(node):
    r = node["range"]
    for pos in r.values():
        if "offset" not in pos or "tokLen" not in pos:
            c.fail(node, "macro or missing source position at a shift")
    return r["begin"]["offset"], r["end"]["offset"] + r["end"]["tokLen"]


def scan(path, *, signed=False):
    data = path.read_bytes()
    core = c.Core(c.parse(str(path)), path)
    if core.text() != c.OUTPUT.read_text():
        raise ValueError("different Lean word module after shift substitution")
    sites = []
    for name, fn in core.functions.items():
        for node in c.walk(fn.node):
            if node.get("opcode") != "<<":
                continue
            x, n = c.kids(node)
            allowed = c.SIGNED if signed else c.UNSIGNED
            if (
                node["kind"] != "BinaryOperator"
                or c.ctype(node) not in allowed
                or c.ctype(x) != c.ctype(node)
                or c.ctype(n) not in c.WIDTH
            ):
                c.fail(node, "unexpected promoted shift type")
            start, stop = extent(node)
            a, b = extent(x)
            j, k = extent(n)
            if a != start or k != stop or data[b:j].strip() != b"<<":
                c.fail(node, "shift not spelled at operand boundary")
            sites.append(
                Site(
                    name,
                    allowed[c.ctype(node)],
                    a,
                    k,
                    data.index(b"<<", b, j),
                    data[a:b].decode(),
                    data[j:k].decode(),
                )
            )
    sites.sort(key=lambda site: site.start)
    spelled = [match.start() for match in re.finditer(b"<<", data)]
    if [site.split for site in sites] != spelled:
        raise ValueError("not every left shift is represented once")
    if any(x.stop > y.start for x, y in pairwise(sites)):
        raise ValueError("nested or overlapping shift sites")
    return data, sites


def substitute(data, sites, replace):
    parts = []
    start = 0
    for i, site in enumerate(sites):
        parts.extend((data[start : site.start], replace(i, site).encode()))
        start = site.stop
    return b"".join([*parts, data[start:]])


def prepare(folder):
    folder = folder.resolve()
    data, sites = scan(ROOT / SCALAR)
    variant = folder / "signed.h"
    variant.write_bytes(substitute(data, sites, lambda _, s: s.signed()))
    _, changed = scan(variant, signed=True)
    if [(s.owner, s.width, s.right) for s in sites] != [
        (s.owner, s.width, s.right[1:-1]) for s in changed
    ]:
        raise ValueError("shift count or ownership changed after substitution")
    (folder / "shifted.h").write_bytes(
        substitute(data, sites, lambda i, s: s.observed(i))
    )
    (folder / "sites.h").write_text(f"#define SITES {len(sites)}\n")
    return [s.row(data) for s in sites]
