"""Check that a Lean kernel definition has the operations of the C function.

The Lean proof is about a definition that was written by hand. Both sides always
return the correct word, so comparing outputs could not reveal a wrong
transcription. This reader parses the binary32 statements of the C function and the
`let` lines of the Lean definition, and compares every operation, operand and
constant. The integer statements around them are compared with a reviewed copy.
"""

import argparse
import re
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
C = ROOT / "kernels/x86_64/math_core_cr.h"
LEAN = ROOT / "AsIf/Float/CbrtKernel.lean"

# The integer steps that `CbrtKernel.fields` and `CbrtKernel.kernel` model.
BEFORE = """
uint32_t ux = asif_mc_f2u(x); uint32_t sign = ux & 0x80000000u;
uint32_t ax = ux & 0x7fffffffu; if (ax == 0u) return x;
if (ax >= 0x7f800000u) return x + x; int e_unbiased; uint32_t mant;
if (ax < 0x00800000u) { int lz = __builtin_clz(ax) - 8;
mant = (ax << lz) & 0x007fffffu; e_unbiased = -126 - lz; }
else { mant = ax & 0x007fffffu; e_unbiased = (int)(ax >> 23) - 127; }
int es = e_unbiased + 150; int q = (es * 43691) >> 17; int r = es - 3 * q;
uint32_t uz = 0x3f800000u | mant; float z = asif_mc_u2f(uz);
float X = asif_mc_u2f(uz + ((uint32_t)r << 23));
"""
AFTER = """
uint32_t out_u = asif_mc_f2u(yf) + (uint32_t)((q - 50) << 23);
return asif_mc_u2f(out_u | sign);
"""


class Mismatch(Exception):
    pass


def word(value):
    return struct.unpack("<I", struct.pack("<f", value))[0]


class Parser:
    def __init__(self, text, pattern):
        self.items = re.findall(pattern, text)
        if "".join(self.items) != re.sub(r"\s+", "", text):
            raise Mismatch(f"cannot read {text!r}")
        self.i = 0

    def peek(self):
        return self.items[self.i] if self.i < len(self.items) else None

    def take(self, want=None):
        item = self.peek()
        if item is None or (want is not None and item != want):
            raise Mismatch(f"expected {want}, found {item}")
        self.i += 1
        return item

    def all(self, rule):
        tree = rule()
        if self.peek() is not None:
            raise Mismatch(f"unread text from {self.peek()!r}")
        return tree


class CText(Parser):
    """C expressions of binary32 values, with the usual precedence."""

    def __init__(self, text):
        super().__init__(
            text, r"0x[0-9a-fA-F]+u|\d+\.\d+f|\d+|[A-Za-z_]\w*|==|[-+*/()?:,]"
        )

    def choice(self):
        first = self.sum()
        if self.peek() == "==":
            self.take()
            first = ("eq", first, self.sum())
        if self.peek() != "?":
            return first
        self.take()
        yes = self.choice()
        self.take(":")
        return ("if", first, yes, self.choice())

    def sum(self):
        tree = self.product()
        while self.peek() in ("+", "-"):
            tree = ("add" if self.take() == "+" else "sub", tree, self.product())
        return tree

    def product(self):
        tree = self.unary()
        while self.peek() in ("*", "/"):
            tree = ("mul" if self.take() == "*" else "div", tree, self.unary())
        return tree

    def unary(self):
        if self.peek() == "-":
            self.take()
            return ("neg", self.unary())
        item = self.take()
        if item == "(":
            tree = self.choice()
            self.take(")")
            return tree
        if item == "asif_mc_u2f":
            self.take("(")
            value = int(self.take().rstrip("u"), 16)
            self.take(")")
            return value
        if item == "fmaf":
            self.take("(")
            args = [self.choice()]
            for _ in range(2):
                self.take(",")
                args.append(self.choice())
            self.take(")")
            return ("fused", *args)
        if re.fullmatch(r"\d+\.\d+f", item):
            return word(float(item[:-1]))
        if re.fullmatch(r"\d+", item):
            return ("int", int(item))
        if not re.fullmatch(r"[A-Za-z_]\w*", item) or self.peek() == "(":
            raise Mismatch(f"unknown operand {item!r}")
        return item


ARITY = {"mul": 2, "add": 2, "sub": 2, "div": 2, "fused": 3, "neg": 1}


class LeanText(Parser):
    def __init__(self, text):
        super().__init__(text, r"0x[0-9a-fA-F]+|[A-Za-z_]\w*|[()]")

    def call(self):
        if self.peek() in ARITY:
            name = self.take()
            return (name, *(self.atom() for _ in range(ARITY[name])))
        return self.atom()

    def atom(self):
        item = self.take()
        if item == "(":
            tree = self.call()
            self.take(")")
            return tree
        if item in ARITY or item == ")":
            raise Mismatch(f"expected an operand, found {item!r}")
        return int(item, 16) if item.startswith("0x") else item


def squeeze(text):
    return " ".join(re.sub(r"/\*.*?\*/|//[^\n]*", " ", text, flags=re.DOTALL).split())


def c_steps(text, name):
    found = re.findall(
        rf"static inline float {name}\(float x\) \{{\n(.*?)\n\}}\n", text, re.DOTALL
    )
    if len(found) != 1:
        raise Mismatch(f"{name} is not defined exactly once")
    body = squeeze(found[0])
    before, after = squeeze(BEFORE), squeeze(AFTER)
    if not body.startswith(before) or not body.endswith(after):
        raise Mismatch("the integer steps differ from the reviewed copy")
    steps = []
    for line in body[len(before) : -len(after)].split(";"):
        if not line.strip():
            continue
        m = re.fullmatch(r"\s*float (\w+) = (.*)", line, re.DOTALL)
        if not m:
            raise Mismatch(f"unexpected statement {line.strip()!r}")
        parser = CText(m[2])
        steps.append((m[1], parser.all(parser.choice)))
    return steps


def lean_steps(text):
    found = re.findall(
        r"\ndef value \(r : Nat\) \(z X : Word\) : Word :=\n(.*?)\n\n", text, re.DOTALL
    )
    if len(found) != 1:
        raise Mismatch("`value` is not defined exactly once")
    steps = []
    *lets, last = found[0].splitlines()
    for line in lets:
        m = re.fullmatch(r"  let (\w+)(?: : Word)? := (.*)", line)
        if not m:
            raise Mismatch(f"unexpected line {line!r}")
        case = re.fullmatch(
            r"match r with \| 0 => (\w+) \| 1 => (\w+) \| _ => (\w+)", m[2]
        )
        if case:
            a, b, c = (int(x, 16) for x in case.groups())
            tree = ("if", ("eq", "r", ("int", 0)), a)
            tree = (*tree, ("if", ("eq", "r", ("int", 1)), b, c))
        else:
            parser = LeanText(m[2])
            tree = parser.all(parser.call)
        steps.append((m[1], tree))
    parser = LeanText(last)
    return [*steps, ("yf", parser.all(parser.call))]


def compare(c_text, lean_text):
    c, lean = c_steps(c_text, "as_if_cbrtf_cr"), lean_steps(lean_text)
    if [n for n, _ in c] != [n for n, _ in lean]:
        raise Mismatch("the two sides name different steps")
    for (name, a), (_, b) in zip(c, lean):
        if a != b:
            raise Mismatch(f"{name}: C has {a}, Lean has {b}")
    return c


def operations(tree):
    if not isinstance(tree, tuple):
        return 0
    return (tree[0] in ARITY) + sum(map(operations, tree[1:]))


# One wrong edit for each kind of difference. Each must be reported.
PLANTED = [
    ("C", "0x3ee5b47du", "0x3ee5b47eu"),
    ("C", "fmaf(y, y, -y2_hi)", "fmaf(y, y, y2_hi)"),
    ("C", "(y3_hi - X) + y3_lo", "y3_hi - (X + y3_lo)"),
    ("C", "fmaf((3.0f * y) * delta1, delta1, res)", "fmaf(3.0f * (y * delta1), delta1, res)"),
    ("C", "1.0f / (3.0f * y2_hi)", "1.0f / (3.5f * y2_hi)"),
    ("C", "(r == 1) ? asif_mc_u2f(0x3fa14518u)", "(r == 2) ? asif_mc_u2f(0x3fa14518u)"),
    ("C", "int q = (es * 43691) >> 17;\n    int r = es - 3 * q;\n    uint32_t uz", "int q = (es * 43690) >> 17;\n    int r = es - 3 * q;\n    uint32_t uz"),
    ("Lean", "fused p46 z4 (fused p23 z2 p01)", "fused p46 z2 (fused p23 z2 p01)"),
    ("Lean", "mul res inv", "mul inv res"),
    ("Lean", "fused (neg res_h) inv y", "fused (neg res) inv y"),
]  # fmt: skip


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=Path, default=C)
    parser.add_argument("--lean", type=Path, default=LEAN)
    args = parser.parse_args()
    c, lean = args.c.read_text(), args.lean.read_text()
    steps = compare(c, lean)
    start = c.index("static inline float as_if_cbrtf_cr(float x) {")
    for side, old, new in PLANTED:
        text = c[start:] if side == "C" else lean
        if old not in text:
            raise Mismatch(f"planted edit does not apply: {old!r}")
        wrong = text.replace(old, new, 1)
        try:
            compare(*((c[:start] + wrong, lean) if side == "C" else (c, wrong)))
        except Mismatch:
            continue
        raise Mismatch(f"planted edit was accepted: {new!r}")
    count = sum(operations(tree) for _, tree in steps)
    print(
        f"cbrtf: {len(steps)} steps and {count} binary32 operations agree with Lean. "
        f"{len(PLANTED)} planted edits rejected"
    )


if __name__ == "__main__":
    try:
        main()
    except Mismatch as e:
        sys.exit(f"lean_source: {e}")
