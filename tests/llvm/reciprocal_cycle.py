"""Adversarial IR, independent integer arithmetic and compiled division chains."""

import ctypes
import random
import re
import subprocess
import tempfile
from array import array
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

PASS = "as-if-reciprocal-cycle"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def opt(ir, pipeline=PASS):
    return subprocess.check_output(
        [
            "opt",
            "-load-pass-plugin=build/AsIf.so",
            "-verify-each",
            "-passes=" + pipeline,
            "-S",
            "-o",
            "-",
            "-",
        ],
        text=True,
        input=ir,
        timeout=20,
    )


def dead():
    case = Path(__file__).with_name("reciprocal_cycle_dead.ll").read_text()
    # Vary the cycle length, location of the live-out and numerator.
    for k in range(1, 18):
        for i, a in enumerate(("1.0", "4.0")):
            ops = "".join(
                f"  %r{j} = fdiv float {a}, %r{(j + 1) % k}\n" for j in range(k)
            )
            case += f"define float @ring{k}_{i}() {{\n  ret float 0.0\ndead:\n{ops}  ret float %r0\n}}\n"
    plain = opt(case, "verify")
    require(plain == opt(case, PASS + "," + PASS), "unreachable cycle changed")


@dataclass(frozen=True)
class Format:
    name: str
    code: Literal["H", "I", "Q"]
    literal: str
    fraction: int
    exponent: int

    @property
    def sign(self):
        return 1 << (self.fraction + self.exponent)

    @property
    def inf(self):
        return self.sign - (1 << self.fraction)

    @property
    def one(self):
        return ((1 << (self.exponent - 1)) - 1) << self.fraction

    def show(self, w):
        return self.literal + f"{w:0{self.sign.bit_length() // 4}X}"

    def units(self, w):
        # Value in units of the least subnormal, excluding the sign.
        n = 1 << self.fraction
        e, m = divmod(w & (self.sign - 1), n)
        return (m + (n if e else 0)) << max(e - 1, 0)

    def step(self, a, x):
        """One exact division. Compare NaNs by class."""
        b = x & (self.sign - 1)
        sign = (a ^ x) & self.sign
        if b > self.inf:
            return self.inf + 1
        if b == self.inf:
            return sign
        if b == 0:
            return sign | self.inf
        q = self.fraction + (1 << (self.exponent - 1)) - 2
        numerator = self.units(a) << q
        denominator = self.units(x)
        shift = max(0, (numerator // denominator).bit_length() - 1 - self.fraction)
        d = denominator << shift
        high, rem = divmod(numerator, d)
        if 2 * rem > d or (2 * rem == d and high & 1):
            high += 1
        return sign | min(high + (shift << self.fraction), self.inf)

    def cases(self):
        n = 1 << self.fraction
        return (
            self.one,
            self.sign | self.one,
            self.one + 1,
            self.one - 3,
            self.one + n * 2,
            self.inf - 1,
            self.sign | 1,
            (1 << (self.exponent - 1)) * n - n * self.fraction,
            self.sign | (n - 1),
        )


TYPES = (
    Format("half", "H", "0xH", 10, 5),
    Format("bfloat", "H", "0xR", 7, 8),
    Format("float", "I", "f0x", 23, 8),
    Format("double", "Q", "0x", 52, 11),
)


def program(f, a, width, count, name):
    t, c = f.name, f.show(a)
    if width != 1:
        c = f"splat ({t} {c})"
        t = f"<{width} x {t}>"
    steps = "".join(f"  %r{j + 1} = fdiv {t} {c}, %r{j}\n" for j in range(count))
    return f"""define void @{name}(ptr %src, ptr %dst, i64 %n) {{
  br label %loop
loop:
  %i = phi i64 [ 0, %0 ], [ %next, %loop ]
  %x = getelementptr {f.name}, ptr %src, i64 %i
  %y = getelementptr {f.name}, ptr %dst, i64 %i
  %r0 = load {t}, ptr %x, align 1
{steps}  store {t} %r{count}, ptr %y, align 1
  %next = add i64 %i, {width}
  %done = icmp eq i64 %next, %n
  br i1 %done, label %exit, label %loop
exit:
  ret void
}}
"""


def negatives():
    bf = Path(__file__).with_name("reciprocal_cycle_bf16.ll").read_text()
    require(opt(bf) == opt(bf, "verify"), "shared bfloat divide")

    def chain(t, c, attr="", den="%x", fast="", meta=""):
        return f"""define {t} @name({t} %x) {attr} {{
  %u = fdiv {fast}{t} {c}, {den}{meta}
  %v = fdiv {t} {c}, %u
  %w = fdiv {t} {c}, %v
  ret {t} %w
}}
"""

    tests = [
        chain("float", c)
        for c in ("0.0", "-0.0", "f0x7f800000", "f0x7fc00042", "%x", "undef", "poison")
    ]
    tests.extend(
        chain("double", "1.0", fast=s + " ")
        for s in ("fast", "arcp", "nnan", "reassoc", "nsz", "ninf", "afn", "contract")
    )
    tests.extend(
        chain("float", "1.0", attr=a)
        for a in ("strictfp", "denormal_fpenv(dynamic)", "denormal_fpenv(preservesign)")
    )
    tests.extend(
        chain(t, "1.0", attr="denormal_fpenv(ieee, float: dynamic)")
        for t in ("half", "bfloat")
    )
    tests.extend(
        (
            chain("float", "1.0", meta=", !fpmath !0"),
            chain("float", "1.0").replace("fdiv float 1.0, %u", "fdiv float 2.0, %u"),
            chain("<2 x float>", "<float 1.0, float poison>"),
            chain("<2 x float>", "<float 1.0, float 2.0>"),
            chain("<vscale x 2 x float>", "splat (float 1.0)"),
        )
    )
    ir = (
        "".join(body.replace("@name", f"@case{i}") for i, body in enumerate(tests))
        + "!0 = !{float 2.0}\n"
    )
    require(opt(ir) == opt(ir, "verify"), "unlicensed fold")
    undef = opt(chain("float", "1.0"))
    require(
        undef.count("freeze float %x") == 1
        and "fdiv float 1.000000e+00, %asif.den" in undef
        and "@llvm.fabs.f32(float %asif.den)" in undef,
        "guard and first divide must agree",
    )
    defined = opt(
        chain("float", "1.0").replace("@name(float %x)", "@name(float noundef %x)")
    )
    require("freeze" not in defined and "select i1" in defined, "defined form")


def inputs(f: Format, a, index):
    # Each word, including NaNs, occurs in both vector and scalar loops.
    if f.code == "H" and index in (0, 2):
        return array(f.code, range(65536))
    rng = random.Random(123456789 + a)
    n = 1 << f.fraction
    points = [0, 1, 2, n, f.one, f.inf, a & (f.sign - 1), f.inf - 3]
    # Sample on both sides of the candidate overflow boundary with
    # exact arithmetic, then evaluate every division independently.
    l, h = 0, f.inf
    while h - l > 1:
        mid = (l + h) // 2
        if f.step(a, f.step(a, mid)) == f.inf:
            h = mid
        else:
            l = mid
    points.append(h)
    values = array(f.code)
    for x in points:
        for i in range(max(0, x - 9), min(f.sign, x + 10)):
            values.extend([i, i | f.sign])
    values.extend((f.inf + 1, f.inf | f.sign | n // 2, 2 * f.sign - 1))
    values.extend(rng.randrange(2 * f.sign) for _ in range(4096 - len(values)))
    return values


def finite_or_nan(f, w):
    return f.inf + 1 if (w & (f.sign - 1)) > f.inf else w


def check(f, got, want, tag):
    if got == want:
        return
    for i, (y, z) in enumerate(zip(got, want, strict=True)):
        if finite_or_nan(f, y) != z:
            raise ValueError((tag, i, hex(y), hex(z)))


def run(lib, name, data, f, expected):
    require(data.itemsize * 8 == f.sign.bit_length(), "storage width")
    entry = getattr(lib, name)
    entry.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64)
    entry.restype = None
    src = data.tobytes()
    # A missing store must never pass. Poison NaNs with finite zero.
    target = array(
        f.code, (0 if z > f.inf and z < f.sign else z ^ f.sign for z in expected)
    )
    target.extend([17, 23])
    entry(src, target.buffer_info()[0], len(data))
    require(target[-2:] == array(f.code, [17, 23]) and src == data.tobytes(), "bounds")
    check(f, target[:-2], expected, name)


def compile_ir(text, base):
    obj = base.with_suffix(".o")
    lib = base.with_suffix(".so")
    subprocess.run(
        ["llc", "-O2", "-relocation-model=pic", "-filetype=obj", "-o", obj, "-"],
        input=text,
        text=True,
        check=True,
        timeout=60,
    )
    subprocess.run(["clang", "-shared", obj, "-o", lib], check=True, timeout=60)
    return ctypes.CDLL(str(lib.resolve()))


def spec() -> Iterator[tuple[Format, int, int, int, int, str]]:
    for f in TYPES:
        if f.name == "bfloat":
            continue
        for i, a in enumerate(f.cases()):
            for width in (1, 8):
                for count in (3, 4, 7):
                    name = f"div_{f.name}_{i}_{width}_{count}"
                    yield f, i, a, width, count, name


def native(folder):
    code = "".join(program(f, a, w, c, n) for f, _, a, w, c, n in spec())
    folded = opt(code)
    twice = opt(folded, f"function({PASS}),default<O3>")
    bodies = dict(
        re.findall(r"define void @([^(]+)\([^\n]*\{(.*?)\n\}", folded, re.DOTALL)
    )
    require(len(bodies) == sum(1 for _ in spec()), "missing function")
    for f, i, a, w, c, n in spec():
        body = bodies[n]
        require(body.count(" fdiv ") == (1 if c % 2 else 2), n)
        if i == 0 and c % 2:
            require(
                body.count("freeze ") == 1
                and body.count("fcmp oge ") == 1
                and body.count("@llvm.copysign.") == 1
                and body.count("select ") == 1,
                n,
            )
        if i == 4:
            require(
                "freeze " not in body and "select " not in body, "unnecessary guard"
            )
    libs = [
        compile_ir(text, folder / tag)
        for text, tag in ((code, "stock"), (folded, "folded"), (twice, "optimized"))
    ]
    old = None
    for f, i, a, w, c, n in spec():
        if (f, a) != old:
            data = inputs(f, a, i)
            values = data
            answers = {}
            for d in range(1, 8):
                values = array(f.code, (f.step(a, b) for b in values))
                if d in (3, 4, 7):
                    answers[d] = values
            old = (f, a)
        for lib in libs:
            run(lib, n, data, f, answers[c])
    # Moving just the inclusive boundary on a real compiled loop must
    # change both signs at exactly the third-largest finite magnitude.
    f = TYPES[2]
    name = "mutant"
    mutated = opt(program(f, f.one, 1, 3, name)).replace("fcmp oge", "fcmp ogt")
    lib = compile_ir(mutated, folder / name)
    for sign in (0, f.sign):
        data = array(f.code, [sign | (f.inf - 3)])
        try:
            run(lib, name, data, f, array(f.code, [sign]))
        except ValueError as error:
            require(
                error.args == ((name, 0, hex(sign | 0x200000), hex(sign)),),
                "unexpected mutant failure",
            )
        else:
            raise ValueError("changed cutoff accepted")
    # Both omission and an incorrect zero sign must fail.
    for f in TYPES:
        v = array(f.code, [0, f.sign, 1, f.inf + 1])
        for changed in (array(f.code, [0, 0, 1, f.inf + 1]), v[:-1]):
            try:
                check(f, changed, v, "mutant")
            except ValueError:
                continue
            raise ValueError("incorrect result accepted")


if __name__ == "__main__":
    dead()
    negatives()
    with tempfile.TemporaryDirectory(dir="build") as d:
        native(Path(d))
    print(
        "Reciprocal cycles checked half, float and double chains and rejected a changed cutoff"
    )
