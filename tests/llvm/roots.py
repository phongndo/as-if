"""Reflect the output of opt into a small Lean comparison language.

This accepts only the straight-line, scalar IR generated here. Refuse any
unknown operation, operand or predicate. The parser and the correspondence
between LLVM and Filter are test infrastructure, not verified translations.
"""

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Format:
    ty: str
    suffix: str
    lean: str
    width: int
    fraction: int

    @property
    def sign(self):
        return 1 << (self.width - 1)

    @property
    def inf(self):
        return self.sign - (1 << self.fraction)

    @property
    def q(self):
        return (1 << (self.width - self.fraction - 2)) - 2 + self.fraction

    def value(self, x):
        exponent, frac = divmod(x, 1 << self.fraction)
        if not exponent:
            return frac
        return ((1 << self.fraction) + frac) << (exponent - 1)

    def down(self, i):
        # Independent integer search proposes a witness. Lean will check
        # its two neighbors; the LLVM pass computes a directed APFloat product.
        if i < 0 or i > self.inf:
            return 0
        if i >= self.inf - 1:
            return i
        product = self.value(i) * self.value(i + 1)
        lo, hi = 0, self.inf
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if self.value(mid) << self.q <= product:
                lo = mid
            else:
                hi = mid
        return lo

    def cases(self):
        one = self.inf // 2 - (1 << (self.fraction - 1))
        yield from (
            0,
            self.sign,
            1,
            self.sign | 1,
            (1 << self.fraction) - 1,
            1 << self.fraction,
            one - (self.q // 2 << self.fraction) + 1,
            one - 1,
            one,
            one + 1,
            one + (1 << (self.fraction - 1)) + 1,
            self.inf - 2,
            self.inf - 1,
            self.inf,
            self.inf + 1,
            self.sign | one,
            self.sign | self.inf,
            2 * self.sign - 1,
        )


FORMATS = (
    Format("half", "f16", "binary16", 16, 10),
    Format("bfloat", "bf16", "bfloat16", 16, 7),
    Format("float", "f32", "binary32", 32, 23),
    Format("double", "f64", "binary64", 64, 52),
)
PREDS = [
    "false",
    "oeq",
    "ogt",
    "oge",
    "olt",
    "ole",
    "one",
    "ord",
    "uno",
    "ueq",
    "ugt",
    "uge",
    "ult",
    "ule",
    "une",
    "true",
]
PLUGIN = Path("build/AsIf.so")


def transform(src):
    return subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            "-passes=as-if",
            "-verify-each",
            "-S",
            "-o",
            "-",
            "-",
        ],
        input=src,
        text=True,
    )


def frozen(body):
    """Whether x and y are each read once, by a freeze or by a cast that it reads.

    An undefined input is then one defined choice. An unfrozen read must fail.
    """

    def once(body, v):
        reads = [
            line
            for line in body.splitlines()
            if re.search(re.escape(v) + r"(?![\w.])", line.split(" = ")[-1])
        ]
        if len(reads) == 1 and " = bitcast " in reads[0]:
            return once(body, reads[0].split(" = ")[0].strip())
        return len(reads) == 1 and " = freeze " in reads[0]

    good = once(body, "%x") and once(body, "%y")
    for v in ("x", "y") if good else ():
        # Let the last read of the frozen value read the input itself.
        head, read, tail = body.rpartition(f"%asif.{v}")
        if not read or once(f"{head}%{v}{tail}", f"%{v}"):
            raise ValueError(f"missed an unfrozen read of %{v}")
    return good


def recover_words(pairs):
    # Ask the IR reader to decode its own decimal and hex print forms.
    ir = []
    for i, (f, token) in enumerate(pairs):
        if not re.fullmatch(r"[-+a-fA-F0-9.x]+", token):
            raise ValueError(token)
        t = f"i{f.width}"
        ir.append(f"define {t} @w{i}() {{ ret {t} bitcast ({f.ty} {token} to {t}) }}")
    output = subprocess.check_output(
        ["opt", "-S", "-passes=instsimplify", "-o", "-", "-"],
        input="\n".join(ir),
        text=True,
    )
    values = re.findall(r"define i(\d+) @w(\d+)\(\) \{\s+ret i\1 (-?\d+)\s+}", output)
    if len(values) != len(pairs):
        raise ValueError("word count mismatch")
    result = {}
    for width, i, value in values:
        f, token = pairs[int(i)]
        if f.width != int(width):
            raise ValueError("mixed bit widths")
        result[f, token] = int(value) % (2 * f.sign)
    return result


def parse(f, body, words, *, word_code=False):
    env = {"true": "(.lit true)", "false": "(.lit false)"}
    aliases = {"%x"}
    lines = body.strip().splitlines()
    for line in lines[:-1]:
        var, op = line.strip().split(" = ")
        if not re.fullmatch(r"%[a-zA-Z0-9.]+", var) or var in aliases or var in env:
            raise ValueError(line)
        if op == f"freeze {f.ty} %x":
            aliases.add(var)
            continue
        kind, lhs, rhs = op.replace(",", "").split(maxsplit=2)
        if kind == "fcmp":
            ty, value, token = rhs.split()
            if ty != f.ty or value not in aliases:
                raise ValueError(line)
            k = words[f, token]
            if word_code:
                env[var] = f"(.fcmp {PREDS.index(lhs)} {k})"
                continue
            if k > f.inf:
                raise ValueError(f"unexpected threshold {k}")
            if lhs == "oge" and k == 0:
                env[var] = f"(.gt {f.inf - 1})"
            elif lhs in ("ole", "ogt"):
                env[var] = f"(.{lhs[1:]} {f.inf + k})"
            else:
                raise ValueError(line)
        elif lhs == "i1":
            a, b = rhs.split()
            if kind == "xor" and b == "true":
                env[var] = f"(.invert {env[a]})"
            elif kind in ("and", "or"):
                tag = "both" if kind == "and" else "either"
                env[var] = f"(.{tag} {env[a]} {env[b]})"
            else:
                raise ValueError(line)
        else:
            raise ValueError(line)
    ret, ty, value = lines[-1].split()
    if ret != "ret" or ty != "i1":
        raise ValueError(lines[-1])
    return env[value]


def main():
    specs, ir = {}, []
    for f in FORMATS:
        ir.append(f"declare {f.ty} @llvm.sqrt.{f.suffix}({f.ty})")
        for j, y in enumerate(f.cases()):
            for p, pred in enumerate(PREDS):
                name = f"root_{f.suffix}_{j}_{p}"
                token = f"f0x{y:0{f.width // 4}X}"
                args = f"%s, {token}"
                if (j + p) % 2:
                    args = f"{token}, %s"
                    pred = PREDS[(p & 9) | ((p & 2) << 1) | ((p & 4) >> 1)]
                specs[name] = f, y, p
                # The pass declines BF16 values it would have to freeze.
                defined = " noundef" if f.ty == "bfloat" else ""
                ir.append(f"""define i1 @{name}({f.ty}{defined} %x) {{
  %s = call {f.ty} @llvm.sqrt.{f.suffix}({f.ty} %x)
  %b = fcmp {pred} {f.ty} {args}
  ret i1 %b
}}""")
    src = "\n".join(ir) + "\n"
    Path("build/roots.ll").write_text(src)
    out = transform(src)
    Path("build/roots.after.ll").write_text(out)
    functions = re.findall(
        r"^define i1 @(\w+)\((\w+)(?: noundef)? %x\) \{([^}]*)}", out, re.MULTILINE
    )
    if len(functions) != len(specs) or {t[0] for t in functions} != set(specs):
        raise ValueError("wrong function set")
    tokens = {}
    for name, ty, body in functions:
        f, _, _ = specs[name]
        if ty != f.ty:
            raise ValueError(name)
        for token in re.findall(r"fcmp \w+ \w+ %[\w.]+, (\S+)", body):
            tokens[f, token] = None
    words = recover_words(list(tokens))
    lean = [
        "import AsIf.Optimizations.RootCheck",
        "open AsIf AsIf.RootCompare",
        "set_option exponentiation.threshold 4096",
    ]
    for name, _, body in functions:
        f, y, p = specs[name]
        expr = parse(f, body, words)
        lo, hi = f.down(y - 1), f.down(y)
        lean.append(f"-- {name}")
        lean.append(
            f"example : check Format.{f.lean} {y} {p} {lo} {hi} {expr} = true "
            ":= by decide +kernel"
        )
    # Negative controls: independent corruption of a proposed cut, removal of
    # the negative-input guard, and using the rounded square instead.
    lean += [
        "example : certificate Format.binary32 0x3fc00000 0x40100001 = false := by decide +kernel",
        (
            "example : check Format.binary32 0x3fc00001 4 0x40100000 0x40100002 "
            "(.le (0x7f800000 + 0x40100000)) = false := by decide +kernel"
        ),
        (
            "example : check Format.binary32 0x3fc00001 4 0x40100000 0x40100002 "
            "(.both (.gt 0x7f7fffff) (.le (0x7f800000 + 0x40100001))) = false := by decide +kernel"
        ),
    ]
    file = Path("build/CheckRoots.lean")
    file.write_text("\n".join(lean) + "\n")
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", file], check=True
    )
    print(
        f"opt: {len(specs)} scalar root filters checked by the kernel; 3 negative controls"
    )


if __name__ == "__main__":
    main()
