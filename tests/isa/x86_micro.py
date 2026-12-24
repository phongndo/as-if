"""Test the decoder AsIf/X86/Micro.lean against llvm-objdump and against a CPU.

  x86_micro.py tests FILE...     print tests for x86_micro.c: every instruction in these files, the
                                 same forms with other registers, and the forms of `extra`
  x86_micro.py pick N TESTS      N tests for each form, for the archive
  x86_micro.py rules RECORDS     which rows of the opcode tables in the decoder have no record
  x86_micro.py coverage FILE...  compare length, operands, flags and targets with llvm-objdump
  x86_micro.py                   replay zen5-micro.vectors on the model, with planted defects
  x86_micro.py --execute BINARY  run the tests of the archive again on this CPU and replay them

FILE is a shared library or an object file. Needs llvm-objdump, llvm-mc and lake.
"""

import hashlib
import itertools
import re
import struct
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "zen5-micro.vectors"
SHA = "d9c923d58d1d221eee3a09701e2ab5b220dc57f242b21fc8884222ab506b4bd9"
RECORDS = "5019 records, 0 mismatches"
CODE, CODE_SIZE = 0x10000000, 0x200000
SLOT = CODE + 0x100000
DATA = 0x20000000
M64 = 2**64 - 1

LOW = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"]
R64 = LOW + [f"r{i}" for i in range(8, 16)]
R32 = ["e" + r[1:] for r in LOW] + [f"r{i}d" for i in range(8, 16)]
R16 = [r[1:] for r in LOW] + [f"r{i}w" for i in range(8, 16)]
R8 = ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"] + [
    f"r{i}b" for i in range(8, 16)
]
XMM = [f"xmm{i}" for i in range(16)]
CLASSES = {"r64": R64, "r32": R32, "r16": R16, "r8": R8, "xmm": XMM}
KIND = {r: (k, i) for k, rs in CLASSES.items() for i, r in enumerate(rs)}
CONDS = [
    "o",
    "no",
    "b",
    "ae",
    "e",
    "ne",
    "be",
    "a",
    "s",
    "ns",
    "p",
    "np",
    "l",
    "ge",
    "le",
    "g",
]

MEM = re.compile(r"^(-?0x[0-9a-f]+|-?\d+)?\((?:%(\w+))?(?:,%(\w+)(?:,(\d))?)?\)$")


def split(text):
    """The operands of an instruction in AT&T syntax, sources first."""
    out, depth, cur = [], 0, ""
    for ch in text:
        depth += (ch == "(") - (ch == ")")
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    return out + [cur.strip()] if cur.strip() else out


def clean(text):
    return re.split(r"\s+#\s", text)[0].removeprefix("{load} ").strip()


def shape(op):
    """The kind of an operand, for the name of a form."""
    star, op = ("*", op[1:]) if op.startswith("*") else ("", op)
    if op.startswith("$"):
        return "imm"
    if op.startswith("%cs:"):
        return "[cs]"
    if op.startswith("%"):
        return star + KIND[op[1:]][0]
    if m := MEM.match(op):
        disp, b, i, s = m.groups()
        if b == "rip":
            return star + "[rip]"
        parts = (
            ["base"] * bool(b) + [f"index*{s or 1}"] * bool(i) + ["disp"] * bool(disp)
        )
        return star + "[" + "+".join(parts) + "]"
    return "rel" if re.match(r"^0x[0-9a-f]+", op) else op


def form(text):
    name, _, rest = clean(text).partition("\t")
    if not rest:
        name, _, rest = clean(text).partition(" ")
    # The operand `1` of a shift and `cl` are part of the form.
    ops = split(rest)
    kinds = [shape(o) for o in ops]
    if re.match(r"^sh[lr]d", name) and ops[0] == "%cl":
        kinds[0] = "cl"
    return name, ops, name + " " + ",".join(kinds)


def run(*args, data=None, ok=True):
    r = subprocess.run(args, input=data, capture_output=True, check=False)
    if ok and r.returncode:
        raise SystemExit(f"{args}: {r.stderr.decode()[-2000:]}")
    return r


def disassemble(path):
    """(offset, bytes, text) for all of .text, with the padding `int3`."""
    out = []
    dump = run("llvm-objdump", "-d", str(path)).stdout.decode()
    for line in dump.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):((?: [0-9a-f]{2})+)\s*(?:\t(.*))?$", line)
        if not m:
            continue
        if m[3]:
            out.append((int(m[1], 16), bytes.fromhex(m[2]), m[3].strip()))
        else:
            o, b, t = out[-1]
            out[-1] = (o, b + bytes.fromhex(m[2]), t)
    return out


def reversed_form(code):
    """The other encoding of an integer instruction on two registers: `op r, r/m`."""
    i = code[0] >> 4 == 4
    rex, op, modrm = code[0] if i else 0, code[i] | 2, code[i + 1]
    rex = rex & 0x4A | (rex & 1) << 2 | rex >> 2 & 1
    modrm = 0xC0 | (modrm & 7) << 3 | modrm >> 3 & 7
    return bytes([rex] * i + [op, modrm])


def assemble(texts):
    """The bytes of each instruction, or None if there is no such instruction."""
    out = []
    r = run(
        "llvm-mc",
        "-triple=x86_64",
        "-show-encoding",
        data="\n".join(texts).encode(),
        ok=False,
    )
    if r.returncode:
        if len(texts) == 1:
            return [None]
        h = len(texts) // 2
        return assemble(texts[:h]) + assemble(texts[h:])
    for line in r.stdout.decode().splitlines():
        if m := re.search(r"encoding: \[([^\]]*)\]", line):
            out.append(
                bytes(int(x, 16) if x.startswith("0x") else 0 for x in m[1].split(","))
            )
    if len(out) != len(texts):
        raise SystemExit(f"llvm-mc: {len(out)} encodings for {len(texts)} lines")
    return out


# The forms that the decoder accepts: mnemonics, suffixes, and operands. R is a general
# register and A the accumulator, both of the size of the suffix b, l or q. B, W, L and
# Q are registers of a fixed size, X is an xmm register, M is memory, and `$a..b` are all
# numbers from a to b in steps of c for `$a..b/c`. {load} selects the encoding `op r, r/m`,
# and .s is the assembler's name for that. The registers are replaced later.
FORMS = """
add or adc sbb and sub xor cmp | b l q | R,R; {load}R,R; R,M; M,R; $5,R; $-3,M; $127,A
add or adc sbb and sub xor cmp | l q | $0x12345678,R; $-0x12345678,M; $0x7ffff123,A
test | b l q | R,R; R,M; $0x55,R; $0x41,M; $0x55,A
mov | b l q b.s l.s q.s | R,R
mov | b l q | R,M; M,R; $-7,R; $-7,M
not neg inc dec | b l q | R; M
movabsq | - | $0x123456789abcdef0,Q
cltq nop retq | - |
push | q | R; $5; $-0x12345; M
popq | - | Q
callq jmpq | - | *Q; *M
nop | l w q | M
shl shr sar | l q | $1,R; $2,R; $7,R; $31,R; $1,M; $2,M; $7,M; $31,M
shl shr sar | q | $32,R; $63,R; $63,M
shld shrd | l q | $1,R,R; $2,R,R; $7,R,R; $31,R,R; $1,R,M; $31,R,M; %cl,R,R; %cl,R,M
shld shrd | q | $32,R,R; $63,R,R; $63,R,M
imul | l q | R,R; M,R; $77,R,R; $-0x12345,M,R; $-0x12345,R,R; $77,M,R
div | l q | R; M
bt | l q | R,R
lea | l q | M,R; -7(,%rcx,2),R; (%rax,%rcx),R; 5(%rax,%rcx,8),R; 8(%rip),R
tzcnt lzcnt | l q | R,R; M,R
cmovCC | l q | R,R; M,R
setCC | - | B; M
shlx shrx sarx bzhi | l q | R,R,R; R,M,R
andn mulx | l q | R,R,R; M,R,R
movzb movsb | l q | B,R; M,R
movzw movsw | l q | W,R; M,R
movslq | - | L,Q; M,Q
vadd vsub vmul vdiv vmin vmax vsqrt | ss sd | X,X,X; M,X,X
vadd vsub vmul vdiv vand vandn vor vxor | ps pd | X,X,X; M,X,X
vcmp | ss sd | $0..7,X,X,X; $0..7,M,X,X
vround | ss sd | $0..15,X,X,X; $9,M,X,X
vfmadd132 vfmadd213 vfmadd231 vfmsub132 vfmsub213 vfmsub231 | ss sd | X,X,X; M,X,X
vfnmadd132 vfnmadd213 vfnmadd231 vfnmsub132 vfnmsub213 vfnmsub231 | ss sd | X,X,X; M,X,X
vucomi vcomi | ss sd | X,X; M,X
vcvtss2si vcvtsd2si vcvttss2si vcvttsd2si | - | X,L; M,L; X,Q; M,Q
vcvtsi2ss vcvtsi2sd | l q | R,X,X; M,X,X
vmov | ss sd ss.s sd.s | X,X,X
vmov | ss sd | M,X; X,M
vmovmskps vmovmskpd | - | X,L
vmovlps vmovlpd | - | X,M
vunpcklps vunpcklpd | - | X,X,X; M,X,X
vmovaps vmovapd vmovups vmovupd vmovdqa vmovdqu | - | X,X; M,X; X,M
vmovaps.s vmovapd.s vmovups.s vmovupd.s vmovdqa.s vmovdqu.s | - | X,X
vpand vpandn vpor vpxor vpunpckldq vcvtss2sd vcvtsd2ss | - | X,X,X; M,X,X
vmovddup vmovshdup vcvtdq2ps vcvtps2dq vcvttps2dq | - | X,X; M,X
vbroadcastss vpbroadcastd vmovq | - | X,X; M,X
vmovd | - | L,X; X,L; M,X; X,M
vmovq | - | Q,X; X,Q; X,M
vblendvps vblendvpd | - | X,X,X,X; X,M,X,X
vshufpd | - | $0..3,X,X,X; $0..3,M,X,X
vblendps vpblendd | - | $0..15,X,X,X; $0..15,M,X,X
vinsertps | - | $0..255/5,X,X,X; $0..63/7,M,X,X
vextractps | - | $0..3,X,L; $0..3,X,M
"""
MEMORY = [
    "(%rax)",
    "0x10(%rax)",
    "0x1234(%rax)",
    "(%rax,%rcx)",
    "8(%rax,%rcx,8)",
    "4(,%rcx,4)",
    "0x1234(%rax,%rcx,2)",
    "0x10(%rip)",
]


# Encodings that llvm-mc does not choose, for register numbers below 8.
RAW = [
    (lambda r: [0xC6, 0xC0 | r & 3, 0x85], lambda r: f"movb $-0x7b, %{R8[r & 3]}"),
    (
        lambda r: [0xC7, 0xC0 | r, 1, 2, 3, 0x84],
        lambda r: f"movl $-0x7bfcfdff, %{R32[r]}",
    ),
    (lambda r: [0xFF, 0xF0 | r], lambda r: f"pushq %{R64[r]}"),
    (lambda r: [0x0F, 0x1F, 0xC0 | r], lambda r: f"nopl %{R32[r]}"),
    (lambda r: [0x48, 0x0F, 0x1F, 0xC0 | r], lambda r: f"nopq %{R64[r]}"),
    (
        lambda r: [0xC4, 0xE1, 0xF9, 0x6E, r << 3 | 1],
        lambda r: f"vmovq (%rcx), %xmm{r}",
    ),
    (
        lambda r: [0xC4, 0xE1, 0xF9, 0x7E, r << 3 | 1],
        lambda r: f"vmovq %xmm{r}, (%rcx)",
    ),
]


def extra():
    out = []
    size = {"b": ("%dl", "%al"), "l": ("%edx", "%eax"), "q": ("%rdx", "%rax")}
    fixed = {"B": "%dl", "W": "%dx", "L": "%edx", "Q": "%rdx", "X": "%xmm1"}
    memory = itertools.cycle(MEMORY)
    for line in FORMS.strip().splitlines():
        names, suffixes, operands = (x.strip() for x in line.split("|"))
        names = [
            n.replace("CC", c)
            for n in names.split()
            for c in (CONDS if "CC" in n else [""])
        ]
        for name, suffix, ops in itertools.product(
            names, suffixes.split(), operands.split(";")
        ):
            suffix = suffix.strip("-")
            r, a = size.get(suffix[:1], ("", ""))
            ops = ops.strip()
            load = "{load} " * ops.startswith("{load}")
            ops = ops.removeprefix("{load}")
            numbers = [""]
            if m := re.match(r"^\$(\d+)\.\.(\d+)(?:/(\d+))?", ops):
                step = int(m[3] or 1)
                numbers = [f"${n}" for n in range(int(m[1]), int(m[2]) + 1, step)]
                ops = ops[m.end() :]
            for number in numbers:
                text = re.sub(
                    r"\b[RAMBWLQX]\b",
                    lambda m, r=r, a=a: (
                        next(memory) if m[0] == "M" else {"R": r, "A": a, **fixed}[m[0]]
                    ),
                    ops,
                )
                out.append(f"{load}{name}{suffix} {number}{text}".strip())
    return out


def reregister(text, rnd):
    """The same instruction with random registers. One in three repeats a register."""
    seen = []
    if re.match(r"^\w+ \$\S+, ?%(al|eax|rax)$", text) and rnd.random() < 0.5:
        # The short form for the accumulator.
        return text

    def pick(m):
        r = m[1]
        if r in ("rip", "cl") and (r == "rip" or re.match(r"^sh[lr]d", text)):
            return "%" + r
        k = KIND[r][0]
        i = rnd.choice(seen) if seen and rnd.random() < 0.34 else rnd.randrange(16)
        seen.append(i)
        return "%" + CLASSES[k][i]

    # rsp is no index, and rax is the accumulator of the short forms.
    while True:
        seen.clear()
        t = re.sub(r"%(\w+)", pick, text)
        if not re.search(r",%rsp(,\d)?\)", t):
            return t


def close(name, xs, rnd):
    """Lanes where a comparison is equal or nearly so, a number is halfway between integers, or
    the sum in an fma cancels, so that its result is the rounding error of the product."""
    double = name.endswith("d")
    fp, integer, bits = ("<d", "<Q", 52) if double else ("<f", "<I", 23)

    def word(x):
        return struct.unpack(integer, struct.pack(fp, x))[0]

    def number():
        return rnd.choice([1, -1]) * (1 + rnd.getrandbits(bits) / 2**bits)

    if name.startswith("vround"):
        x = rnd.randrange(8) + rnd.choice([0.25, 0.5, 0.75])
        return {16 + 4 * xs[0]: word(rnd.choice([1, -1]) * x)}
    if len(xs) != len(set(xs)):
        return {}
    if re.match(r"^v(u?comi|cmp|min|max)", name) and len(xs) >= 2:
        a = word(rnd.choice([number(), 0.0, -0.0]))
        b = rnd.choice([a, a, a ^ 1, a ^ 1 << (63 if double else 31)])
        return {16 + 4 * xs[0]: a, 16 + 4 * xs[1]: b}
    m = re.match(r"^vf(n?)m(add|sub)(\d)(\d)(\d)", name)
    if m and len(xs) == 3:
        x = dict(zip("321", xs, strict=True))
        a, b = number(), number()
        c = struct.unpack(fp, struct.pack(fp, a * b))[0]
        c = c if bool(m[1]) != (m[2] == "sub") else -c
        return {16 + 4 * x[m[k]]: word(v) for k, v in ((3, a), (4, b), (5, c))}
    return {}


ALIGNED = re.compile(r"^(vmovap[sd]|vmovdqa)")
ADDRESS_ONLY = re.compile(r"^(lea|nop)")


def setup(code, text, rnd):
    """The code with its rip displacement replaced, and the changes of the state that make the
    addresses valid."""
    name, ops, _ = form(text)
    regs, mem = {}, []
    target = CODE + rnd.randrange(CODE_SIZE // 2 - 64)
    indirect = re.match(r"^(call|jmp)", name) and ops and ops[0].startswith("*")
    ops = [o.lstrip("*") for o in ops]
    m = next((m for o in ops if (m := MEM.match(o))), None)
    if m and not ADDRESS_ONLY.match(name):
        at = DATA + 0x40 + rnd.randrange(0x100)
        if ALIGNED.match(name) or rnd.random() < 0.5:
            at &= ~15
        if rnd.random() < (0.1 if ALIGNED.match(name) else 0.02):
            # A misaligned address, or one at the end of a page or without a page.
            at = rnd.choice(
                [DATA + 0x48, DATA + 0xFFC, DATA + 0x1008, DATA + 0x1FFC, DATA - 4]
            )
        disp = int(m[1] or "0", 0)
        b, i, s = m[2], m[3], int(m[4] or 1)
        if b == "rip":
            old = (disp & 0xFFFFFFFF).to_bytes(4, "little")
            p = code.rfind(old)
            if p < 0:
                raise SystemExit(f"no displacement in {code.hex()} {text}")
            code = (
                code[:p]
                + ((at - SLOT - len(code)) & 0xFFFFFFFF).to_bytes(4, "little")
                + code[p + 4 :]
            )
        elif b and i and b != i:
            v = rnd.choice([rnd.randrange(16), rnd.getrandbits(64)])
            regs[R64.index(i)] = v
            regs[R64.index(b)] = at - disp - v * s
        elif i:
            f = s + (b == i)
            v = (at - disp) // f
            at = v * f + disp
            regs[R64.index(i)] = v
        else:
            regs[R64.index(b)] = at - disp
        if indirect and DATA <= at <= DATA + 0x1F8:
            mem.append((at, target))
        if name.startswith("div") and rnd.random() < 0.8 and DATA <= at <= DATA + 0x1F8:
            v = rnd.getrandbits(64) >> rnd.randrange(60) | 1 << 32 | 1
            mem.append((at, v))
            regs.setdefault(
                2, rnd.randrange(v & (0xFFFFFFFF if name[3] == "l" else M64))
            )
    if re.match(r"^(push|pop|call|ret)", name) and 4 not in regs:
        sp = DATA + 0x40 + 8 * rnd.randrange(40)
        if rnd.random() < 0.02:
            sp = rnd.choice([DATA, DATA + 4, DATA + 0x1008, DATA + 0x2000])
        if not (name.startswith("push") and "%rsp" in ops and rnd.random() < 0.3):
            regs[4] = sp
        if name.startswith("ret") and DATA <= sp <= DATA + 0x1F8:
            mem.append((sp, target))
    if indirect and not m:
        regs[R64.index(ops[0][1:])] = target
    if name.startswith("div") and not m and rnd.random() < 0.85:
        k = KIND[ops[0][1:]][1]
        v = rnd.getrandbits(64) >> rnd.randrange(60) | 1 << 32 | 1
        if k not in (0, 2):
            regs[k] = v
            regs[2] = rnd.randrange(v & (0xFFFFFFFF if name[3] == "l" else M64))
    if name.startswith("imul") and rnd.random() < 0.6:
        # Products that fit, or almost.
        half = 16 if name.endswith("l") else 32
        for o in ops:
            if o.startswith("%") and (k := KIND[o[1:]][1]) not in regs:
                regs[k] = rnd.choice([1, -1]) * rnd.getrandbits(half - rnd.randrange(3))
    xs = [KIND[o[1:]][1] for o in ops if o.startswith("%xmm")]
    if xs and rnd.random() < (0.7 if name.startswith("vround") else 0.3):
        regs.update(close(name, xs, rnd))
    if (
        re.match(r"^sh[lr]d", name)
        and ops[0] == "%cl"
        and 1 not in regs
        and rnd.random() < 0.5
    ):
        regs[1] = rnd.getrandbits(58) << 6 | rnd.choice([0, 0, 1, 1, 2, 31, 32, 33, 63])
    if name.startswith("bzhi") and rnd.random() < 0.7:
        k = KIND[ops[0][1:]][1]
        if k not in regs:
            regs[k] = rnd.getrandbits(56) << 8 | rnd.randrange(70)
    changes = [f"{k}={v & M64:x}" for k, v in sorted(regs.items())]
    changes += [f"@{a:x}={v:x}" for a, v in mem]
    return code, ",".join(changes) or "-"


def is_float(name):
    return bool(
        re.match(r"^v(add|sub|mul|div|sqrt|min|max|cvt|round|fn?m|cmp|u?comi)", name)
    )


def one(code, text, rnd, mxcsr=None):
    code, change = setup(code, text, rnd)
    if mxcsr is None:
        mxcsr = 0x1F80 | (rnd.randrange(64) if rnd.random() < 0.1 else 0)
    return f"{code.hex()} {rnd.getrandbits(64):x} {mxcsr:x} {change}"


# The case that shows why the NaN of an fma depends on more than the values: -(a*b)+c with a NaN,
# and a*b+c with the negated NaN. xmm1 = a, xmm2 = b, xmm0 = c. The model has the same operands.
NAN_CASE = [
    # vfnmadd231sd %xmm2, %xmm1, %xmm0 and vfmadd231sd %xmm2, %xmm1, %xmm0
    "c4e2f1bdc2 1 1f80 16=3ff0000000000000,20=7ff8000000000001,24=4000000000000000",
    "c4e2f1b9c2 1 1f80 16=3ff0000000000000,20=fff8000000000001,24=4000000000000000",
    # vfmsub231sd and vfmadd231sd with the NaN in c
    "c4e2f1bbc2 1 1f80 16=7ff8000000000001,20=3ff0000000000000,24=4000000000000000",
    "c4e2f1b9c2 1 1f80 16=fff8000000000001,20=3ff0000000000000,24=4000000000000000",
]


def tests(files):
    """Groups of tests, each after a line `# source: form`."""
    rnd = Random(20261224)
    groups = defaultdict(list)
    known: dict[bytes, str] = {}
    for f in files:
        for _, code, text in disassemble(f):
            if not re.match(r"^(int3|jmp|j[a-z]+\s|callq?\s+0x)", text) or "*" in text:
                known.setdefault(code, clean(text))
    for code, text in sorted(known.items()):
        groups["code: " + form(text)[2]] += [one(code, text, rnd) for _ in range(4)]
    for i in range(8):
        # Both sizes of the displacement.
        near = rnd.randrange(256).to_bytes(1)
        far = rnd.randrange(-(2**19), 2**19).to_bytes(4, "little", signed=True)
        for n, c in enumerate(CONDS):
            groups[f"any: j{c} rel8"].append(one(bytes([0x70 + n]) + near, "j", rnd))
            groups[f"any: j{c} rel32"].append(
                one(bytes([0x0F, 0x80 + n]) + far, "j", rnd)
            )
        groups["any: jmp rel32"].append(one(b"\xe9" + far, "j", rnd))
        groups["any: jmp rel8"].append(one(b"\xeb" + near, "j", rnd))
        groups["any: call rel32"].append(one(b"\xe8" + far, "callq", rnd))
        for code, text in RAW:
            groups["any: other encodings"].append(one(bytes(code(i)), text(i), rnd))
    forms: dict[str, str] = {}
    for text in list(known.values()) + extra():
        # llvm-mc does not write the long padding forms again.
        if "%cs:" not in text:
            key = (
                "reversed " * text.startswith("{load}") + form(text)[2],
                *re.findall(r"\$\S+", text),
            )
            forms.setdefault(" ".join(key), text)
    texts = []
    for key, text in forms.items():
        if re.match(r"^(cltq|nop|retq|nopw.*)$", text):
            texts += [(key, text)] * 8
        else:
            texts += [(key, reregister(text, rnd)) for _ in range(24)]
    codes = assemble([clean(t) for _, t in texts])
    bad = sorted({k for (k, _), c in zip(texts, codes) if c is None})
    if bad:
        raise SystemExit(f"not assembled: {bad}")
    for (k, t), c in zip(texts, codes):
        c = reversed_form(c) if t.startswith("{load}") else c
        groups["any: " + k] += [one(c, t, rnd) for _ in range(3)]
        # Other modes: round down, up, to zero, and flushing.
        if is_float(t) and rnd.random() < 0.2:
            groups["mode: " + k] += [
                one(c, t, rnd, m) for m in (0x3F80, 0x5F80, 0x7F80, 0x9FC0)
            ]
    print("# fma: a NaN operand that the instruction negates")
    print("\n".join(NAN_CASE))
    for k, lines in groups.items():
        print("#", k)
        print("\n".join(lines))


def pick(count, records):
    """A small archive: `count` records for each form, one for each immediate of a form that has
    one, 24 for a conversion or a rounding, whose cases are rare, one record for each of the other
    modes in every fifth form, and one for each row of the opcode tables that has none yet."""
    groups = []
    for line in Path(records).read_text().splitlines():
        if line.startswith("#"):
            groups.append((line, []))
        elif line:
            groups[-1][1].append(line)
    rnd = Random(1)
    modes, last = 0, None
    rows, rest = set(), {}
    for head, lines in groups:
        if not head.startswith("# mode"):
            for x in lines:
                r = rule(bytes.fromhex(x.split(" ")[0]))
                # Prefer a record that changes something.
                if rest.get(r, " -").endswith(" -"):
                    rest[r] = x
        if head.startswith("# code"):
            # The same forms come again with other registers.
            continue
        if head.startswith("# mode"):
            modes += 1
            if modes % 5 != 1:
                continue
            lines = lines[:4]
        elif not head.startswith("# fma"):
            rnd.shuffle(lines)
            # Prefer records that change something, but do not leave out the faults.
            lines.sort(key=lambda x: x.endswith(" -") and " fault " not in x)
            rare = re.search(r"vround|vcvt", head)
            lines = lines[: 24 if rare else 1 if "$" in head else count]
        if (head := head.split(" $")[0]) != last:
            print(head)
        last = head
        rows |= {rule(bytes.fromhex(x.split(" ")[0])) for x in lines}
        print("\n".join(lines))
    print("# rows of the tables without a record above")
    print("\n".join(x for r, x in rest.items() if r not in rows))


GROUPS = {0x80, 0x81, 0x83, 0xC0, 0xC1, 0xC6, 0xC7, 0xD0, 0xD1, 0xD2, 0xD3}
GROUPS |= {0xF6, 0xF7, 0xFE, 0xFF}


def rule(code):
    """The row of an opcode table that an instruction uses: prefix, map, opcode, W, the extension
    in ModR/M, and whether the operand is a register or memory."""
    if code[0] in (0x66, 0x2E):
        return ("padding",)
    if code[0] in (0xC4, 0xC5):
        long = code[0] == 0xC4
        b = code[2] if long else code[1]
        op, modrm = code[3:5] if long else code[2:4]
        prefix = "vex", code[1] % 32 if long else 1, b % 4
        return (*prefix, f"{op:02x}", b >> 7 if long else 0, "", modrm >= 0xC0)
    i = int(code[0] == 0xF3)
    w = 0
    if code[i] >> 4 == 4:
        w = code[i] >> 3 & 1
        i += 1
    prefix = "f3" * (code[0] == 0xF3) + "0f" * (code[i] == 0x0F)
    i += code[i] == 0x0F
    op = code[i]
    if prefix:
        modrm = op >> 4 != 8
    else:
        modrm = (
            op < 0x40
            and op % 8 < 4
            or op in {0x63, 0x69, 0x6B, *range(0x84, 0x8E), *GROUPS}
        )
    if not modrm:
        return (prefix, 0, 0, f"{op:02x}", w, "", None)
    ext = code[i + 1] >> 3 & 7 if op in GROUPS and not prefix else ""
    return (prefix, 0, 0, f"{op:02x}", w, ext, code[i + 1] >= 0xC0)


def rules(records):
    """Whether the records use every row of the tables that the decoder accepts. The rows come
    from trying all of them."""
    codes = []
    for tail in (bytes(11), bytes([1] + [0] * 10)):
        modrms = [m | e << 3 for m in (0xC1, 0x01) for e in range(8)]
        for op, m in itertools.product(range(256), modrms):
            for pre in (b"", b"\x40", b"\x48"):
                codes += [
                    pre + bytes([op, m]) + tail,
                    pre + bytes([0x0F, op, m]) + tail,
                ]
                codes.append(b"\xf3" + pre + bytes([0x0F, op, m]) + tail)
            for mp, w, v, pp in itertools.product(
                range(1, 4), (0, 0x80), (0x70, 0x78), range(4)
            ):
                if m & 0x38 == 8:
                    codes.append(bytes([0xC4, 0xE0 | mp, w | v | pp, op, m]) + tail)
    codes = sorted(set(codes))
    accepted = {
        rule(c)
        for c, n in zip(codes, decode_all([(0, c) for c in codes]), strict=True)
        if n != "none"
    }
    used = {
        rule(bytes.fromhex(x.split(" ")[0]))
        for x in Path(records).read_text().splitlines()
        if x and x[0] != "#"
    }
    missing = sorted(accepted - used, key=str)
    for r in missing:
        print("not tested:", *r)
    print(f"{len(accepted)} rows of the opcode tables, {len(missing)} without a record")
    if missing:
        raise SystemExit("x86-micro: a row of the tables is not tested")


# The comparison with llvm-objdump. It takes registers, addresses, immediates, targets and flags
# from the text, and the operation of the floating-point instructions. The operations as such are
# compared on the CPU.

FLAGS = {"cf": 80, "zf": 81, "sf": 82, "of": 83, "pf": 84}
ALL = set(FLAGS.values())
READS = {
    "o": "of",
    "b": "cf",
    "ae": "cf",
    "e": "zf",
    "ne": "zf",
    "be": "cf zf",
    "a": "cf zf",
    "s": "sf",
    "ns": "sf",
    "p": "pf",
    "np": "pf",
    "l": "sf of",
    "ge": "sf of",
    "no": "of",
    "le": "zf sf of",
    "g": "zf sf of",
}
FLOAT = [  # the start of the mnemonic, and the operations on numbers that must occur
    ("vadd", {"add"}),
    ("vsub", {"sub"}),
    ("vmul", {"mul"}),
    ("vdiv", {"div"}),
    ("vsqrt", {"sqrt"}),
    ("vmin", {"lt"}),
    ("vmax", {"lt"}),
    ("vucomi", {"lt", "le", "uno"}),
    ("vcmplt", {"lt"}),
    ("vcmpnlt", {"lt"}),
    ("vcmpnle", {"le"}),
    ("vcmple", {"le"}),
    ("vfmadd", {"fma"}),
    ("vfmsub", {"fma", "neg"}),
    ("vfnmadd", {"fma", "neg"}),
    ("vfnmsub", {"fma", "neg"}),
    ("vcvtsi2", {"from"}),
    ("vcvtt", {"to"}),
    ("vcvtss2si", {"to", "rint"}),
    ("vcvtsd2si", {"to", "rint"}),
    ("vcvtss2sd", {"s2d"}),
    ("vcvtsd2ss", {"d2s"}),
    ("vcvtdq2ps", {"from"}),
]
WORDS = {
    "i2d": "from",
    "i2s": "from",
    "d2iX": "to",
    "s2iX": "to",
    "s2d": "s2d",
    "d2s": "d2s",
}
ROUND = {9: "floor", 10: "ceil", 11: "trunc", 4: "rint"}


def expected(off, code, text):
    """What the text says: address, registers read and written, flags read and written, constants,
    next instruction, and operations on numbers. xmm registers are 100 to 115."""
    name, ops, _ = form(text)
    end = off + len(code)
    m = re.match(
        rf"^(j|set|cmov)({'|'.join(sorted(CONDS, key=len, reverse=True))})(l|q)?$",
        name,
    )
    cond = m[2] if m and not name.startswith("jmp") else None
    reads, writes, address, consts, flow = set(), set(), None, [], "next"
    fread = {FLAGS[f] for f in READS[cond].split()} if cond else set()
    fwrite = set()
    star = bool(ops) and ops[0].startswith("*")
    regs = []
    for o in ops:
        o = o.lstrip("*")
        if o.startswith("%cs:"):
            continue
        if m := MEM.match(o):
            disp, b, i, sc = m.groups()
            d = int(disp or "0", 0)
            regs.append(None)
            if b == "rip":
                address = f"@{(end + d) & M64}"
                continue
            parts = []
            if b:
                parts.append(f"r{R64.index(b)}")
                reads.add(R64.index(b))
            if i:
                n, k = R64.index(i), {"1": 0, None: 0, "2": 1, "4": 2, "8": 3}[sc]
                parts.append(f"(shl r{n} {k})" if k else f"r{n}")
                reads.add(n)
            address = parts[0] if len(parts) == 1 else f"(add {parts[0]} {parts[1]})"
            if d or not b:
                address = f"(add {address} {d & M64})" if d else address
        elif o.startswith("$"):
            consts.append(int(o[1:], 0))
        elif o.startswith("%"):
            k, i = KIND[o[1:]]
            regs.append(i + 100 * (k == "xmm"))
        elif m := re.match(r"^0x([0-9a-f]+)", o):
            flow = int(m[1], 16)
    src, dst = regs[:-1], regs[-1:]
    if name.startswith("nop"):
        return None, set(), set(), set(), set(), [], "next", set()
    if re.match(r"^(jmp|call|ret)", name) or (cond and name[0] == "j"):
        if star:
            reads |= {r for r in regs if r is not None}
        if name.startswith(("call", "ret")):
            reads.add(4)
            writes.add(4)
        flow = (
            "goto"
            if star or name.startswith("ret")
            else ("branch " if cond else "jump ") + str(flow)
        )
    elif name.startswith("push"):
        reads |= {4} | {r for r in regs if r is not None}
        writes.add(4)
    elif name.startswith("pop"):
        reads.add(4)
        writes |= {4, *dst}
    elif name == "cltq":
        reads, writes = {0}, {0}
    elif name.startswith("div"):
        reads |= {0, 2} | {r for r in regs if r is not None}
        writes = {0, 2}
        fwrite = ALL
    else:
        only_read = re.match(r"^(cmp|test|bt|vucomi)", name)
        size8 = name.startswith(("set", "movb")) and dst != [None]
        keeps = re.match(
            r"^(mov|lea|lzcnt|tzcnt|set|v(?!fn?m)|sh[lr]x|bzhi|andn|mulx)", name
        ) or (name.startswith("imul") and len(ops) == 3)
        reads |= {r for r in src if r is not None}
        if dst and dst[0] is not None:
            if only_read or not keeps or size8:
                reads.add(dst[0])
            if not only_read:
                writes.add(dst[0])
        if name.startswith("mulx"):
            reads = (reads - {src[-1]} | {2}) if src[0] != src[-1] else reads | {2}
            writes.add(src[-1])
        if re.match(
            r"^(add|adc|sub|sbb|and|or|xor|cmp|test|neg|sh[lr][lq]|sar[lq]|sh[lr]d|imul|"
            r"lzcnt|tzcnt|bzhi|vucomi)",
            name,
        ):
            fwrite = ALL
        elif name.startswith(("inc", "dec")):
            fwrite = ALL - {80}
        elif name.startswith("bt"):
            fwrite = ALL - {81}
        if name.startswith(("adc", "sbb")):
            fread = {80}
        if re.match(r"^sh[lr]d", name) and ops[0] == "%cl":
            # A count of zero keeps the flags.
            fread = ALL
            reads.add(1)
    number = next((set(v) for k, v in FLOAT if name.startswith(k)), set())
    if name.startswith("vround"):
        number = {ROUND[consts[0]]}
    return address, reads, writes, fread, fwrite, consts, flow, number


def found(line):
    """The same from the output of the decoder."""
    size, flow, *body = line.split(";")
    body = [m for m in body if m]
    reads, writes, fread, fwrite, number = (set() for _ in range(5))

    def place(n, regs, flags):
        if n < 16:
            regs.add(n)
        elif n < 80:
            regs.add(100 + (n - 16) // 4)
        elif n < 85:
            flags.add(n)
        elif n < 112:
            raise ValueError(f"register {n}")

    written = set()
    for m in body + [flow]:
        for n in re.findall(r"\br(\d+)\b", m):
            # A value that this instruction wrote is not an operand.
            if int(n) not in written:
                place(int(n), reads, fread)
        kind, *rest = m.split(" ")
        if kind in ("set", "low", "load", "junk"):
            written.add(int(rest[0]))
            place(int(rest[0]), writes, fwrite)
        for w in re.findall(r"\((\w+)", m):
            if w in WORDS:
                number.add(WORDS[w])
            elif w[0] in "ds" and w[1:] in (
                "add",
                "sub",
                "mul",
                "div",
                "sqrt",
                "lt",
                "le",
                "eq",
                "uno",
                "fma",
                "neg",
                "rint",
                "floor",
                "ceil",
                "trunc",
            ):
                number.add(w[1:])
            elif w in ("slts", "sles", "seqs", "suno"):
                number.add(w[1:-1] if w != "suno" else "uno")
    return int(size), flow, body, reads, writes, fread, fwrite, number


def term(text, p):
    """The expression that starts at `p`."""
    depth = 0
    for q in range(p, len(text)):
        depth += (text[q] == "(") - (text[q] == ")")
        if depth == 0 and (q + 1 == len(text) or text[q + 1] in " )"):
            return text[p : q + 1]
    raise ValueError(text)


def compare(off, code, text, line):
    if line == "none":
        return "refused"
    address, reads, writes, fr, fw, consts, flow, number = expected(off, code, text)
    size, gflow, body, greads, gwrites, gfr, gfw, gnumber = found(line)
    name = form(text)[0]
    if size != len(code):
        return f"size {size}"
    if gflow.split(" ")[0] == "branch":
        gflow = " ".join(gflow.split(" ")[:2])
    if (gflow.split(" ")[0] if flow in ("goto", "next") else gflow) != flow:
        return f"next instruction: {gflow}, expected {flow}"
    if greads != reads or gwrites != writes:
        return f"registers: reads {greads} writes {gwrites}, expected {reads} {writes}"
    if gfr != fr or gfw != fw:
        return f"flags: reads {gfr} writes {gfw}, expected {fr} {fw}"
    if number != gnumber:
        return f"operations: {gnumber}, expected {number}"
    text = " ".join(body)
    if address is not None:
        used = [
            term(text, m.end())
            for m in re.finditer(r"(?:load \d+ \d+|store \d+|guard \(eq \(and) ", text)
        ]
        stack = {"r4", "(sub r4 8)"} if name.startswith(("push", "call")) else set()
        ok = {address, f"(add {address} 8)"} | stack
        if name == "leal":
            # Only the low halves of the registers count.
            address = re.sub(r"\br(\d+)", r"(zext:32 r\1)", address)
        if name.startswith("lea"):
            if address not in text:
                return f"address in {text}, expected {address}"
        elif address not in used or not set(used) <= ok:
            return f"addresses {used}, expected {address}"
    if consts and not name.startswith(("v", "sh", "sar", "nop")):
        n = re.findall(r"\b\d+\b", text)
        if not any(str(consts[0] & (2**w - 1)) in n for w in (8, 32, 64)):
            return f"no constant {consts[0]}"
    return None


def decode_all(pairs):
    text = "".join(f"{o:x} {c.hex()}\n" for o, c in pairs)
    r = run(
        "lake",
        "env",
        "lean",
        "--run",
        "tests/isa/X86Micro.lean",
        "decode",
        data=text.encode(),
    )
    lines = r.stdout.decode().splitlines()
    if len(lines) != len(pairs):
        raise SystemExit("the decoder did not answer every line")
    return lines


def coverage(files):
    total = 0
    for f in files:
        ins = disassemble(f)
        if f.endswith(".so"):
            # Every byte of .text is in one instruction.
            for (a, c, _), (b, _, _) in itertools.pairwise(ins):
                if a + len(c) != b:
                    raise SystemExit(f"{f}: gap at {a:x}")
        pad = [x for x in ins if x[2].startswith("int3")]
        ins = [x for x in ins if not x[2].startswith("int3")]
        lines = decode_all([(o, c) for o, c, _ in ins + pad])
        if any(n != "none" for n in lines[len(ins) :]):
            raise SystemExit("int3 was accepted")
        bad = [
            (o, c.hex(), t, e, n)
            for (o, c, t), n in zip(ins, lines)
            if (e := compare(o, c, t, n))
        ]
        for b in bad[:20]:
            print(*b, sep="  ")
        forms = {form(t)[2] for _, _, t in ins}
        print(
            f"{f}: {len(ins)} instructions, {len(forms)} forms, {len(bad)} differ from "
            f"llvm-objdump, {len(pad)} bytes of int3 refused"
        )
        if bad:
            raise SystemExit(1)
        total += len(ins)
        # Planted defects: each instruction must not pass for its neighbor with another text.
        wrong = sum(
            1 for (o, c, t), n in zip(ins, lines[1:]) if not compare(o, c, t, n)
        )
        same = sum(
            1 for (_, c, t), (_, d, u) in itertools.pairwise(ins) if (c, t) == (d, u)
        )
        print(
            f"  with the line of the next instruction instead: {wrong} pass, {same} are equal"
        )
    print(f"x86-micro coverage: {total} instructions agree")


def replay(data, *args):
    r = run(
        "lake",
        "env",
        "lean",
        "-DwarningAsError=true",
        "--run",
        "tests/isa/X86Micro.lean",
        "replay",
        *args,
        data=data,
        ok=False,
    )
    return r.returncode, (r.stdout + r.stderr).decode()


def edit(raw, start, change):
    """The first record of the archive whose code starts with `start`, with a change."""
    lines = raw.decode().splitlines()
    line = next(x for x in lines if x.startswith(start) and "=" in x.split(" ")[7])
    return (change(line) + "\n").encode()


def flip(line, field):
    """Change the lowest bit of the last digit of a field."""
    f = line.split(" ")
    f[field] = f[field][:-1] + f"{int(f[field][-1], 16) ^ 1:x}"
    return " ".join(f)


def archive(binary):
    raw = ARCHIVE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA:
        raise SystemExit("changed archive")
    if binary:
        tests = "".join(
            " ".join(x.split(" ")[:4]) + "\n" if x[:1] != "#" else x + "\n"
            for x in raw.decode().splitlines()
        )
        new = run(str(Path(binary).resolve()), data=tests.encode()).stdout
        a, b = raw.splitlines(), new.splitlines()
        print(
            f"{sum(x == y for x, y in zip(a, b))} of {len(a)} lines are as in the archive"
        )
        code, out = replay(new)
        print(out, end="")
        if code or RECORDS not in out:
            raise SystemExit("x86-micro: the model differs from this CPU")
        return
    code, out = replay(raw, "defects")
    print(out, end="")
    if code or RECORDS not in out:
        raise SystemExit("x86-micro: the model differs from the archive")
    # Planted defects in a record: an output bit, a code byte (vaddsd to vsubsd), and the seed.
    add = "c5f358"
    for name, bad, reason in (
        ("output bit", edit(raw, add, lambda x: flip(x, 7)), " 1 mismatches"),
        ("next address", edit(raw, add, lambda x: flip(x, 5)), " 1 mismatches"),
        ("code byte", edit(raw, add, lambda x: "c5f35c" + x[6:]), " 1 mismatches"),
        ("seed", edit(raw, add, lambda x: flip(x, 1)), "the input state differs"),
    ):
        code, out = replay(bad)
        if code == 0 or reason not in out:
            raise SystemExit(f"x86-micro: a wrong {name} was not found")
        print(f"a wrong {name} is found")
    rules(ARCHIVE)


def main():
    a = sys.argv[1:]
    if a[:1] == ["tests"]:
        tests(a[1:])
    elif a[:1] == ["rules"]:
        rules(a[1])
    elif a[:1] == ["pick"]:
        pick(int(a[1]), a[2])
    elif a[:1] == ["coverage"]:
        coverage(a[1:])
    elif not a or a[0] == "--execute":
        archive(a[1] if a else None)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
