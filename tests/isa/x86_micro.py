"""Test the decoder AsIf/X86/Micro.lean against llvm-objdump and against a CPU.

  x86_micro.py tests FILE...     print tests for x86_micro.c: every instruction in these files, the
                                 same forms with other registers, and the forms of `extra`
  x86_micro.py edges             only the tests at the edges of each operation, part of the above
  x86_micro.py doubles           tests of MULPD, and of MOVSD from memory, without VEX
  x86_micro.py addresses N       8N tests of each form of ADDRESSES
  x86_micro.py hard N RECORDS    N tests for each different instruction of these records, with operands
                                 that are equal or one step from a carry, an overflow or a tie
  x86_micro.py pick N TESTS      N tests for each form, for the archive
  x86_micro.py rules RECORDS     which rows of the opcode tables in the decoder have no record
  x86_micro.py changes RECORDS [MORE]
                                 which changes of the decoder's answers in one place no record sees, or
                                 the records of MORE that see one of them
  x86_micro.py coverage FILE...  compare length, operands, flags and targets with llvm-objdump
  x86_micro.py tails [WIDTH...]  whether the bytes behind an instruction of the built images change
                                 the answer of the decoder. The widths are 64 and 32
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
import tempfile
from collections import defaultdict
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "zen5-micro.vectors"
SHA = "a34753349127b0b1d2e8c55c61d783277e16d334a3fb5ac52f03d8c1f6db4ef6"
# The records in the mode of the theorems, and those in other modes.
RECORDS = "13277 records, 0 mismatches"
MODES = "257 more records in other modes"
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
    if re.match(r"^(push|pop(?!cnt)|call|ret)", name) and 4 not in regs:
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


def show(groups):
    for k, lines in groups.items():
        print("#", k)
        print("\n".join(lines))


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
    show(groups)
    show(edges())


def edges():
    """Tests at the edges of each operation, which random operands seldom reach: every value of the
    flags that a condition reads, sums and differences next to a carry and an overflow with both
    values of CF, results that are zero, shifts by one, and for numbers zeros, infinities, NaNs,
    ties and the limits of the integers. Returns groups like those of `tests`."""
    rnd = Random(20261225)
    cases = []

    def case(
        text, w=64, mem=None, flags=None, code=None, disp=0, at=None, state=(), **values
    ):
        """`text` with {a} to {d} for general registers, {x} to {z} for xmm registers, all with these
        values of `w` bits, and {m} for memory that holds `mem`. A capital letter fixes a register:
        A, B, C and D are rax, rbx, rcx and rdx. The other bits are random. The memory is at `at`,
        with the displacement `disp`, and `state` has more changes, such as `4=20000040`."""

        def fill(v):
            return v & (1 << w) - 1 | rnd.getrandbits(64) >> w << w

        fixed = {"A": 0, "B": 3, "C": 1, "D": 2}
        # rsp needs no edges, and rax has its own encodings.
        free = rnd.sample(range(5, 16), 5)
        lanes = rnd.sample(range(16), 3)
        regs, names = {}, {}
        for n, v in values.items():
            if n in "xyz":
                k = lanes.pop()
                names[n], regs[16 + 4 * k] = f"%xmm{k}", fill(v)
            else:
                k = fixed[n] if n in fixed else free.pop()
                names[n], regs[k] = "%" + CLASSES[f"r{w}"][k], fill(v)
        change = []
        if mem is not None:
            k = free.pop()
            at = at or DATA + 0x40 + 8 * rnd.randrange(32)
            names["m"], regs[k] = f"{disp or ''}(%{R64[k]})", at - disp & M64
            change = [f"@{at:x}={fill(mem):x}"] if at <= DATA + 0x1F8 else []
        regs.update({FLAGS[f]: v for f, v in (flags or {}).items()})
        change = [f"{k}={v:x}" for k, v in sorted(regs.items())] + [*state, *change]
        seed = rnd.getrandbits(64)
        cases.append((text.format(**names), code, f"{seed:x} 1f80 {','.join(change)}"))

    # Conditions: the flags that are read in all ways, and the other flags all 0 and all 1.
    for n, c in enumerate(CONDS):
        used = READS[c].split()
        for bits, rest in itertools.product(
            itertools.product((0, 1), repeat=len(used)), (0, 1)
        ):
            f = dict.fromkeys(FLAGS, rest) | dict(zip(used, bits, strict=True))
            # Not -1 or -2, which jump into this instruction.
            near, far = rnd.randrange(254), rnd.randrange(-(2**19), 2**19)
            case(f"j{c} rel8", flags=f, code=bytes([0x70 + n, near]))
            far = far.to_bytes(4, "little", signed=True)
            case(f"j{c} rel32", flags=f, code=bytes([0x0F, 0x80 + n]) + far)
            case(f"set{c} {{a}}", 8, flags=f, a=rnd.getrandbits(8))
            case(
                f"cmov{c}q {{b}}, {{a}}",
                flags=f,
                a=rnd.getrandbits(64),
                b=rnd.getrandbits(64),
            )

    # Integers: the last sum without a carry or an overflow and the first with it.
    for w, s in ((8, "b"), (32, "l"), (64, "q")):
        top, ones = 1 << w - 1, (1 << w) - 1
        for op in ["add", "adc", "sub", "sbb", "cmp", "and", "or", "xor", "test"]:
            small, big = ["$-3", "$5"], ["$0x12345678", "$-0x12345678"]
            pairs: list[tuple[str | list[str], str]] = [("{b}", "a"), ("{b}", "m")]
            if op != "test":
                pairs += [("{load}{b}", "a"), ("{m}", "a")]
            if op != "test" or w == 8:
                pairs += [(small, "a"), (small, "m")]
            pairs += [(small, "A")] if w == 8 else [(big, "a"), (big, "m"), (big, "A")]
            carries = (0, 1) if op in ("adc", "sbb") else (None,)
            for (src, dst), carry in itertools.product(pairs, carries):
                for k in range(2 if op in ("and", "or", "xor", "test") else 4):
                    b = 0 if op == "or" else rnd.getrandbits(w)
                    if isinstance(src, list):
                        o = rnd.choice(src)
                        b = int(o[1:], 0)
                    else:
                        o = src
                    if op in ("add", "adc"):
                        a = (-b - 1, -b, top - 1 - b, top - b)[k]
                    elif op in ("sub", "sbb", "cmp"):
                        a = (b, b - 1, top + b, top + b - 1)[k]
                    else:
                        a = {"xor": (b, b ^ top), "or": (0, top)}.get(op, (~b, b))[k]
                    v = {} if dst == "m" else {dst: a}
                    if "{b}" in o:
                        v["b"] = b
                    mem = a if dst == "m" else b if o == "{m}" else None
                    flags = None if carry is None else {"cf": carry}
                    load = "{{load}} " * o.startswith("{load}")
                    o = o.removeprefix("{load}")
                    case(f"{load}{op}{s} {o}, {{{dst}}}", w, mem, flags, **v)
        for op, a in itertools.product(
            ("inc", "dec", "neg"), (0, 1, top - 1, top, ones)
        ):
            case(f"{op}{s} {{a}}", w, a=a)
            case(f"{op}{s} {{m}}", w, a)
        if w == 8:
            continue
        # The two highest bits give CF and OF of a shift by one.
        for op, i in itertools.product(("shl", "shr", "sar"), range(4)):
            a = i << w - 2 or 1
            case(f"{op}{s} {{a}}", w, a=a)
            case(f"{op}{s} {{m}}", w, a)
            case(f"{op}{s} ${w - 1}, {{a}}", w, a=a)
            # The same with the count in a byte, which llvm-mc does not choose.
            modrm = {"shl": 0xE3, "shr": 0xEB, "sar": 0xFB}[op]
            code = bytes([0x48] * (w == 64) + [0xC1, modrm, 1])
            case(f"{op}{s} imm8 = 1,r{w}", w, code=code, B=a)
        for op, i, dst in itertools.product(("shld", "shrd"), range(4), "am"):
            if op == "shld":
                a, b = i << w - 2, rnd.getrandbits(w - 1)
            else:
                a, b = i >> 1 << w - 1 | (i == 0), rnd.getrandbits(w - 1) << 1 | i & 1
            v = {"a": a} if dst == "a" else {"mem": a}
            case(f"{op}{s} $1, {{b}}, {{{dst}}}", w, b=b, **v)
            # Of the count only the low 5 or 6 bits count.
            for n in (1, w + 1, *((0, w) if i in (1, 2) else ())):
                n |= rnd.getrandbits(24) << 8
                case(f"{op}{s} %cl, {{b}}, {{{dst}}}", w, b=b, C=n, **v)
        for n, k in ((3, 3), (w - 1, w - 1), (w + 5, 5)):
            case(f"bt{s} {{b}}, {{a}}", w, a=1 << k, b=n)
            case(f"bt{s} {{b}}, {{a}}", w, a=~(1 << k), b=n)
        for op, a in itertools.product(("tzcnt", "lzcnt"), (0, 1, top, ones)):
            case(f"{op}{s} {{b}}, {{a}}", w, a=rnd.getrandbits(w), b=a)
            case(f"{op}{s} {{m}}, {{a}}", w, a, a=rnd.getrandbits(w))
        for n in (0, 1, w - 1, w, w + 1, 255, 256):
            case(f"bzhi{s} {{b}}, {{a}}, {{c}}", w, a=top | 1, b=n, c=0)
        for a, b in ((ones, ones), (5, 5), (0, top)):
            case(f"andn{s} {{b}}, {{a}}, {{c}}", w, a=a, b=b, c=1)
            case(f"mulx{s} {{b}}, {{a}}, {{c}}", w, D=a, b=b, a=1, c=1)
        # Products at both ends of the signed range.
        half = 1 << w - 2
        for a, b in ((half, 2), (half, -2), (-half, 2), (top, -1), (-1, 1), (0, top)):
            case(f"imul{s} {{b}}, {{a}}", w, a=a, b=b)
            case(f"imul{s} {{m}}, {{a}}", w, b, a=a)
            if -3 < b < 3:
                case(f"imul{s} ${b}, {{b}}, {{a}}", w, a=1, b=a)
        for b in (1 << w - 31, -1 << w - 31, (1 << w - 31) - 1):
            case(f"imul{s} $0x40000000, {{b}}, {{a}}", w, a=1, b=b)
        # The largest quotient, a fault, and the quotient 0.
        d = rnd.getrandbits(w) | top
        for hi, lo in ((d - 1, ones), (d, 0), (0, d - 1)):
            case(f"div{s} {{b}}", w, A=lo, D=hi, b=d)
            case(f"div{s} {{m}}", w, d, A=lo, D=hi)

    # Numbers.
    for w, s in ((32, "ss"), (64, "sd")):
        p, e = (24, 8) if w == 32 else (53, 11)
        neg, inf = 1 << w - 1, (2**e - 1) << p - 1
        quiet, signal = inf | 1 << p - 2 | 5, inf | 5

        def num(x, w=w):
            fp, integer = ("<f", "<I") if w == 32 else ("<d", "<Q")
            return struct.unpack(integer, struct.pack(fp, x))[0]

        one, two, half = num(1.0), num(2.0), num(0.5)
        tie = num(2.0**-p)
        after = one + 1
        big = inf - 1
        order = [
            (one, one),
            (one, two),
            (two, one),
            (0, neg),
            (quiet, one),
            (one, quiet),
        ]
        order.append((signal, inf))

        def two_ways(name, x, y, w=w):
            case(f"{name} {{y}}, {{x}}, {{z}}", w, x=x, y=y, z=0)
            case(f"{name} {{m}}, {{x}}, {{z}}", w, y, x=x, z=0)

        sums = [
            *itertools.product((0, neg), repeat=2),
            (one, one | neg),
            (one | neg, one),
        ]
        sums += [(inf, inf), (inf, inf | neg), (inf | neg, inf), (one, one), (big, big)]
        sums += [(one, tie), (after, tie), (one, tie + 1), (1, 1), (1, 1 | neg)]
        products = [
            (0, inf),
            (inf, neg),
            (0, neg),
            (neg, neg),
            (big, big),
            (1, big),
            (1, 1),
        ]
        products += [(3, half), (5, half), (1, half), (after, after), (inf, two | neg)]
        ratios = [(0, 0), (inf, inf), (one, 0), (one, neg), (0, one | neg), (one, inf)]
        ratios += [(3, two), (5, two), (big, 1), (one, num(3.0)), (inf, two)]
        for op, operands in (
            ("add", sums),
            ("sub", sums),
            ("mul", products),
            ("div", ratios),
        ):
            for x, y in operands:
                case(f"v{op}{s} {{y}}, {{x}}, {{z}}", w, x=x, y=y, z=0)
        for op, (x, y) in itertools.product(("min", "max"), [*order, (neg, 0)]):
            two_ways(f"v{op}{s}", x, y)
        for op, (x, y) in itertools.product(("vucomi", "vcomi"), order):
            case(f"{op}{s} {{y}}, {{x}}", w, x=x, y=y)
            case(f"{op}{s} {{m}}, {{x}}", w, y, x=x)
        for k, (x, y) in itertools.product(range(8), order[:6]):
            case(f"vcmp{s} ${k}, {{y}}, {{x}}, {{z}}", w, x=x, y=y, z=0)
        for x in (0, neg, inf, inf | neg, one | neg, 1, two, inf - 1, signal):
            case(f"vsqrt{s} {{y}}, {{x}}, {{z}}", w, x=0, y=x, z=0)
        # a * b + c for the operands {z} (also the target), {x} and {y} in the order of the name.
        d = 2.0 ** (-p // 2 - 2)
        up, down = num(1 + d), num(1 - d)
        fused = [(up, down, one | neg), (0, one, 0), (one, one, one | neg)]
        fused += [(up, down, one), (0, inf, one), (0, inf, quiet), (0, one, neg)]
        fused += [(neg, one, neg), (neg, one, 0), (one, one, one), (inf, one, inf)]
        fused += [
            (inf, one, inf | neg),
            (1, half, 0),
            (1, half, neg),
            (big, two, inf | neg),
        ]
        for sign, op in itertools.product(("", "n"), ("add", "sub")):
            for order3, use in (("231", fused), ("132", fused[:3]), ("213", fused[:3])):
                for t in use:
                    v = dict(zip(order3, t, strict=True))
                    text = f"vf{sign}m{op}{order3}{s} {{y}}, {{x}}, {{z}}"
                    case(text, w, z=v["1"], x=v["2"], y=v["3"])
        for name, k, b in (
            ("cvt", "l", 32),
            ("cvt", "q", 64),
            ("cvtt", "l", 32),
            ("cvtt", "q", 64),
        ):
            end = 2.0 ** (b - 1)
            xs = [
                num(x)
                for x in (0.5, 1.5, 2.5, -0.5, -1.5, -0.0, end, -end, 2 * end, 0.75)
            ]
            # The neighbors of both limits, and halves next to them for binary64 and 32 bits.
            xs += [
                num(end) - 1,
                num(-end) + 1,
                num(-end) - 1,
                inf,
                inf | neg,
                quiet,
                signal,
            ]
            if w > b:
                xs += [num(end - x) for x in (0.5, 0.25, 1.0)]
                xs += [num(-end - x) for x in (0.5, 0.75, 1.0)]
            r = R64 if b == 64 else R32
            for x in xs:
                case(f"v{name}{s}2si {{x}}, %{rnd.choice([r[0], *r[5:]])}", w, x=x)
        for k in (0, 4, 8, 9, 10, 11, 12):
            for x in (0.5, 1.5, 2.5, -0.5, -1.5, -0.0, 0.25, 1.0, 2.0 ** (p - 2) + 0.5):
                case(f"vround{s} ${k}, {{y}}, {{x}}, {{z}}", w, x=0, y=num(x), z=0)
        # Integers halfway between two numbers.
        for b, k in ((32, "l"), (64, "q")):
            xs = [0, 1, -1, 1 << b - 1, (1 << b - 1) - 1]
            for n in (p, p + 1, b - 2) if b > p else ():
                base, u = 1 << n, 1 << n - p
                xs += [base + u, base + 3 * u, -base - u, base + u - 1, base + u + 1]
            for a in xs:
                i = rnd.randrange(16)
                case(f"vcvtsi2{s}{k} {{a}}, %xmm{i}, %xmm{i ^ 5}", b, a=a)
    single = [0, 1 << 63, 1, 0x7FF << 52, 0xFFF << 52, 0x7FF << 52 | 1, 0xFFF8 << 48]
    single += [
        struct.unpack("<Q", struct.pack("<d", x))[0]
        for x in (
            *(2.0**-149, 2.0**-150, 2.0**-150 * (1 + 2.0**-52), -(2.0**-150)),
            *(
                3 * 2.0**-150,
                5 * 2.0**-150,
                2.0**-126 - 2.0**-150,
                2.0**-126 - 2.0**-151,
            ),
            *(2.0**128 - 2.0**103, 2.0**128 - 2.0**103 - 2.0**75, 1 + 2.0**-24),
            *(1 + 3 * 2.0**-24, 1 + 2.0**-24 + 2.0**-52, 1.0, -2.5),
        )
    ]
    for x in single:
        case("vcvtsd2ss {y}, {x}, {z}", x=0, y=x, z=0)
    for x in (0, 1 << 31, 1, 0x7FFFFF, 0x7F800000, 0xFF800000, 0x7F800001, 0xFFC00001):
        case("vcvtss2sd {y}, {x}, {z}", 32, x=0, y=x, z=0)

    # A second list, from changed rules that no record noticed.
    far = 0x12345678
    for text in (
        "leaq {d}({b}), {a}",
        "leaq {d}({b},{c},4), {a}",
        "leaq {d}(,{b},8), {a}",
        "leaq {d}(%rip), {a}",
        "leaq -7({b},{c}), {a}",
    ):
        v = {n: rnd.getrandbits(64) for n in "abc" if f"{{{n}}}" in text}
        for d in (-far, far, -129):
            case(text.replace("{d}", str(d)), **v)
    for s, w in (("l", 32), ("q", 64)):
        for d in (-far, far, -129, -5):
            case(f"mov{s} {{m}}, {{a}}", w, rnd.getrandbits(w), disp=d, a=0)
            case(f"mov{s} {{a}}, {{m}}", w, rnd.getrandbits(w), disp=d, a=5)
        # Immediates with a sign.
        for n in (-far, far):
            case(f"test{s} ${n}, {{A}}", w, A=-1)
            case(f"test{s} ${n}, {{a}}", w, a=-1)
            case(f"test{s} ${n}, {{m}}", w, -1)
        for n in (-3, 100, -far, far):
            case(f"imul{s} ${n}, {{b}}, {{a}}", w, a=1, b=3)
            case(f"imul{s} ${n}, {{m}}, {{a}}", w, 3, a=1)
    for n in (-3, 100, -far, far):
        case(f"pushq ${n}", state=[f"4={DATA + 0x80:x}"])
    # The carry in and the other operand together are 2^w.
    for w, s in ((8, "b"), (32, "l"), (64, "q")):
        ones = (1 << w) - 1
        for op, a in itertools.product(("adc", "sbb"), (0, 5, ones)):
            v = {"flags": {"cf": 1}}
            case(f"{op}{s} {{b}}, {{a}}", w, a=a, b=ones, **v)
            case(f"{op}{s} {{b}}, {{m}}", w, a, b=ones, **v)
            case(f"{op}{s} {{m}}, {{a}}", w, ones, a=a, **v)
            case(f"{op}{s} $-1, {{a}}", w, a=a, **v)
            case(f"{op}{s} $-1, {{m}}", w, a, **v)
    # rsp as the operand of instructions that change it, and memory below it.
    sp = DATA + 0x80
    words = [f"@{sp + k:x}={rnd.getrandbits(46):x}" for k in (-16, -8, 0, 8)]
    for text in (
        *("pushq %rsp", "popq %rsp", "pushq (%rsp)", "pushq -8(%rsp)", "pushq 8(%rsp)"),
        *("callq *%rsp", "callq *(%rsp)", "callq *-8(%rsp)", "callq *8(%rsp)"),
    ):
        case(text, state=[f"4={sp:x}", *words])
    # The last 8 bytes with a page.
    for text in (
        *("vmovddup {m}, {z}", "vunpcklpd {m}, {x}, {z}", "vunpcklps {m}, {x}, {z}"),
        *("vpunpckldq {m}, {x}, {z}", "vxorpd {m}, {x}, {z}"),
        *("vorpd {m}, {x}, {z}", "vandpd {m}, {x}, {z}", "vmovsd {m}, {z}"),
    ):
        v = {n: rnd.getrandbits(64) for n in "xz" if f"{{{n}}}" in text}
        case(text, mem=0, at=DATA + 0x1FF8, **v)
        case(text, mem=0, at=DATA + 0x1FF0, **v)
    for w, s in ((32, "ss"), (64, "sd")):
        p, e = (24, 8) if w == 32 else (53, 11)
        neg, inf = 1 << w - 1, (2**e - 1) << p - 1
        quiet = inf | 1 << p - 2
        one = (2 ** (e - 1) - 1) << p - 1
        half = one - (1 << p - 1)
        nans = [(quiet | 5, quiet | 9), (inf | 5, inf | 9), (quiet | 5, inf | 9)]
        for op in ("add", "sub", "mul", "div", "min", "max"):
            for x, y in [*nans, (quiet | neg | 5, quiet | 9), (inf | 5, quiet | 9)]:
                case(f"v{op}{s} {{y}}, {{x}}, {{z}}", w, x=x, y=y, z=0)
        for k, (x, y) in itertools.product(range(8), [*nans, (neg, 0), (inf, inf)]):
            case(f"vcmp{s} ${k}, {{y}}, {{x}}, {{z}}", w, x=x, y=y, z=0)
        for op, (x, y) in itertools.product(
            ("vucomi", "vcomi"),
            [*nans, (neg, 0), (neg, neg), (inf, inf), (one | neg, one)],
        ):
            case(f"{op}{s} {{y}}, {{x}}", w, x=x, y=y)
            case(f"{op}{s} {{m}}, {{x}}", w, y, x=x)
        # One rounding against two: a product next to 1, to a tie, and to a subnormal number.
        up, down = one + (1 << (p + 1) // 2 - 2), one - (1 << (p + 1) // 2 - 1)
        fused = [
            (up, down, one),
            (up, down, one | neg),
            (up, up, one),
            (up, up, one | neg),
        ]
        fused += [
            (up, down, 0),
            (0, one, neg),
            (0, one, 0),
            (neg, one, neg),
            (neg, one, 0),
        ]
        fused += [(1, half, 0), (one, one, one), (one, one, one | neg), (0, inf, one)]
        fused += [(quiet | 5, quiet | 9, one), (one, quiet | 5, quiet | 9)]
        for sign, op in itertools.product(("", "n"), ("add", "sub")):
            for order3, t in itertools.product(("231", "132", "213"), fused):
                v = dict(zip(order3, t, strict=True))
                text = f"vf{sign}m{op}{order3}{s} {{y}}, {{x}}, {{z}}"
                case(text, w, z=v["1"], x=v["2"], y=v["3"])

    codes = iter(assemble([clean(t) for t, c, _ in cases if c is None]))
    groups = defaultdict(list)
    for text, code, rest in cases:
        if code is None:
            code = next(codes)
            if code is None:
                raise SystemExit(f"not assembled: {text}")
            code = reversed_form(code) if text.startswith("{load}") else code
            text = "reversed " * text.startswith("{load}") + form(text)[2]
        groups["edge: " + text].append(f"{code.hex()} {rest}")
    groups.update(legacy())
    return groups


def legacy():
    """The same for POPCNT and for SSE2 without VEX. The registers are random, one in three times the
    same one twice, and both lanes get the operands, so that a swap of lanes or operands shows."""
    rnd = Random(20261226)
    cases = []

    def case(text, regs, mxcsr=0x1F80, mem=()):
        change = [f"{k}={v:x}" for k, v in sorted(regs.items())]
        change += [f"@{a:x}={v:x}" for a, v in mem]
        cases.append(
            (text, f"{rnd.getrandbits(64):x} {mxcsr:x} {','.join(change) or '-'}")
        )

    # Integers: single bits, all, 2 and 31 bits, and words whose halves have other counts.
    for w, s, names in ((32, "l", R32), (64, "q", R64)):
        ones = (1 << w) - 1
        xs = [0, 1, 1 << w - 1, ones, 1 << 31, 0x7FFFFFFF, 0x80000001, ones ^ 1 << 15]
        xs += [
            0x5555555555555555 & ones,
            0xAAAAAAAAAAAAAAAA & ones,
            0xFF << w - 8,
            0x0F0F0F0F,
        ]
        xs += [rnd.getrandbits(w) for _ in range(8)]
        xs += [
            rnd.getrandbits(w) & rnd.getrandbits(w) & rnd.getrandbits(w)
            for _ in range(4)
        ]
        for x in xs:
            a, b = rnd.randrange(16), rnd.randrange(16)
            full = x | rnd.getrandbits(64) >> w << w
            # rsp is an operand as any other register.
            case(f"popcnt{s} %{names[a]}, %{names[b]}", {a: full})
            p, at = (
                rnd.choice([0, 1, 2, 3, 5, 6, 7, *range(8, 16)]),
                DATA + 0x43 + rnd.randrange(256),
            )
            case(f"popcnt{s} (%{R64[p]}), %{names[b]}", {p: at}, mem=[(at, full)])
        # Only the upper half is not zero, so the count of 32 bits is 0.
        case(
            f"popcnt{s} %{names[9]}, %{names[2]}",
            {9: rnd.getrandbits(32) << 32 | 1 << 40},
        )

    # Numbers: each operation with these pairs in lane 0 and in lane 1.
    neg, inf = 1 << 63, 0x7FF << 52
    unit, two, three = 0x3FF << 52, 1 << 62, 0x4008 << 48
    quiet, signal, big = inf | 1 << 51 | 5, inf | 7, inf - 1
    least, normal = 1, 1 << 52
    pairs = [(0, 0), (0, neg), (neg, 0), (neg, neg), (unit, unit), (unit, unit | neg)]
    pairs += [
        (inf, inf),
        (inf, inf | neg),
        (inf | neg, inf),
        (0, inf),
        (inf, 0),
        (unit, 0),
    ]
    pairs += [
        (unit | neg, 0),
        (big, big),
        (big | neg, big),
        (unit, three),
        (three, two),
        (two, three),
    ]
    pairs += [(least, least), (least, least | neg), (least, two), (normal, normal - 1)]
    pairs += [(normal, two), (3, two), (5, two), (big, least), (unit, 0x3CA << 52)]
    pairs += [(unit + 1, 0x3CA << 52), (unit, (0x3CA << 52) + 1)]
    pairs += [(quiet, unit), (unit, quiet), (quiet | neg, unit), (unit, quiet | neg)]
    pairs += [
        (signal, unit),
        (unit, signal),
        (quiet, signal | neg),
        (signal, quiet),
        (quiet, quiet ^ 9),
    ]
    pairs += [(quiet, inf), (inf, quiet), (0, quiet), (signal | neg, signal)]
    two_operands = ["addpd", "subpd", "divpd", "unpcklpd", "xorpd", "movapd"]
    for name in two_operands:
        order = rnd.sample(pairs, len(pairs))
        for (a0, b0), (a1, b1) in zip(pairs, order, strict=True):
            d, r = rnd.sample(range(16), 2)
            regs = {16 + 4 * d: a0, 17 + 4 * d: a1, 16 + 4 * r: b0, 17 + 4 * r: b1}
            case(f"{name} %xmm{r}, %xmm{d}", regs)
        # Every value of REX.R and REX.B, both registers the same, and random contents.
        for d, r in itertools.product((1, 6, 9, 14), repeat=2):
            case(f"{name} %xmm{r}, %xmm{d}", {})
        for d in (0, 3, 8, 15):
            case(f"{name} %xmm{d}, %xmm{d}", {})
            a, b = rnd.choice(pairs)
            case(f"{name} %xmm{d}, %xmm{d}", {16 + 4 * d: a, 17 + 4 * d: b})
        # Other modes: round down, up, to zero, and flushing.
        if name in ("addpd", "subpd", "divpd"):
            for m in (0x3F80, 0x5F80, 0x7F80, 0x9FC0):
                for _ in range(3):
                    case(
                        f"{name} %xmm{rnd.randrange(16)}, %xmm{rnd.randrange(16)}",
                        {},
                        m,
                    )

    # Integers: exact, halfway between two numbers and next to it, and both ends.
    xs = [
        0,
        1,
        -1,
        5,
        -7,
        1 << 31,
        -1 << 31,
        1 << 32,
        1 << 53,
        (1 << 53) + 1,
        (1 << 53) + 3,
    ]
    xs += [-(1 << 53) - 1, -(1 << 53) - 3, (1 << 54) + 2, (1 << 54) + 6, (1 << 54) + 3]
    xs += [(1 << 62) + 512, (1 << 62) + 511, (1 << 62) + 513, (1 << 63) - 1, -1 << 63]
    xs += [
        (1 << 63) - 512,
        (1 << 63) - 513,
        (1 << 63) - 511,
        (-1 << 63) + 1,
        (1 << 62) + 1536,
    ]
    xs += [rnd.getrandbits(64) for _ in range(16)] + [
        -rnd.getrandbits(40) for _ in range(4)
    ]
    for x in xs:
        a, d = rnd.randrange(16), rnd.randrange(16)
        case(f"cvtsi2sdq %{R64[a]}, %xmm{d}", {a: x & M64})
    for a, d in itertools.product((1, 6, 9, 14), repeat=2):
        case(f"cvtsi2sdq %{R64[a]}, %xmm{d}", {})
    for m in (0x3F80, 0x5F80, 0x7F80):
        case("cvtsi2sdq %rcx, %xmm3", {1: (1 << 53) + 1}, m)
        case("cvtsi2sdq %r9, %xmm12", {9: -(1 << 53) - 3 & M64}, m)

    out = []
    for (text, rest), code in zip(cases, assemble([t for t, _ in cases]), strict=True):
        if code is None:
            raise SystemExit(f"not assembled: {text}")
        kind = "edge" if rest.split(" ")[1] == "1f80" else "mode"
        out.append((f"{kind}: {form(text)[2]}", f"{code.hex()} {rest}"))
    # Loads and stores at any address, at the end of a page and without one, for each addressing mode.
    texts = [t for m in MEMORY for t in (f"movupd {m}, %xmm1", f"movupd %xmm1, {m}")]
    texts += [
        f"popcnt{s} {m}, %{r}" for m in MEMORY for s, r in (("l", "edx"), ("q", "rdx"))
    ]
    texts = [(t, reregister(t, rnd)) for t in texts for _ in range(6)]
    for (key, text), code in zip(texts, assemble([t for _, t in texts]), strict=True):
        out.append((f"edge: {form(key)[2]}", one(code, text, rnd)))
    for at in (
        0xFF0,
        0xFF1,
        0xFF8,
        0xFFC,
        0x1000,
        0x1FF0,
        0x1FF1,
        0x1FFC,
        -4,
        -16,
        0x48,
        0x41,
    ):
        for text in ("movupd (%rsi), %xmm9", "movupd %xmm9, (%rsi)"):
            code = assemble([text])[0]
            line = f"{code.hex()} {rnd.getrandbits(64):x} 1f80 6={DATA + at:x}"
            out.append((f"edge: {form(text)[2]}", line))
    groups = defaultdict(list)
    for head, line in out:
        groups[head].append(line)
    return groups


# Factors of MULPD: each pair of the first numbers, ties with an even and an odd neighbor, also of
# subnormal numbers, both sides of the largest number, and NaNs.
def factors():
    neg, inf, one, two, half = 1 << 63, 0x7FF << 52, 0x3FF << 52, 1 << 62, 0x3FE << 52
    big, normal, tie, tiny = inf - 1, 1 << 52, 0x3FF8 << 48, 0x3CA << 52
    nans = [x | s for x in (inf | 1 << 51 | 5, inf | 7) for s in (0, neg)]
    numbers = [0, neg, 1, 1 | neg, normal, normal - 1, one, one | neg, big, big | neg]
    numbers += [inf, inf | neg]
    pairs = [(a, b) for a in numbers for b in numbers]
    pairs += [(one + k, tie) for k in (1, 3, 5)]
    pairs += [(one + 1, one + 1), (one - 1, one + 1)]
    pairs += [(k, half) for k in (1, 3, 5, 7)] + [(3, half | neg)]
    pairs += [(normal + 1, half), (normal + 3, half), (big, one + 1), (big, two)]
    pairs += [(big, one - 1), (3, tie), (1, tiny)]
    pairs += [(a, b) for a in nans for b in (one, 0, inf, *nans)]
    pairs += [(b, a) for a in nans for b in (one, 0, inf)]
    return numbers + nans, pairs


def doubles():
    """Tests of MULPD between registers and of MOVSD from memory, both without VEX."""
    rnd = Random(20261227)
    cases = []

    def case(text, regs, mxcsr=0x1F80, mem=()):
        change = [f"{k}={v & M64:x}" for k, v in sorted(regs.items())]
        change += [f"@{a:x}={v:x}" for a, v in mem]
        rest = f"{rnd.getrandbits(64):x} {mxcsr:x} {','.join(change) or '-'}"
        cases.append((text, rest))

    numbers, pairs = factors()
    for (a0, b0), (a1, b1) in zip(pairs, rnd.sample(pairs, len(pairs)), strict=True):
        d, r = rnd.sample(range(16), 2)
        regs = {16 + 4 * d: a0, 17 + 4 * d: a1, 16 + 4 * r: b0, 17 + 4 * r: b1}
        case(f"mulpd %xmm{r}, %xmm{d}", regs)
    for d in range(16):
        for a, b in ((d, rnd.randrange(16)), (rnd.randrange(16), d), (d, d)):
            case(f"mulpd %xmm{a}, %xmm{b}", {})
        p, q = rnd.sample(pairs, 2)
        case(f"mulpd %xmm{d}, %xmm{d}", {16 + 4 * d: p[0], 17 + 4 * d: q[1]})
    for d, r in itertools.product((1, 6, 9, 14), repeat=2):
        case(f"mulpd %xmm{r}, %xmm{d}", {})
    for m in (0x3F80, 0x5F80, 0x7F80, 0x9FC0):  # Down, up, to zero, and flushing.
        for _ in range(4):
            case(f"mulpd %xmm{rnd.randrange(16)}, %xmm{rnd.randrange(16)}", {}, m)

    # MOVSD: each target with something in the lanes 1 to 3, each base, numbers of each kind, each
    # distance from a multiple of 8, and the ends of the memory that can be read.
    def full(d):
        return {k + 4 * d: rnd.getrandbits(64) | 1 for k in (17, 18, 19)}

    for i, v in enumerate(numbers + [rnd.getrandbits(64) for _ in range(16)]):
        d, b = i % 16, rnd.choice([0, 1, 2, 3, 5, 6, 7, *range(8, 16)])
        at = DATA + 0x40 + rnd.randrange(0x180)
        disp = 8 if b % 8 in (4, 5) else 0
        text = f"movsd {disp or ''}(%{R64[b]}), %xmm{d}"
        case(text, {b: at - disp, **full(d)}, mem=[(at, v)])
    for b in range(16):
        d, at = rnd.randrange(16), DATA + 8 * rnd.randrange(8, 56)
        case(f"movsd -8(%{R64[b]}), %xmm{d}", {b: at + 8, **full(d)})
    ends = [*range(0x40, 0x48), 0xFF8, 0xFF9, 0xFFC, 0xFFF, 0x1000, 0x1FF0]
    ends += [*range(0x1FF8, 0x2001), 0x2008, -8, -7, -4, -1, 0]
    for at in ends:
        d = rnd.randrange(16)
        case(f"movsd (%rsi), %xmm{d}", {6: DATA + at, **full(d)})
    for at in (0, 8, 1 << 47, 1 << 62, M64 - 7, M64):  # No page, and not canonical.
        case("movsd (%rsi), %xmm9", {6: at})
    for m in (0x3F80, 0x7F80, 0x9FC0):  # A copy does not round or flush.
        case("movsd (%rsi), %xmm9", {6: DATA + 0x48}, m, [(DATA + 0x48, 1)])

    out = []
    for (text, rest), code in zip(cases, assemble([t for t, _ in cases]), strict=True):
        if code is None:
            raise SystemExit(f"not assembled: {text}")
        kind = "edge" if rest.split(" ")[1] == "1f80" else "mode"
        out.append((f"{kind}: {form(text)[2]}", f"{code.hex()} {rest}"))
    texts = [f"movsd {m}, %xmm1" for m in MEMORY for _ in range(8)]
    texts = [(t, reregister(t, rnd)) for t in texts]
    for (key, text), code in zip(texts, assemble([t for _, t in texts]), strict=True):
        out.append((f"edge: {form(key)[2]}", one(code, text, rnd)))
    groups = defaultdict(list)
    for head, line in sorted(out, key=lambda x: x[0]):
        groups[head].append(line)
    return groups


# Forms of the image of the loops and of the filter of SciPy. The operation and the form of the address
# were each in the records, but not together.
ADDRESSES = """
vmulss (%rax,%rcx,4), %xmm1, %xmm2
vmovsd 64(%rax,%rcx,8), %xmm1
movupd 16(%rax,%rcx), %xmm1
vmulsd 8(%rax,%rcx), %xmm1, %xmm2
vsubsd 8(%rax,%rcx), %xmm1, %xmm2
vsubsd 8(%rax), %xmm1, %xmm2
cmpq %rax, 24(%rcx)
vsubsd (%rax,%rcx,8), %xmm1, %xmm2
cmpq $0, (%rax,%rcx,8)
cmpq $-9, (%rax,%rcx,8)
vmulsd (%rax,%rcx), %xmm1, %xmm2
vsubsd (%rax,%rcx), %xmm1, %xmm2
vaddsd (%rax), %xmm1, %xmm2
vmulsd (%rax), %xmm1, %xmm2
vmovss %xmm1, (%rax,%rcx,4)
vmovsd %xmm1, 64(%rax,%rcx,8)
vmovsd %xmm1, 64(%rax,%rcx)
movupd %xmm1, 16(%rax,%rcx)
vmovsd %xmm1, (%rax,%rcx,8)
movupd %xmm1, (%rax,%rcx,8)
"""


def addresses(count):
    """Tests of ADDRESSES: 8 choices of the registers for each, and `count` tests of each choice, half
    of them with operands that are equal, opposite or one step from a carry or a tie."""
    rnd = Random(20261228)
    texts = [(t, reregister(t, rnd)) for t in ADDRESSES.split("\n")[1:-1] * 8]
    groups = defaultdict(list)
    for (key, text), code in zip(texts, assemble([t for _, t in texts]), strict=True):
        for i in range(count):
            line = (sharp if i % 2 else one)(code, text, rnd)
            groups["edge: " + form(key)[2]].append(line)
    return groups


def texts(codes):
    """The text of each instruction."""
    lines = "\n".join(",".join(f"0x{b:02x}" for b in c) for c in codes)
    out = run("llvm-mc", "--disassemble", "-triple=x86_64", data=lines.encode())
    text = [x.strip() for x in out.stdout.decode().splitlines()]
    text = [x for x in text if x and x[0] not in ".#"]
    if len(text) != len(codes):
        raise SystemExit(f"{len(codes)} instructions, {len(text)} lines")
    return text


INTEGER = re.compile(r"^(add|adc|sub|sbb|cmp|and|or|xor|test|imul)([bwlq])$")
ONE = re.compile(r"^(inc|dec|neg|not|shl|shr|sar|rol|ror)([bwlq])$")


def place(code, ops, regs):
    """The address of the memory operand, or None."""
    if not (m := next((m for o in ops if (m := MEM.match(o))), None)):
        return None
    at = int(m[1] or "0", 0)
    if m[2] == "rip":
        return SLOT + len(code) + at
    for r, scale in ((m[2], 1), (m[3], int(m[4] or 1))):
        if r and R64.index(r) not in regs:
            return None
        at += regs[R64.index(r)] * scale if r else 0
    return at & M64


def sharp(code, text, rnd):
    """Like `one`, but the operands are at an edge: for integers equal, opposite, or one step from a
    carry or an overflow, for numbers the same, their neighbor, or of the other sign."""
    code, change = setup(code, text, rnd)
    name, ops, _ = form(text)
    pairs = [x.split("=") for x in change.split(",") if x != "-"]
    regs = {int(k): int(v, 16) for k, v in pairs if k[0] != "@"}
    mem = {int(k[1:], 16): int(v, 16) for k, v in pairs if k[0] == "@"}
    # The displacement of rip is another one now.
    if any("(%rip)" in o for o in ops):
        ops = [f"{at}(%rip)" if (at := ripped(code, o)) else o for o in ops]
    where = place(code, ops, regs)
    inside = where is not None and DATA <= where <= DATA + 0x1F8

    def put(o, v, w):
        """Give the operand this value, if it is free."""
        fill = rnd.getrandbits(64) >> w << w if w < 64 else 0
        v = v & (1 << w) - 1 | fill
        if o in names and names[o] not in regs:
            regs[names[o]] = v
        elif MEM.match(o) and inside:
            mem[where] = v

    names = {f"%{r}": k + 16 * (c == "xmm") for r, (c, k) in KIND.items()}
    names |= {f"%xmm{k}": 16 + 4 * k for k in range(16)}
    if m := INTEGER.match(name):
        w = {"b": 8, "w": 16, "l": 32, "q": 64}[m[2]]
        top = 1 << w - 1
        edges = [0, 1, -1, top, top - 1, rnd.getrandbits(w), rnd.randrange(300)]
        b = int(ops[0][1:], 0) if ops[0][0] == "$" else rnd.choice(edges)
        a = [b, ~b, -b, b + 1, b - 1, top + b, top - b, top - 1 - b, 0, -1, top]
        put(ops[-1], rnd.choice(a), w)
        put(ops[0], b, w)
        if len(ops) == 3:
            put(ops[1], rnd.choice(edges), w)
    elif m := ONE.match(name):
        w = {"b": 8, "w": 16, "l": 32, "q": 64}[m[2]]
        top = 1 << w - 1
        high = rnd.getrandbits(3) << w - 3 | rnd.getrandbits(3)
        put(ops[-1], rnd.choice([0, 1, -1, top, top - 1, high, high]), w)
        if ops[0] == "%cl":
            regs[1] = rnd.choice([0, 1, w - 1, w, w + 1, rnd.getrandbits(8)])
    elif is_float(name) and not name.startswith("vcvt"):
        w = 32 if name.endswith("s") else 64
        p, e = (24, 8) if w == 32 else (53, 11)
        inf, sign = (2**e - 1) << p - 1, 1 << w - 1
        one = (2 ** (e - 1) - 1) << p - 1
        xs = [0, one, one + 1, inf, inf - 1, 1, 1 << p - 1, inf | 1 << p - 2 | 5]
        xs += [one + rnd.randrange(1 << p), rnd.getrandbits(w), rnd.getrandbits(w)]
        x = rnd.choice(xs) | rnd.choice([0, sign])
        for o in [o for o in ops if o[0] != "$"][:3]:
            put(o, rnd.choice([x, x, x ^ sign, x ^ 1, x + 1, rnd.choice(xs)]), w)
    changes = [f"{k}={v & M64:x}" for k, v in sorted(regs.items())]
    changes += [f"@{a:x}={v & M64:x}" for a, v in mem.items()]
    return f"{code.hex()} {rnd.getrandbits(64):x} 1f80 {','.join(changes) or '-'}"


def ripped(code, o):
    """The displacement of the operand `o` from rip in the new code, or None. `setup` puts each
    target into the page of the test."""
    if "(%rip)" not in o:
        return None
    for i in range(len(code) - 3):
        d = int.from_bytes(code[i : i + 4], "little", signed=True)
        if DATA - 4 <= SLOT + len(code) + d < DATA + 0x2000:
            return d
    return None


def hard(count, records):
    """`count` tests for each different instruction of the records, half of them like those of
    `tests`. Of the instructions with rip, which differ in the displacement, each form comes once."""
    rnd = Random(20261226)
    lines = Path(records).read_text().splitlines()
    codes = dict.fromkeys(bytes.fromhex(x.split(" ")[0]) for x in lines if x[0] != "#")
    seen = set()
    for code, text in zip(codes, texts(list(codes)), strict=True):
        if "(%rip)" in text:
            key = re.sub(r"-?\w+\(%rip\)", "(%rip)", text)
            if key in seen:
                continue
            seen.add(key)
        for i in range(count):
            print((sharp if i % 2 else one)(code, text, rnd))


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
        elif not head.startswith(("# fma", "# edge")):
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
    if code[0] in (0x66, 0xF2):
        # SSE2 without VEX. The long NOP has the prefix 66 too.
        i = 1 + (code[1] >> 4 == 4)
        if code[i] == 0x0F and code[i + 1] != 0x1F:
            w = code[1] >> 3 & 1 if i == 2 else 0
            prefix = f"{code[0]:02x}0f"
            return (prefix, 0, 0, f"{code[i + 1]:02x}", w, "", code[i + 2] >= 0xC0)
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
                codes += [
                    bytes([p]) + pre + bytes([0x0F, op, m]) + tail
                    for p in (0xF3, 0x66, 0xF2)
                ]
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
    ("addpd", {"add"}),
    ("subpd", {"sub"}),
    ("divpd", {"div"}),
    ("cvtsi2sd", {"from"}),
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
    elif name.startswith("popq"):
        reads.add(4)
        writes |= {4, *dst}
    elif name == "cltq":
        reads, writes = {0}, {0}
    elif re.match(r"^(mov[au]|unpckl|xor|add|sub|div)pd$|^cvtsi2sd", name):
        # SSE2 without VEX: no flags. The model writes only the lanes that change.
        reads |= {r for r in src if r is not None}
        writes = {r for r in dst if r is not None}
        if dst == [None] or re.match(r"^(xor|add|sub|div)", name):
            reads |= writes
    elif name.startswith("div"):
        reads |= {0, 2} | {r for r in regs if r is not None}
        writes = {0, 2}
        fwrite = ALL
    else:
        only_read = re.match(r"^(cmp|test|bt|vucomi)", name)
        size8 = name.startswith(("set", "movb")) and dst != [None]
        keeps = re.match(
            r"^(mov|lea|lzcnt|tzcnt|popcnt|set|v(?!fn?m)|sh[lr]x|bzhi|andn|mulx)", name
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
            r"lzcnt|tzcnt|popcnt|bzhi|vucomi)",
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


def tails(widths):
    """Whether the decoder reads bytes behind an instruction, for each instruction of the images of
    these widths. The places and sizes are those of tools/image64.py, and the library must be the
    one of the Lean file."""
    sys.path.insert(0, str(HERE.parents[1] / "tools"))
    import image64

    for width in widths:
        target = image64.Target("x86", width)
        image = image64.Image(target, target.directory / target.library)
        image64.compare_lean(image, image64.ROOT / target.lean)
        lines = []
        for body in image64.disassemble(image)[0].values():
            for at, code, *_ in body:
                size = len(code) // 2
                window = image.bytes(at, 16)
                if window[:size] != bytes.fromhex(code):
                    raise SystemExit(f"{target}: other bytes at {at:#x}")
                lines.append(f"{at:x} {size} {window.hex()}\n")
        # Every byte of each function is in one instruction.
        if sum(int(x.split(" ")[1]) for x in lines) != sum(
            size for _, size in image.functions.values()
        ):
            raise SystemExit(f"{target}: the instructions do not cover the functions")
        r = run(
            *("lake", "env", "lean", "-DwarningAsError=true", "--run"),
            *("tests/isa/X86Micro.lean", "tails"),
            data="".join(lines).encode(),
            ok=False,
        )
        print(f"{target}, SHA-256 {hashlib.sha256(image.data).hexdigest()}:")
        print((r.stdout + r.stderr).decode(), end="")
        if r.returncode:
            raise SystemExit("x86-micro: tails")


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


# The changes of ArmMicro.lean for the records of this CPU.
CHANGES = """
/-- How `i` in place of the decoded instruction `k` differs from the CPU. The memory counts only for
a store. The decoder has no part in it, so nothing is refused. -/
def Record.kind (r : Record) (k i : Insn) : Option Outcome :=
  match i.exec (r.env (negated k.body)) r.start, r.fault with
  | none, true => none
  | none, false | some _, true => some .stop
  | some t, false =>
    if t.pc.toNat != r.rip || (List.range 85).any (fun k => t.reg k != (r.outRegs[k]!).toBitVec) ||
      k.body.any (fun | .store .. => true | _ => false) &&
        (List.range 512).any (fun a => t.mem (dataBase + a) != (r.outMem[a]!).toBitVec)
    then some .result else none

def Record.notices (r : Record) (k i : Insn) : Bool := (r.kind k i).isSome

/-- Three changes of a right instruction, and how each has to differ if the CPU had no fault. -/
def controls (k : Insn) : List (Insn × Option Outcome) :=
  [(k, none), ({ k with body := .guard (.const 0) :: k.body }, some .stop),
   ({ k with flow := .jump 0 }, some .result)]

def main : IO Unit := do
  let i ← IO.getStdin
  let mut left : Std.HashMap String (List Nat × Insn) := {}
  -- First each record that notices something new, then a greedy choice among them.
  let mut rest := left
  -- The changes that a record notices, but so far only because one side stops.
  let mut stops : Std.HashMap String (List Nat) := {}
  let mut found : Std.HashMap String (Array (String × List Nat)) := {}
  let mut total := 0
  let mut count := 0
  let mut more := false
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    if l.startsWith "# MORE" then
      more := true
      rest := left
    if l.startsWith "#" then continue
    let r ← IO.ofExcept (parse l.trimAscii.toString)
    unless mode (BitVec.ofNat 64 r.ctl) do continue
    let some k := decode (window r.code) (slot - codeBase)
      | throw <| IO.userError s!"refused: {l}"
    if r.notices k k then throw <| IO.userError s!"different without a change: {l}"
    if !r.fault then
      for (i, w) in controls k do
        if r.kind k i != w then throw <| IO.userError s!"a control is not told apart: {l}"
    let key := ArmMicro.shape 16 80 k
    if more && (rest[key]?.all (·.1.isEmpty)) then continue
    let n := ArmMicro.near k
    if more then
      let (a, i) := rest[key]!
      let new := a.filter fun j => r.notices k n[j]!.2
      unless new.isEmpty do
        rest := rest.insert key (a.filter (!new.contains ·), i)
        let hit := (left[key]!).1.filter fun j => r.notices k n[j]!.2
        found := found.insert key ((found.getD key #[]).push (l, hit))
    else
      count := count + 1
      let (a, k) := left.getD key (List.range n.size, k)
      unless left.contains key do total := total + n.size
      let now := a.map fun j => (j, r.kind k n[j]!.2)
      let old := (stops.getD key []).filter fun j => r.kind k n[j]!.2 != some .result
      stops := stops.insert key (old ++ (now.filter (·.2 == some .stop)).map (·.1))
      left := left.insert key ((now.filter (·.2 == none)).map (·.1), k)
  let open_ (left : Std.HashMap String (List Nat × Insn)) :=
    left.fold (fun n _ (l, _) => n + l.length) 0
  let say := if more then IO.eprintln else IO.println
  unless more do
    for (key, l, k) in left.toList.mergeSort (·.1 ≤ ·.1) do
      for j in l do IO.println s!"{key} | {(ArmMicro.near k)[j]!.1}"
  say s!"{count} records, {left.size} shapes, {total} changes, {open_ left} not noticed"
  let only := stops.fold (fun n _ l => n + l.length) 0
  say s!"{only} noticed only because the model stops or goes on, and no result shows them"
  let mut kept := 0
  for (key, list) in found.toList.mergeSort (·.1 ≤ ·.1) do
    let mut go := true
    while go do
      let now := (left[key]!).1
      let (line, hit) := list.foldl (fun (a, h) (b, hit) =>
        let m := hit.filter now.contains
        if m.length > h.length then (b, m) else (a, h)) ("", [])
      if hit.isEmpty then go := false
      else
        IO.print line
        kept := kept + 1
        left := left.insert key (now.filter (!hit.contains ·), (left[key]!).2)
  if more then IO.eprintln s!"{kept} more records, {open_ left} not noticed"
"""


def changes(records, more=None):
    """Change the decoder's answers in one place at a time, and print what no record notices. With
    `more` print the records of this file that notice one of them, as few as a greedy choice needs."""
    replay, arm = ((HERE / f"{n}Micro.lean").read_text() for n in ("X86", "Arm"))
    replay = replay[: replay.index("/-! ## Encodings that the kernel checks")]
    near = arm[
        arm.index("/-! Changes of an instruction in one place") : arm.index(
            "/-- A test with the result of the CPU"
        )
    ]
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "Changes.lean"
        program.write_text(
            replay + "namespace ArmMicro\n\n" + near + "end ArmMicro\n" + CHANGES
        )
        data = Path(records).read_bytes()
        if more:
            data += b"# MORE\n" + Path(more).read_bytes()
        r = run("lake", "env", "lean", "--run", str(program), data=data, ok=False)
    print(r.stdout.decode(), end="")
    print(r.stderr.decode(), end="", file=sys.stderr)
    if r.returncode:
        raise SystemExit(1)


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
        if code or RECORDS not in out or MODES not in out:
            raise SystemExit("x86-micro: the model differs from this CPU")
        return
    code, out = replay(raw, "defects")
    print(out, end="")
    if code or RECORDS not in out or MODES not in out:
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
    elif a[:1] == ["edges"]:
        show(edges())
    elif a[:1] == ["doubles"]:
        show(doubles())
    elif a[:1] == ["addresses"]:
        show(addresses(int(a[1])))
    elif a[:1] == ["rules"]:
        rules(a[1])
    elif a[:1] == ["pick"]:
        pick(int(a[1]), a[2])
    elif a[:1] == ["tails"]:
        tails([int(x) for x in a[1:]] or [64, 32])
    elif a[:1] == ["hard"]:
        hard(int(a[1]), a[2])
    elif a[:1] == ["changes"]:
        changes(*a[1:])
    elif a[:1] == ["coverage"]:
        coverage(a[1:])
    elif not a or a[0] == "--execute":
        archive(a[1] if a else None)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
