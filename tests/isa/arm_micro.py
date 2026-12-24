"""Tests for AsIf/AArch64/Micro.lean. docs/arm-micro.md describes them.

  arm_micro.py forms [-n COUNT] [-s SEED]        tests of every encoding class, with random fields
  arm_micro.py words [-n COUNT] [-s SEED] DIS... tests of every different word in a disassembly
  arm_micro.py vectors [-n COUNT] [-s SEED] DIS  `forms`, and 4 tests of each form in a disassembly
  arm_micro.py near [-n COUNT] [-s SEED]         tests of words near and far from these classes
  arm_micro.py modes [-n COUNT] [-s SEED]        floating-point tests in modes that `mode` refuses
  arm_micro.py list DIS                          the lines `offset word` for `ArmMicro.lean sets`
  arm_micro.py compare DIS SETS                  registers, numbers and targets against the text
  arm_micro.py classes FILE                      the number of vectors of each class
  arm_micro.py plant [-j JOBS] FILE              the vectors must find every planted defect
  arm_micro.py rule NAME                         the decoder with a wrong rule, and its checker

A DIS file is the output of `llvm-objdump -d`. The first five write the input of arm_micro.c. The
encodings in FORMS are from the diagrams in the manual, not from the Lean file."""

import argparse
import concurrent.futures
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

M64 = 2**64 - 1
CODE = 0x200000000000
DATA = (
    0x210000000000 + 0x4000 - 512
)  # The first byte of the test memory, 512 bytes long.

# name, encoding with a letter or `x` for a free bit
FORMS = """
adr/adrp         xxx10000 xxxxxxxx xxxxxxxx xxxxxxxx
add/sub imm      xxx10001 0xxxxxxx xxxxxxxx xxxxxxxx
logical imm      xxx10010 0xxxxxxx xxxxxxxx xxxxxxxx
move wide        xxx10010 1xxxxxxx xxxxxxxx xxxxxxxx
bitfield         xxx10011 0xxxxxxx xxxxxxxx xxxxxxxx
extr             x0010011 1x0xxxxx xxxxxxxx xxxxxxxx
b/bl             x00101xx xxxxxxxx xxxxxxxx xxxxxxxx
b.cond           01010100 xxxxxxxx xxxxxxxx xxx0xxxx
cbz/cbnz         x011010x xxxxxxxx xxxxxxxx xxxxxxxx
tbz/tbnz         x011011x xxxxxxxx xxxxxxxx xxxxxxxx
br/blr/ret       11010110 0xx11111 000000xx xxx00000
nop              11010101 00000011 00100000 00011111
ldr literal      xx011x00 xxxxxxxx xxxxxxxx xxxxxxxx
ldp/stp          xx101x0x xxxxxxxx xxxxxxxx xxxxxxxx
ldr/str imm      xx111x01 xxxxxxxx xxxxxxxx xxxxxxxx
ldur/post/pre    xx111x00 xx0xxxxx xxxxxxxx xxxxxxxx
blr              11010110 00111111 000000xx xxx00000
ldr/str reg      xx111x00 xx1xxxxx xxxx10xx xxxxxxxx
logical reg      xxx01010 xxxxxxxx xxxxxxxx xxxxxxxx
add/sub reg      xxx01011 xx0xxxxx xxxxxxxx xxxxxxxx
add/sub ext      xxx01011 001xxxxx xxxxxxxx xxxxxxxx
adc/sbc          xxx11010 000xxxxx 000000xx xxxxxxxx
ccmp/ccmn        xx111010 010xxxxx xxxxx0xx xxx0xxxx
csel             xx011010 100xxxxx xxxx0xxx xxxxxxxx
rbit/clz         x1011010 11000000 000xxxxx xxxxxxxx
div/shift reg    x0011010 110xxxxx 00xxxxxx xxxxxxxx
madd/mulh        x0011011 xxxxxxxx xxxxxxxx xxxxxxxx
fmadd            00011111 0xxxxxxx xxxxxxxx xxxxxxxx
fp 2 source      00011110 0x1xxxxx xxxx10xx xxxxxxxx
fnmul            00011110 0x1xxxxx 100010xx xxxxxxxx
fp 1 source      00011110 0x10xxxx x10000xx xxxxxxxx
fcmp             00011110 0x1xxxxx 001000xx xxxxx000
fccmp            00011110 0x1xxxxx xxxx01xx xxxxxxxx
fcsel            00011110 0x1xxxxx xxxx11xx xxxxxxxx
fmov imm         00011110 0x1xxxxx xxx10000 000xxxxx
fcvt[npmz]s      x0011110 0x1xx000 000000xx xxxxxxxx
fp int           x0011110 0x1xxxxx 000000xx xxxxxxxx
fp fixed         x0011110 0x00001x xxxxxxxx xxxxxxxx
fabd             01111110 1x1xxxxx 110101xx xxxxxxxx
logical vector   0xx01110 xx1xxxxx 000111xx xxxxxxxx
fneg vector      01101110 11100000 111110xx xxxxxxxx
movi             0xx01111 00000xxx xxxx01xx xxxxxxxx
"""


def forms():
    for line in FORMS.strip().splitlines():
        name, bits = line[:17].strip(), line[17:].replace(" ", "")
        assert len(bits) == 32, name
        yield (
            name,
            int(bits.replace("x", "0"), 2),
            int(bits.replace("1", "0").replace("x", "1"), 2),
        )


def b64(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def b32(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def d64(n):
    return struct.unpack("<d", struct.pack("<Q", n))[0]


def d32(n):
    return struct.unpack("<f", struct.pack("<I", n))[0]


# Bit patterns that matter for binary64 and binary32: zeros, subnormal numbers, limits, halves,
# neighbours of 1 and of the integer limits, infinities, and quiet and signaling NaNs.
EDGE64 = [
    0,
    1,
    2,
    0xFFFFFFFFFFFFF,
    0x10000000000000,
    0x10000000000001,
    0x3FE0000000000000,
    0x3FDFFFFFFFFFFFFF,
    0x3FE0000000000001,
    0x3FEFFFFFFFFFFFFF,
    0x3FF0000000000000,
    0x3FF0000000000001,
    0x3FF8000000000000,
    0x4000000000000000,
    0x4004000000000000,
    0x4330000000000000,
    0x432FFFFFFFFFFFFF,
    0x4340000000000000,
    0x41DFFFFFFFC00000,
    0x41E0000000000000,
    0x41DFFFFFFFFFFFFF,
    0x41EFFFFFFFE00000,
    0x43DFFFFFFFFFFFFF,
    0x43E0000000000000,
    0x43E0000000000001,
    0x43F0000000000000,
    0x47EFFFFFE0000000,
    0x47EFFFFFEFFFFFFF,
    0x47EFFFFFF0000000,
    0x36A0000000000000,
    0x3690000000000000,
    0x380FFFFFFFFFFFFF,
    0x3810000000000000,
    0x7FEFFFFFFFFFFFFF,
    0x7FF0000000000000,
    0x7FF0000000000001,
    0x7FF7FFFFFFFFFFFF,
    0x7FF8000000000000,
    0x7FF8000000000123,
    0x7FFC123456789ABC,
    0x7FF4123456789ABC,
]
EDGE32 = [
    0,
    1,
    2,
    0x7FFFFF,
    0x800000,
    0x800001,
    0x3F000000,
    0x3EFFFFFF,
    0x3F000001,
    0x3F7FFFFF,
    0x3F800000,
    0x3F800001,
    0x3FC00000,
    0x40000000,
    0x40200000,
    0x4B000000,
    0x4AFFFFFF,
    0x4B800000,
    0x4EFFFFFF,
    0x4F000000,
    0x4F7FFFFF,
    0x4F800000,
    0x5EFFFFFF,
    0x5F000000,
    0x5F800000,
    0x7F7FFFFF,
    0x7F800000,
    0x7F800001,
    0x7FBFFFFF,
    0x7FC00000,
    0x7FC00123,
    0x7FE12345,
    0x7FA12345,
]
EDGE64 += [n | 1 << 63 for n in EDGE64]
EDGE32 += [n | 1 << 31 for n in EDGE32]
WORDS = [
    0,
    1,
    2,
    3,
    7,
    31,
    32,
    33,
    63,
    64,
    65,
    0xFF,
    0x80,
    0xFFFF,
    0x8000,
    0x7FFFFFFF,
    0x80000000,
    0x80000001,
    0xFFFFFFFF,
    0xFFFFFFFE,
    0x100000000,
    0x100000001,
    0x1FFFFFFFF,
    0x7FFFFFFFFFFFFFFF,
    0x8000000000000000,
    0x8000000000000001,
    M64,
    M64 - 1,
    M64 - 31,
    M64 - 63,
    0xFFFFFFFF00000000,
    0xFFFFFFFF80000000,
    0xFFFFFFFF7FFFFFFF,
    0x5555555555555555,
    0xAAAAAAAAAAAAAAAA,
    0x123456789ABCDEF0,
]


def tables(rng):
    """The two lines with the values for registers that a test does not set."""
    f = EDGE64[::2] + [n | rng.getrandbits(32) << 32 for n in EDGE32[::2]]
    f += [float64(rng) for _ in range(20)] + [float32(rng) for _ in range(20)]
    return [
        "G " + " ".join(f"{n:x}" for n in WORDS),
        "F " + " ".join(f"{n:x}" for n in f),
    ]


def float64(rng):
    return (
        rng.getrandbits(1) << 63
        | rng.randint(1023 - 30, 1023 + 30) << 52
        | rng.getrandbits(52)
    )


def float32(rng):
    """The high half of the register is not part of the number."""
    n = (
        rng.getrandbits(1) << 31
        | rng.randint(127 - 12, 127 + 12) << 23
        | rng.getrandbits(23)
    )
    return n | rng.choice([0, rng.getrandbits(32)]) << 32


def operands(rng, double):
    """Three operands of a floating-point instruction, by a strategy that finds hard roundings."""
    p, bits, bias = (52, 64, 1023) if double else (23, 32, 127)
    top = 2 * bias
    edge = EDGE64 if double else EDGE32
    to = b64 if double else b32
    val = d64 if double else d32
    ulp = lambda n, k: max(0, min((1 << bits) - 1, n + k))

    def pack(e, sign=None, m=None):
        s = rng.getrandbits(1) if sign is None else sign
        return (
            s << bits - 1
            | max(0, min(top, e)) << p
            | (rng.getrandbits(p) if m is None else m)
        )

    def one():
        k = rng.random()
        if k < 0.45:
            return rng.choice(edge)
        return (
            rng.getrandbits(bits)
            if k < 0.6
            else pack(rng.randint(bias - 20, bias + 20))
        )

    kind = rng.randrange(8)
    n, m, a = one(), one(), one()
    if kind == 1:  # nearly equal, for cancellation and comparison
        m = ulp(n, rng.randint(-2, 2)) ^ rng.getrandbits(1) << bits - 1
        a = ulp(m, rng.randint(-2, 2))
    elif kind == 2:  # an operand near half a unit of the other one
        e = rng.randint(p + 5, top)
        n = pack(e, m=rng.choice([None, 0, 1, (1 << p) - 1]))
        m = pack(e - p - rng.randint(0, 2), m=rng.choice([0, 0, 1, (1 << p) - 1, None]))
    elif kind == 3:  # a product near the addend, or near half a unit of it
        n, m = pack(bias + rng.randint(-9, 9)), pack(bias + rng.randint(-9, 9))
        r = to(val(n) * val(m))
        a = ulp(r, rng.randint(-1, 1)) ^ rng.getrandbits(1) << bits - 1
        if rng.random() < 0.5:
            a = ulp(a, rng.choice([-1, 1]) * (rng.choice([p, p + 1, p + 2]) << p))
    elif kind == 4:  # a small product or quotient
        e = rng.randint(1, top - 1)
        n, m = pack(e), pack(bias - e + rng.randint(-p - 2, 2))
        if rng.random() < 0.5:
            n, m = pack(rng.randint(0, 2 * p)), pack(bias + rng.randint(0, 2 * p))
        a = pack(rng.randint(0, 2))
    elif kind == 5:  # near an integer or a limit of the integers
        k = rng.choice([0, 1, 2, 5, p - 1, p, p + 1, 31, 32, 63, 64])
        f = 2.0**k + rng.choice([0, 0.25, 0.5, 0.75, 1, -0.25, -0.5, -1, 1.5, 2.5])
        n = ulp(to(f), rng.randint(-1, 1)) | rng.getrandbits(1) << bits - 1
    elif kind == 6 and double:  # near the middle of two binary32 numbers
        f = b64(d32(rng.getrandbits(31) % 0x7F7FFFFF))
        n = ulp(f, (1 << 28) + rng.randint(-1, 1)) | rng.getrandbits(1) << 63
        if rng.random() < 0.4:
            n = pack(1023 - rng.randint(120, 152), m=rng.choice([None, 0, 1, 1 << 51]))
    elif kind == 7:  # one register for two operands
        m = n
    if not double:
        n, m, a = (x | rng.choice([0, rng.getrandbits(32)]) << 32 for x in (n, m, a))
    return n, m, a


def signed(n, bits):
    return n - (1 << bits) if n >> bits - 1 else n


def address(rng, w):
    """Registers that put the access of a load or a store into the test memory, or near its end."""
    rn, rm, v = w >> 5 & 31, w >> 16 & 31, w >> 26 & 1
    size, span = w >> 30, 16
    if w >> 27 & 3 == 3 and w >> 24 & 1 == 0 and w >> 28 & 3 == 1:
        return {}  # a literal
    index = {}
    if w >> 28 & 3 == 2:  # a pair
        b = 4 << size if v else 4 << (size >> 1)
        offset, span = signed(w >> 15 & 127, 7) * b, 2 * b
        if w >> 23 & 3 == 1:
            offset = 0
    else:
        scale = 4 if v and w >> 23 & 1 else size
        span = 1 << scale
        if w >> 24 & 1:
            offset = (w >> 10 & 0xFFF) << scale
        elif w >> 21 & 1:
            i = rng.choice(
                [rng.getrandbits(64), rng.randint(0, 40), M64 - rng.randint(0, 40)]
            )
            if rm == 31:
                i = 0
            option, s = w >> 13 & 7, scale if w >> 12 & 1 else 0
            low = i & 0xFFFFFFFF
            ext = low if option == 2 else signed(low, 32) if option == 6 else i
            offset = ext << s
            if rm != 31 and rm != rn:
                index = {rm: i}
        else:
            offset = 0 if w >> 10 & 3 == 1 else signed(w >> 12 & 0x1FF, 9)
    where = rng.randrange(0, 512 - span + 1)
    k = rng.random()
    if k < 0.7:
        where = where // 16 * 16
    elif k < 0.75:
        where = 512 - rng.randrange(0, span)  # a fault at the end
    base = DATA + where - offset
    if rn == 31 and rng.random() < 0.9:
        base = base // 16 * 16
        if not DATA <= base + offset < DATA + 512:
            base += 16
    return {**index, rn: base & M64}


def test(rng, off, w, modes=(0,)):
    """One line for the instruction `w`."""
    sets = {}
    rn, ra, rm = w >> 5 & 31, w >> 10 & 31, w >> 16 & 31
    group = w >> 25 & 15
    if group & 5 == 4:
        sets = address(rng, w)
    elif group & 7 == 7:
        n, m, a = operands(rng, bool(w >> 22 & 1))
        sets = {32 + 2 * ra: a, 32 + 2 * rm: m, 32 + 2 * rn: n}
        if rng.random() < 0.5:
            i = rng.choice(
                [
                    rng.getrandbits(64),
                    rng.getrandbits(rng.randint(1, 64)),
                    (1 << rng.randint(0, 63)) + rng.randint(-1, 1),
                    (1 << 53 | rng.getrandbits(52)) << rng.randint(0, 10) | 1,
                ]
            )
            sets[rn] = i & M64
    elif rng.random() < 0.35:  # two integers that are close, also as 32-bit numbers
        a = rng.choice([rng.getrandbits(64), rng.getrandbits(32), rng.choice(WORDS)])
        b = a + rng.randint(-1, 1) + rng.choice([0, 0, rng.getrandbits(32) << 32])
        sets = {rn: a, rm: b & M64}
    elif rng.random() < 0.3:
        sets = {rn: rng.getrandbits(64), rm: rng.getrandbits(64)}
    if group & 14 == 10 and w >> 25 & 127 == 0b1101011:  # a branch to a register
        sets[rn] = (
            CODE + rng.randrange(0, 1 << 20)
            if rng.random() < 0.8
            else rng.getrandbits(47)
        )
    line = f"T {off:x} {w:08x} {rng.getrandbits(32):x} {rng.choice(modes):x} {rng.getrandbits(4):x}"
    return line + "".join(f" {r}={v:x}" for r, v in sorted(sets.items()))


def relative(w):
    """Whether the result depends on the place of the instruction."""
    return (
        w >> 24 & 0x1F == 0x10
        or w >> 26 & 31 == 5
        or w >> 25 & 63 in (0x1A, 0x1B)
        or w >> 24 == 0x54
        or w >> 24 & 0x3B == 0x18
        or w & 0xFFFFFC1F == 0xD63F0000
    )


def loops(w):
    """Whether this is a direct branch to itself, which never traps. A call that no linker has
    resolved looks like this."""
    if w >> 26 & 31 == 5:
        return w & 0x3FFFFFF == 0
    if w >> 25 & 63 == 0x1B:
        return w >> 5 & 0x3FFF == 0
    return (w >> 25 & 63 == 0x1A or w >> 24 == 0x54) and w >> 5 & 0x7FFFF == 0


# FPCR.DN and FPCR.AHP are free in the model.
FREE = (0, 0, 0, 0, 0, 1 << 25, 1 << 25, 1 << 26, 3 << 25)


def disassembly(path):
    """(offset, word, mnemonic, operands) of each instruction."""
    out = []
    for line in Path(path).read_text().splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)\s*(.*)$", line)
        if m:
            text = re.split(r"\s;|//", m[4])[0].strip()
            out.append((int(m[1], 16), int(m[2], 16), m[3], text))
    if not out:
        sys.exit(f"{path}: no instructions")
    return out


def write_forms(rng, count):
    for name, value, free in forms():
        n = 1 if free == 0 else count
        words = set()
        for _ in range(n):
            w = value | rng.getrandbits(32) & free
            if rng.random() < 0.5:  # The same register twice, or 30 or 31.
                r = rng.choice([31, 30, w & 31, w >> 5 & 31])
                for shift in rng.sample([0, 5, 10, 16], 2):
                    w = value | ((w & ~(31 << shift)) | r << shift) & free
            if not loops(w):
                words.add(w)
        for w in sorted(words):
            off = rng.randrange(1 << 18) * 4 if relative(w) else 0
            print(test(rng, off, w, FREE))


def write_vectors(rng, count, path):
    """The tests of tests/isa/apple-micro.vectors."""
    write_forms(rng, count)
    seen = {}
    for off, w, mn, ops in disassembly(path):
        if mn != "brk" and not loops(w):
            seen.setdefault(
                (mn, re.sub(r"0x[0-9a-f]+( <.*>)?|\d+", "0", ops)), (off, w)
            )
    for off, w in seen.values():
        for _ in range(4):
            print(test(rng, off if relative(w) else 0, w, FREE))


def write_words(rng, count, paths):
    words = {}
    for path in paths:
        for off, w, *_ in disassembly(path):
            if not loops(w):
                words[(off if relative(w) else 0, w)] = None
    for off, w in sorted(words, key=lambda x: (x[1], x[0])):
        for _ in range(count):
            print(test(rng, off, w, FREE))


def write_near(rng, count):
    """Words that differ from a class in one or two bits, and random words. The decoder accepts few
    of them (`ArmMicro.lean filter`), and must be right about these as well."""
    classes = list(forms())
    for i in range(count):
        w = rng.getrandbits(32)
        if i % 4:
            _, value, free = rng.choice(classes)
            w = value | w & free
            for _ in range(i % 4 % 2 + 1):
                w ^= 1 << rng.randrange(32)
        if not loops(w):
            print(test(rng, rng.randrange(1 << 18) * 4 if relative(w) else 0, w))


def classes(path):
    count = {name: 0 for name, *_ in forms()}
    other = 0
    for line in Path(path).read_text().splitlines():
        if line[0] == "T":
            w = int(line.split(" ")[2], 16)
            names = [
                name for name, value, free in forms() if w & ~free & 0xFFFFFFFF == value
            ]
            other += not names
            for name in names:
                count[name] += 1
    for name, n in count.items():
        print(f"{n:7} {name}")
    print(f"{other:7} in no class")
    return other or not all(count.values())


# RMode 1, 2 and 3, FZ, AH, FIZ and NEP: the modes that change a result of this subset.
MODES = {
    "RP": 1 << 22,
    "RM": 2 << 22,
    "RZ": 3 << 22,
    "FZ": 1 << 24,
    "AH": 2,
    "FIZ": 1,
    "NEP": 4,
}


def write_modes(rng, count):
    names = ("fmadd", "fp 2 source", "fnmul", "fp 1 source", "fabd")
    arithmetic = [f for f in forms() if f[0] in names]
    for mode in MODES.values():
        for _ in range(count):
            _, value, free = rng.choice(arithmetic)
            print(test(rng, 0, value | rng.getrandbits(32) & free, (mode,)))


# The flags that a condition reads, as registers of the model.
FLAGS = {
    "eq": {97},
    "ne": {97},
    "hs": {98},
    "lo": {98},
    "mi": {96},
    "pl": {96},
    "vs": {99},
    "vc": {99},
    "hi": {97, 98},
    "ls": {97, 98},
    "ge": {96, 99},
    "lt": {96, 99},
    "gt": {96, 97, 99},
    "le": {96, 97, 99},
    "al": set(),
    "nv": set(),
}
NZCV = {96, 97, 98, 99}


def register(t):
    """The registers of the model for an operand, or None."""
    if t in ("sp", "wsp"):
        return [31]
    if t in ("xzr", "wzr"):
        return []
    m = re.match(r"^([xwsdq])(\d+)$", t)
    if m:
        n = int(m[2])
        return (
            [n]
            if m[1] in "xw"
            else [32 + 2 * n, 33 + 2 * n]
            if m[1] == "q"
            else [32 + 2 * n]
        )
    m = re.match(r"^v(\d+)", t)
    return [32 + 2 * int(m[1]), 33 + 2 * int(m[1])] if m else None


def expected(off, w, mn, text):
    """What the text of the disassembler says: the registers written and read, some numbers that the
    micro-operations must have, the accesses, and the flow."""
    base, _, arrangement = mn.partition(".")
    cond = arrangement if base == "b" else None
    ops = re.findall(r"\[[^\]]*\]!?|[^,\s][^,]*", text)
    ops = [o.strip() for o in ops]
    writes, reads, numbers, access = set(), set(), set(), ""
    flow = "next"
    where = lambda t: int(re.sub(r"^0x([0-9a-f]+).*", r"\1", t), 16)
    num = lambda t: int(re.sub(r"^.*#", "", t).rstrip("]!"), 0)
    scalar = lambda t: [register(t)[0] + 1] if re.match(r"^[sd]\d", t) else []
    if base == "nop":
        return writes, reads, numbers, access, flow
    if base in ("b", "bl"):
        if base == "bl":
            writes, numbers = {30}, {off + 4}
        if cond:
            return writes, FLAGS[cond], numbers, access, f"branch {where(ops[0])}"
        return writes, reads, numbers, access, f"jump {where(ops[0])}"
    if base in ("cbz", "cbnz", "tbz", "tbnz"):
        if base[0] == "t" and num(ops[1]):
            numbers = {num(ops[1])}
        return (
            writes,
            set(register(ops[0])),
            numbers,
            access,
            f"branch {where(ops[-1])}",
        )
    if base in ("ret", "br", "blr"):
        reads = set(register(ops[0])) if ops else {30}
        if base == "blr":
            writes, numbers = {30}, {off + 4}
        return writes, reads, numbers, access, "goto"
    if base in ("adr", "adrp"):
        return set(register(ops[0])), reads, {where(ops[1])}, access, flow
    if base[:2] in ("ld", "st"):
        k = 2 if base in ("ldp", "stp") else 1
        for t in ops[:k]:
            r = register(t)
            n = {"b": 1, "h": 2}.get(
                base[3:], {"w": 4, "s": 4, "x": 8, "d": 8, "q": 8}[t[0]]
            )
            access += f"{base[0]}{n}," * (2 if t[0] == "q" else 1)
            (writes if base[0] == "l" else reads).update(
                r + (scalar(t) if base[0] == "l" else [])
            )
        mem = ops[k]
        if mem[0] != "[":
            return writes, reads, {where(mem)}, access.strip(","), flow
        inner = [x.strip() for x in mem.strip("[]!").split(",")]
        reads.update(register(inner[0]))
        offset = num(ops[k + 1]) if len(ops) > k + 1 else 0
        for x in inner[1:]:
            if register(x) is not None:
                reads.update(register(x))
            elif re.match(r"^#", x):
                offset = num(x)
            elif "#" in x and num(x):
                numbers.add(num(x))
        if offset:
            numbers.add(offset & M64)
        if mem.endswith("!") or len(ops) > k + 1:
            writes.update(register(inner[0]))
        return writes, reads, numbers, access.strip(","), flow
    # Data processing: a target, then sources.
    test_only = base in ("cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp", "fcmpe", "fccmp")
    sources = ops if test_only else ops[1:]
    if not test_only:
        writes.update(register(ops[0]) + scalar(ops[0]))
    if test_only or base in (
        "adds",
        "subs",
        "ands",
        "bics",
        "adcs",
        "sbcs",
        "negs",
        "ngcs",
    ):
        writes |= NZCV
    if base in ("adc", "adcs", "sbc", "sbcs", "ngc", "ngcs"):
        reads.add(98)
    if base in ("movk", "bfi", "bfxil", "bfc", "bit", "bif", "bsl"):
        reads.update(register(ops[0]))
    for t in sources:
        if t in FLAGS:
            reads |= FLAGS[t]
        elif register(t) is not None:
            r = register(t)
            reads.update(r)
    width = 64 if ops[0][0] == "x" else 32
    arith = ("add", "sub", "cmp", "cmn", "adds", "subs")
    if (
        base in arith + ("and", "ands", "orr", "eor", "tst")
        and ops[-1][0] == "#"
        and num(ops[-1])
    ):
        numbers.add(num(ops[-1]) & (1 << width) - 1)
    if base == "mov" and ops[1][0] == "#":
        numbers.add(num(ops[1]) & (1 << width) - 1)
    m = re.match(r"^(lsl|lsr|asr|[us]xt[bhwx]) #(\d+|0x[0-9a-f]+)$", ops[-1])
    if m and base in arith and ops[-2][0] == "#":
        numbers.add(num(ops[-2]) << int(m[2], 0))
    elif m and base not in ("movk", "movi", "mvni", "movz", "movn") and int(m[2], 0):
        numbers.add(int(m[2], 0))
    if base == "fmov" and ops[1][0] == "#":
        f = float(ops[1][1:])
        numbers.add(b64(f) if ops[0][0] == "d" else b32(f))
    if base in ("lsl", "lsr", "asr") and ops[-1][0] == "#" and num(ops[-1]):
        numbers.add(num(ops[-1]))
    return writes, reads, numbers, access, flow


def compare(dis, sets):
    """Every instruction of a disassembly against the output of `ArmMicro.lean sets`."""
    text = disassembly(dis)
    lines = Path(sets).read_text().splitlines()
    bad = x18 = traps = 0
    if len(lines) != len(text):
        sys.exit(f"{len(text)} instructions, but {len(lines)} lines")
    names = set()
    for (off, w, mn, ops), line in zip(text, lines):
        head = f"{off:x} {w:x} "
        m = re.match(
            r"^w ([\d,]*) r ([\d,]*) n ([\d,]*) a (\S*) f (.*)$", line[len(head) :]
        )
        got = None
        if line.startswith(head) and m:
            split = lambda s: {int(x) for x in s.split(",") if x}
            got = split(m[1]), split(m[2]), split(m[3]), m[4], m[5]
        if mn == "brk":  # A trap has no semantics here, so the decoder must refuse it.
            traps += 1
            if line != head + "refused":
                bad += 1
                print(f"ACCEPTED {off:x}: {w:08x} {mn}")
            continue
        want = expected(off, w, mn, ops)
        names.add(mn.partition(".")[0])
        x18 += bool(got and 18 in got[0] | got[1]) or bool(
            re.search(r"\b[xw]18\b", ops)
        )
        if (
            got is None
            or got[:2] != want[:2]
            or not want[2] <= got[2]
            or got[3:] != want[3:]
        ):
            bad += 1
            if bad <= 20:
                print(
                    f"DIFFERENT {off:x}: {w:08x} {mn} {ops}\n  text {want}\n  model {got}"
                )
    print(
        f"{dis}: {len(text)} instructions, {4 * len(text)} bytes, {len(names)} mnemonics, "
        f"{traps} traps, {x18} with X18, {bad} different"
    )
    return bad or x18


def mutate(kind, path):
    """The vectors with one bit changed in a result or in an instruction, amid the file."""
    lines = Path(path).read_text().splitlines()
    tests = [
        i
        for i, l in enumerate(lines)
        if l[0] == "T" and re.search(r"> \S+ \S+ \d+=", l)
    ]
    i = tests[len(tests) // 2]
    if kind == "result":
        head, value = lines[i].rsplit("=", 1)
        lines[i] = f"{head}={int(value, 16) ^ 1:x}"
    else:  # the lowest bit of the target register
        f = lines[i].split(" ")
        f[2] = f"{int(f[2], 16) ^ 1:08x}"
        lines[i] = " ".join(f)
    return "\n".join(lines) + "\n"


# name, text of a rule in AsIf/AArch64/Micro.lean, a wrong text
RULES = [
    ("adc-carry", "(add (add a c) carry)", "(add a c)"),
    ("add-overflow", "(bi .xor b r)) top)", "(bi .xor a b)) top)"),
    (
        "adr-sign",
        "sx 21 (4 * fld w 5 19 + fld w 29 2)",
        "sx 22 (4 * fld w 5 19 + fld w 29 2)",
    ),
    ("adrp-page", "off - off % 4096 + sx 33", "off + sx 33"),
    ("bfm-mask", "(2^w - 1 - mask len at_)", "(2^w - 1)"),
    ("bif-operands", "| _ => pick m d n", "| _ => pick m n d"),
    ("bl-link", "(cond (w.testBit 31) [.set 30 next] [])", "[]"),
    ("blr-order", "(.goto (.reg 112))) <|", "(.goto (gpr true (rn w)))) <|"),
    ("branch-sign", "off + sx (n+2) (4*v)", "off + 4*v"),
    ("ccmp-else", "(fld imm (99 - r) 1)", "(fld imm (r - 96) 1)"),
    ("clz-width", ".clz (width x)", ".clz 64"),
    ("condition-hi", "bi .and (.reg 98) (no (.reg 97))", ".reg 98"),
    (
        "condition-gt",
        "bi .and (no (.reg 97)) (bi .eq (.reg 96) (.reg 99))",
        "bi .eq (.reg 96) (.reg 99)",
    ),
    ("condition-nv", "&& !Nat.beq c 15", ""),
    ("csneg", "| _ => fit x (bi .sub (.const 0) b)", "| _ => inv x b"),
    ("extend-sign", "| 6 => sext 32 a", "| 6 => zext 32 a"),
    (
        "extr-order",
        "(shr (gpr x (rm w)) k) (shl (gpr x n) (width x - k))",
        "(shr (gpr x n) k) (shl (gpr x (rm w)) (width x - k))",
    ),
    (
        "fabd-abs",
        "(.un (cond dbl .dabs .sabs) (bi (cond dbl .dsub .ssub) (vlo n) (vlo m)))",
        "(bi (cond dbl .dsub .ssub) (vlo n) (vlo m))",
    ),
    (
        "fcmp-unordered",
        "(flip (bi .dlt a b)) (bi .duno a b)",
        "(bi .dle b a) (bi .duno a b)",
    ),
    ("fcsel-high", "(fit dbl (vlo n)) (fit dbl (vlo m))", "(vlo n) (vlo m)"),
    ("fcvtms", "float1 dbl (8 + fld w 19 2)", "float1 dbl 8"),
    ("fixed-point", "(1023-k) * 2^52", "(1022-k) * 2^52"),
    ("fmadd-sign", "neg (xor o1 o0)", "neg o0"),
    ("fmov-imm", "cond (i.testBit 6) 0x3fc 0x400", "cond (i.testBit 6) 0x3fc 0x3f8"),
    (
        "fnmul",
        "(.un (cond d .dneg .sneg) (bi (cond d .dmul .smul) a b))",
        "(bi (cond d .dmul .smul) (.un (cond d .dneg .sneg) a) b)",
    ),
    ("high-lane", "vput n a (.const 0)", "[.set (lane n 0) a]"),
    ("ldp-second", "(add (.reg 112) (.const bytes))", "(add (.reg 112) (.const 8))"),
    (
        "ldrsw",
        "cond (Nat.beq size 2) (op (.load 113 4 a :: put t (sext 32 (.reg 113))))",
        "cond (Nat.beq size 2) (op (.load 113 4 a :: put t (.reg 113)))",
    ),
    (
        "load-size",
        "| 1 => op (checked n ++ move v true (2^size) t",
        "| 1 => op (checked n ++ move v true 8 t",
    ),
    ("logical-imm", "ones % 2^r * 2^(e-r)", "ones % 2^r * 2^r"),
    (
        "movi",
        "| 13 => some (neg (two (i * 2^16 + 0xffff)))",
        "| 13 => some (neg (two (i * 2^16)))",
    ),
    ("movk", "(.const (all - 0xffff * 2^k))", "(.const all)"),
    ("msub", "(cond (w.testBit 15) .sub .add) (gpr x (ra w))", ".add (gpr x (ra w))"),
    ("post-index", "cond post [.set n (plus n off)] []", "[]"),
    (
        "register-31",
        "def gpr (x : Bool) (n : Nat) : Exp := cond (Nat.beq n 31) (.const 0)",
        "def gpr (x : Bool) (n : Nat) : Exp := cond (Nat.beq n 32) (.const 0)",
    ),
    (
        "ror",
        "| _ => fit x (bi .or (shr a k) (shl a (width x - k)))",
        "| _ => fit x (bi .or (shr a k) (shl a (64 - k)))",
    ),
    ("sbfm-sign", "(sext (s-r+1) (shr a r))", "(zext (s-r+1) (shr a r))"),
    ("shift-amount", "cond x b (bi .and b (.const 31))", "b"),
    ("sp-alignment", "[.guard (no (bi .and (.reg 31) (.const 15)))]", "[]"),
    (
        "stack-target",
        "(op [.set d r])) <|\n  -- C6.2, AND",
        "(op (put d r))) <|\n  -- C6.2, AND",
    ),
    ("sub-carry", "(flip (bi .ult a b))", "(bi .ult a b)"),
    ("sub-overflow", "(bi .xor a r)) top)\n\n", "(bi .xor b r)) top)\n\n"),
    ("ubfm-insert", "(shl (zext (s+1) a) (w-r))", "(shl (zext s a) (w-r))"),
    (
        "umull",
        "(zext 32 (gpr true r)) (sext 32 (gpr true r))",
        "(zext 32 (gpr true r)) (gpr true r)",
    ),
    ("unsigned", "(cond uns (.u2d w) (.i2d w))", "(.i2d w)"),
    (
        "word-result",
        "def fit (x : Bool) (a : Exp) : Exp := cond x a (zext 32 a)",
        "def fit (x : Bool) (a : Exp) : Exp := cond x a a",
    ),
]


def rule(name):
    """One file with the decoder, where a rule is wrong, and tests/isa/ArmMicro.lean."""
    source = Path("AsIf/AArch64/Micro.lean").read_text()
    source = source[
        source.index("\n") + 1 : source.index("/-! The flags are those of the manual")
    ]
    if name != "none":
        old, new = next((o, n) for r, o, n in RULES if r == name)
        if source.count(old) != 1:
            sys.exit(f"{name}: the rule occurs {source.count(old)} times")
        source = source.replace(old, new)
    checker = Path("tests/isa/ArmMicro.lean").read_text()
    checker = checker[checker.index("/-!") :]
    return (
        "import AsIf.Machine.Basic\nimport Std.Data.HashSet\n"
        + source
        + "end AsIf.AArch64.Micro\n\n"
        + checker
    )


def plant(path, jobs):
    """Whether the vectors pass, and find each wrong rule, result and instruction."""
    with tempfile.TemporaryDirectory() as tmp:

        def run(name, lean, vectors):
            program = os.path.join(tmp, f"{name}.lean")
            data = os.path.join(tmp, f"{name}.vectors")
            for file, text in ((program, lean), (data, vectors)):
                with open(file, "w") as f:
                    f.write(text)
            r = subprocess.run(
                ["lake", "env", "lean", "--run", program, "check", data],
                capture_output=True,
                text=True,
                check=False,
            )
            m = re.search(r"^(\d+) different results$", r.stdout, re.MULTILINE)
            # A file that does not elaborate finds nothing.
            return name, int(m[1]) if m else None, r.returncode, r.stdout + r.stderr

        vectors, right = Path(path).read_text(), rule("none")
        work = [("none", right, vectors)]
        work += [(f"vector-{k}", right, mutate(k, path)) for k in ("result", "word")]
        work += [(name, rule(name), vectors) for name, *_ in RULES]
        missed = 0
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            for name, count, code, out in pool.map(lambda w: run(*w), work):
                good = (
                    count == 0 and code == 0
                    if name == "none"
                    else bool(count) and code == 1
                )
                missed += not good
                print(
                    f"{'ok' if good else 'MISSED'} {name}: {count} different",
                    flush=True,
                )
                if count is None:
                    print(out[-2000:])
        print(f"{len(work) - 1} planted defects, {missed} missed")
    return missed


def main():
    a = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawTextHelpFormatter
    )
    a.add_argument(
        "command",
        choices=[
            "forms",
            "words",
            "vectors",
            "near",
            "modes",
            "list",
            "compare",
            "classes",
            "plant",
            "rule",
        ],
    )
    a.add_argument("files", nargs="*")
    a.add_argument("-n", type=int, default=40)
    a.add_argument("-s", type=int, default=1)
    a.add_argument("-j", type=int, default=2)
    o = a.parse_args()
    rng = random.Random(o.s)
    if o.command in ("forms", "words", "vectors", "near", "modes"):
        print(*tables(rng), sep="\n")
    if o.command == "vectors":
        write_vectors(rng, o.n, *o.files)
    elif o.command == "forms":
        write_forms(rng, o.n)
    elif o.command == "words":
        write_words(rng, o.n, o.files)
    elif o.command == "near":
        write_near(rng, o.n)
    elif o.command == "modes":
        write_modes(rng, o.n)
    elif o.command == "list":
        for off, w, *_ in disassembly(*o.files):
            print(f"{off:x} {w:x}")
    elif o.command == "compare":
        return 1 if compare(*o.files) else 0
    elif o.command == "classes":
        return 1 if classes(*o.files) else 0
    elif o.command == "plant":
        return 1 if plant(*o.files, o.j) else 0
    else:
        print(rule(*o.files))
    return 0


if __name__ == "__main__":
    sys.exit(main())
