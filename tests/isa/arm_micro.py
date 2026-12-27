"""Tests for AsIf/AArch64/Micro.lean. docs/arm-micro.md describes them.

  arm_micro.py forms [-n COUNT] [-s SEED]        tests of every encoding class, with random fields
  arm_micro.py words [-n COUNT] [-s SEED] DIS... tests of every different word in a disassembly
  arm_micro.py vectors [-n COUNT] [-s SEED] DIS  `forms`, and 4 tests of each form in a disassembly
  arm_micro.py near [-n COUNT] [-s SEED]         tests of words near and far from these classes
  arm_micro.py hard [-n COUNT] [-s SEED] FILE    tests at the edges of each word of a vector file
  arm_micro.py cases [-n COUNT] [-s SEED]        tests of every case of each class
  arm_micro.py missing FILE MORE                 a vector of MORE for each case that FILE lacks
  arm_micro.py edges [-s SEED]                   UDIV by zero, and carries out of ADCS and SBCS
  arm_micro.py pairs [-n COUNT] [-s SEED] FILE   tests of two binary64 numbers in a register, with
                                                 the numbers `tables` of a vector file
  arm_micro.py fused [-n COUNT] [-s SEED] FILE   the same for FMLA, FMUL and LD1R of two numbers
  arm_micro.py beside [-s SEED] FILE             tests of words beside those of `fused`
  arm_micro.py shapes [-n COUNT] [-s SEED] FILE  tests of forms of the images that had no vector
  arm_micro.py modes [-n COUNT] [-s SEED]        floating-point tests in modes that `mode` refuses
  arm_micro.py list DIS                          the lines `offset word` for `ArmMicro.lean sets`
  arm_micro.py compare DIS SETS                  registers, numbers and targets against the text
  arm_micro.py classes FILE                      the number of vectors of each class
  arm_micro.py plant [-j JOBS] FILE [NAME...]    the vectors must find every planted defect, and
                                                 the archive must have its hash
  arm_micro.py rule NAME                         the decoder with a wrong rule, and its checker

A DIS file is the output of `llvm-objdump -d`. The first twelve, without `missing`, write the input of arm_micro.c. The
encodings in FORMS are from the diagrams in the manual, not from the Lean file."""

import argparse
import concurrent.futures
import hashlib
import itertools
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

# The archive. A change of it needs a new run on both CPUs.
ARCHIVE = Path(__file__).with_name("apple-micro.vectors")
SHA = "60d5018b8f6566e63d59cbf6be42c3c8e505c3f8da8633bd7e76710250152d29"

M64 = 2**64 - 1
CODE = 0x200000000000
DATA = (
    0x210000000000 + 0x4000 - 512
)  # The first byte of the test memory, 512 bytes long.

# name, encoding with `s` for a free bit that selects a case of the rule, such as the size, the
# addressing form, the kind of shift or the condition, and with `x` for the other free bits
FORMS = """
adr/adrp         sxx10000 xxxxxxxx xxxxxxxx xxxxxxxx
add/sub imm      sss10001 0sxxxxxx xxxxxxxx xxxxxxxx
logical imm      sss10010 0xxxxxxx xxxxxxxx xxxxxxxx
move wide        sss10010 1ssxxxxx xxxxxxxx xxxxxxxx
bitfield         sss10011 0xxxxxxx xxxxxxxx xxxxxxxx
extr             s0010011 1x0xxxxx xxxxxxxx xxxxxxxx
b/bl             s00101xx xxxxxxxx xxxxxxxx xxxxxxxx
b.cond           01010100 xxxxxxxx xxxxxxxx xxx0ssss
cbz/cbnz         s011010s xxxxxxxx xxxxxxxx xxxxxxxx
tbz/tbnz         x011011s xxxxxxxx xxxxxxxx xxxxxxxx
br/blr/ret       11010110 0ss11111 000000xx xxx00000
nop              11010101 00000011 00100000 00011111
ldr literal      ss011s00 xxxxxxxx xxxxxxxx xxxxxxxx
ldp/stp          ss101s0s ssxxxxxx xxxxxxxx xxxxxxxx
ldr/str imm      ss111s01 ssxxxxxx xxxxxxxx xxxxxxxx
ldur/post/pre    ss111s00 ss0xxxxx xxxxssxx xxxxxxxx
blr              11010110 00111111 000000xx xxx00000
ldr/str reg      ss111s00 ss1xxxxx ssss10xx xxxxxxxx
logical reg      sss01010 sssxxxxx xxxxxxxx xxxxxxxx
add/sub reg      sss01011 ss0xxxxx xxxxxxxx xxxxxxxx
add/sub ext      sss01011 001xxxxx sssxxxxx xxxxxxxx
adc/sbc          sss11010 000xxxxx 000000xx xxxxxxxx
ccmp/ccmn        ss111010 010xxxxx xxxxs0xx xxx0xxxx
csel             ss011010 100xxxxx xxxx0sxx xxxxxxxx
rbit/clz         s1011010 11000000 000sssxx xxxxxxxx
div/shift reg    s0011010 110xxxxx 00ssssxx xxxxxxxx
madd/mulh        s0011011 sssxxxxx sxxxxxxx xxxxxxxx
fmadd            00011111 0ssxxxxx sxxxxxxx xxxxxxxx
fp 2 source      00011110 0s1xxxxx ssss10xx xxxxxxxx
fnmul            00011110 0x1xxxxx 100010xx xxxxxxxx
fp 1 source      00011110 0s10ssss s10000xx xxxxxxxx
fcmp             00011110 0s1xxxxx 001000xx xxxss000
fccmp            00011110 0s1xxxxx xxxx01xx xxxsxxxx
fcsel            00011110 0s1xxxxx xxxx11xx xxxxxxxx
fmov imm         00011110 0s1xxxxx xxx10000 000xxxxx
fcvt[npmz]s      s0011110 0s1ss000 000000xx xxxxxxxx
fp int           s0011110 0s1sssss 000000xx xxxxxxxx
fp fixed         s0011110 0s00001s xxxxxxxx xxxxxxxx
fabd             01111110 1s1xxxxx 110101xx xxxxxxxx
logical vector   0ss01110 ss1xxxxx 000111xx xxxxxxxx
fneg vector      01101110 11100000 111110xx xxxxxxxx
movi             0ss01111 00000xxx ssss01xx xxxxxxxx
"""


# Two binary64 numbers in a vector register. These are not in FORMS, because more rows there would
# change the random numbers of every later test of `vectors` and `near`.
PAIRS = """
fadd/fsub .2d    01001110 s11xxxxx 110101xx xxxxxxxx
fdiv .2d         01101110 011xxxxx 111111xx xxxxxxxx
dup .2d          01001110 000s1000 000001xx xxxxxxxx
"""


# FMLA (vector), FMUL and FMLA (by element) of two binary64 numbers, and LD1R of one, which moves its
# base by 8. These too are not in FORMS.
FUSED = """
fmla .2d         01001110 011xxxxx 110011xx xxxxxxxx
fmul element .2d 01001111 110xxxxx 1001s0xx xxxxxxxx
fmla element .2d 01001111 110xxxxx 0001s0xx xxxxxxxx
ld1r .2d         01001101 11011111 110011xx xxxxxxxx
"""

# Shapes of the images that had no vector, as an encoding with `r` for a register that is not 31, `i` for
# a number that is not 0, and `x` for any bit. The others are what makes the shape: SP or XZR, a number
# that is 0, or a condition.
SHAPES = """
ldr s, [sp, #]        10111101 01iiiiii iiiiii11 111rrrrr
ldr q, [sp]           00111101 11000000 00000011 111rrrrr
ldp s, s, [sp, #]     00101101 01iiiiii irrrrr11 111rrrrr
stp s, s, [sp, #]     00101101 00iiiiii irrrrr11 111rrrrr
stp xzr, xzr, [sp, #] 10101001 00iiiiii i1111111 11111111
str wzr, [sp, #]      10111001 00iiiiii iiiiii11 11111111
str s, [sp, #]        10111101 00iiiiii iiiiii11 111rrrrr
str q, [sp]           00111101 10000000 00000011 111rrrrr
ldr w, [x]            10111001 01000000 000000rr rrrrrrrr
ldr s, [x]            10111101 01000000 000000rr rrrrrrrr
ldr d, [x]            11111101 01000000 000000rr rrrrrrrr
stp d, d, [x, #]      01101101 00iiiiii irrrrrrr rrrrrrrr
add x, x, w, sxtw #   10001011 001rrrrr 1100iirr rrrrrrrr
ccmn w, #, #, hi      00111010 010xxxxx 100010rr rrr0xxxx
ccmp w, #, #, hi      01111010 010xxxxx 100010rr rrr0xxxx
ccmp w, #, #, ls      01111010 010xxxxx 100110rr rrr0xxxx
ccmp w, #, #, hs      01111010 010xxxxx 001010rr rrr0xxxx
and x, x, x           10001010 000rrrrr 000000rr rrrrrrrr
csinc w, w, wzr, gt   00011010 10011111 110001rr rrrrrrrr
csinc w, w, wzr, ls   00011010 10011111 100101rr rrrrrrrr
csinc w, w, wzr, hs   00011010 10011111 001001rr rrrrrrrr
fcsel s, s, s, hi     00011110 001rrrrr 100011rr rrrrrrrr
csel w, w, w, hi      00011010 100rrrrr 100000rr rrrrrrrr
csel w, wzr, w, ls    00011010 100rrrrr 10010011 111rrrrr
csel w, w, w, lt      00011010 100rrrrr 101100rr rrrrrrrr
csel w, w, wzr, lo    00011010 10011111 001100rr rrrrrrrr
sbfiz x, x, #, #32    10010011 011iiiii 011111rr rrrrrrrr
ubfiz x, x, #, #32    11010011 011iiiii 011111rr rrrrrrrr
ubfiz w, w, #1, #23   01010011 00011111 010110rr rrrrrrrr
ubfx x, x, #52, #11   11010011 01110100 111110rr rrrrrrrr
tst w, w              01101010 000rrrrr 000000rr rrr11111
tst x, x              11101010 000rrrrr 000000rr rrr11111
neg x, x, lsl #       11001011 000rrrrr iiiiii11 111rrrrr
neg w, w, lsr #       01001011 010rrrrr 0iiiii11 111rrrrr
neg w, w, lsl #       01001011 000rrrrr 0iiiii11 111rrrrr
mul w, w, w           00011011 000rrrrr 011111rr rrrrrrrr
ldp s, s, [x]         00101101 01000000 0rrrrrrr rrrrrrrr
ldp q, q, [x]         10101101 01000000 0rrrrrrr rrrrrrrr
stp q, q, [x]         10101101 00000000 0rrrrrrr rrrrrrrr
str s, [x]            10111101 00000000 000000rr rrrrrrrr
str d, [x]            11111101 00000000 000000rr rrrrrrrr
str d, [x], #         11111100 000iiiii iiii01rr rrrrrrrr
"""


def select(w):
    """The case of an instruction: the first form that has it, and its selecting bits."""
    for line in rows():
        name, bits = line[:17].strip(), line[17:].replace(" ", "")
        if all(b in "sx" or int(b) == w >> 31 - k & 1 for k, b in enumerate(bits)):
            return name, "".join(
                str(w >> 31 - k & 1) if b == "s" else b for k, b in enumerate(bits)
            )
    return None


def rows():
    """The lines of these tables."""
    return [x for t in (FORMS, PAIRS, FUSED) for x in t.strip().splitlines()]


def forms(text=FORMS):
    for line in text.strip().splitlines():
        name, bits = line[:17].strip(), line[17:].replace(" ", "").replace("s", "x")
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


def write_cases(rng, count):
    """`count` tests of random words for each value of the selecting bits. The decoder refuses many."""
    for line in rows():
        bits = line[17:].replace(" ", "")
        for k in range(1 << bits.count("s")):
            chosen = iter(f"{k:b}".zfill(bits.count("s")))
            fixed = "".join(next(chosen) if b == "s" else b for b in bits)
            for _ in range(count):
                w = int("".join(rng.choice("01") if b == "x" else b for b in fixed), 2)
                if not loops(w):
                    off = rng.randrange(1 << 18) * 4 if relative(w) else 0
                    print(test(rng, off, w, FREE))


def missing(path, more):
    """Print a vector of `more` for each case that `path` lacks, if possible one without a fault."""

    def cases(file):
        for line in Path(file).read_text().splitlines():
            if line.startswith("T "):
                yield select(int(line.split(" ")[2], 16)), line

    have = {case for case, _ in cases(path)}
    found = {}
    for case, line in cases(more):
        if case not in found or found[case].endswith("fault"):
            found[case] = line
    new = [found[case] for case in found if case not in have]
    print(*new, sep="\n")
    print(
        f"{len(have | found.keys())} cases, {len(new)} had no vector", file=sys.stderr
    )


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


def write_pairs(rng, count, path):
    """Tests of PAIRS: `count` for each instruction with random registers and operands of
    `operands`, and the pairs of numbers below with each register alone, once and twice. The numbers
    of `tables` are those of the file, so that the output can go there."""
    for line in Path(path).read_text().splitlines():
        if line[0] in "GF":
            print(line)
    neg, inf, one, two = 1 << 63, 0x7FF << 52, 0x3FF << 52, 1 << 62
    quiet, signal, big, half = inf | 1 << 51 | 5, inf | 7, inf - 1, 0x3CA << 52
    pairs = [(0, 0), (0, neg), (neg, 0), (neg, neg), (one, one), (one, one | neg)]
    pairs += [
        (inf, inf),
        (inf, inf | neg),
        (inf | neg, inf),
        (0, inf),
        (inf, 0),
        (one, 0),
    ]
    pairs += [
        (one | neg, 0),
        (big, big),
        (big | neg, big),
        (1, 1),
        (1, 1 | neg),
        (1, two),
    ]
    pairs += [
        (3, two),
        (5, two),
        (big, 1),
        (one, half),
        (one + 1, half),
        (one, half + 1),
    ]
    pairs += [(1 << 52, (1 << 52) - 1), (one, 0x4008 << 48), (0x4008 << 48, two)]
    pairs += [
        (quiet, one),
        (one, quiet),
        (quiet | neg, one),
        (one, quiet | neg),
        (signal, one),
    ]
    pairs += [(one, signal), (quiet, signal | neg), (signal, quiet), (quiet, quiet ^ 9)]
    pairs += [(quiet, inf), (inf, quiet), (0, quiet), (signal | neg, signal)]

    def write(w, d, n, m, low, high, mode):
        sets = {32 + 2 * n: low[0], 33 + 2 * n: high[0]}
        if m is not None:
            sets |= {32 + 2 * m: low[1], 33 + 2 * m: high[1]}
        w |= d | n << 5 | (m or 0) << 16
        line = f"T 0 {w:08x} {rng.getrandbits(32):x} {mode:x} {rng.getrandbits(4):x}"
        print(line + "".join(f" {r}={v:x}" for r, v in sorted(sets.items())))

    for word in (0x4E60D400, 0x4EE0D400, 0x6E60FC00):
        for low, high in zip(pairs, rng.sample(pairs, len(pairs)), strict=True):
            write(word, *rng.sample(range(32), 3), low, high, 0)
            write(word, *rng.sample(range(32), 3), low, high, rng.choice(FREE))
        for i in range(count):
            d, n, m = rng.sample(range(32), 3)
            d, n, m = [(d, n, m), (n, n, m), (m, n, m), (d, n, n), (n, n, n)][i % 5]
            a, b, _ = operands(rng, True)
            e, f, _ = operands(rng, True)
            write(word, d, n, m, (a, b), (e, f), rng.choice(FREE))
    for word in (0x4E080400, 0x4E180400):
        for i in range(count // 2):
            d, n = rng.sample(range(32), 2)
            a, b, _ = operands(rng, True)
            write(
                word, n if i % 3 == 0 else d, n, None, (a, 0), (b, 0), rng.choice(FREE)
            )


def write_shapes(rng, count, path):
    """`count` tests at the edges for each of 8 words of each line of SHAPES. The numbers of `tables`
    are those of the file, so that the output can go there."""
    for line in Path(path).read_text().splitlines():
        if line[0] in "GF":
            print(line)
    for row in SHAPES.strip().splitlines():
        bits = row[22:].replace(" ", "")
        assert len(bits) == 32, row
        for _ in range(8):
            word, number = list(bits), bits.count("i")
            # All registers are different, and none is X18.
            free = iter(rng.sample([r for r in range(31) if r != 18], 4))
            for k in (0, 5, 10, 16):
                if bits[27 - k : 32 - k] == "rrrrr":
                    word[27 - k : 32 - k] = f"{next(free):05b}"
            value = iter(
                f"{rng.randrange(1, 1 << number):0{number}b}" if number else ""
            )
            word = [next(value) if b == "i" else b for b in word]
            word = [rng.choice("01") if b == "x" else b for b in word]
            for _ in range(count):
                print(hard(rng, 0, int("".join(word), 2)))


def fused_numbers():
    """Factors (n, m) of FMUL, and factors with an addend (n, m, a) of FMLA."""
    neg, inf, one, two, half = 1 << 63, 0x7FF << 52, 0x3FF << 52, 1 << 62, 0x3FE << 52
    quiet, signal, big, normal = inf | 1 << 51 | 5, inf | 7, inf - 1, 1 << 52
    tiny, tie = 0x3CA << 52, 0x3FF8 << 48  # 2^-53, which is half a unit of 1, and 1.5
    numbers = [0, neg, 1, 1 | neg, normal, normal - 1, one, one | neg, big, big | neg]
    numbers += [inf, inf | neg]
    nans = [quiet, quiet | neg, signal, signal | neg]
    # Each pair, ties with an even and an odd neighbor, also of subnormal numbers, and both sides of
    # the largest number.
    pairs = [(a, b) for a in numbers for b in numbers]
    pairs += [(one + 1, tie), (one + 3, tie), (one + 5, tie), (one + 1, one + 1)]
    pairs += [(one - 1, one + 1), (1, half), (3, half), (5, half), (7, half)]
    pairs += [(3, half | neg), (normal + 1, half), (normal + 3, half), (big, one + 1)]
    pairs += [(big, two), (big, one - 1), (3, tie), (1, tiny)]
    pairs += [(a, b) for a in nans for b in (one, 0, inf, *nans)]
    pairs += [(b, a) for a in nans for b in (one, 0, inf)]
    up, down, units = one + 1, one - 1, (0, neg, one, one | neg)
    triples = [(n, m, a) for n in units for m in (0, one) for a in units]
    # The exact sum is 2^-104, and with two roundings it is 0.
    triples += [(up, up, (one + 2) | neg), (down, down, (one - 2) | neg)]
    triples += [(up, down, one | neg)]
    # Ties to an even number below and above, and products just beside a tie.
    triples += [(tiny, one, one), (tiny, one, one + 1), (tiny | neg, one, one + 1)]
    triples += [(tiny, up, one), (tiny, down, one + 1), (tiny | neg, up, one + 2)]
    triples += [(1, half, 0), (3, half, 0), (1, half, 1), (1, half, 2)]
    triples += [(1, half | neg, 1), (normal, half, normal - 1), (big, two, big | neg)]
    triples += [(big, one, big), (big, two, inf | neg), (inf, one, inf | neg)]
    triples += [(inf, one, inf), (inf, one | neg, inf), (inf, 0, one), (0, inf, neg)]
    triples += [(inf, 0, inf)]
    triples += [(inf, 0, x) for x in nans] + [(0, inf, x) for x in nans]
    triples += [(x, one, one) for x in nans] + [(one, x, one) for x in nans]
    triples += [(one, one, x) for x in nans]
    triples += [(quiet, quiet ^ 9, quiet ^ 24), (quiet, quiet ^ 9, 0)]
    triples += [(quiet, one, quiet ^ 9), (one, quiet, quiet ^ 9)]
    triples += [(signal, signal ^ 9, signal ^ 24), (signal, signal ^ 9, quiet)]
    triples += [(quiet, signal, one), (signal, quiet, quiet), (quiet, one, signal)]
    triples += [(quiet, signal, signal ^ 9)]
    return pairs, triples


def write_fused(rng, count, path):
    """Tests of FUSED: `count` for each instruction with random numbers, each number of
    `fused_numbers` twice, each value of each register field, and the same register more than once.
    LD1R has each distance from a multiple of 8, both ends of the memory, and SP."""
    for line in Path(path).read_text().splitlines():
        if line[0] in "GF":
            print(line)

    def line(w, sets, mode=None):
        mode = rng.choice(FREE) if mode is None else mode
        text = f"T 0 {w:08x} {rng.getrandbits(32):x} {mode:x} {rng.getrandbits(4):x}"
        print(text + "".join(f" {r}={v:x}" for r, v in sorted(sets.items())))

    def number(w, d, n, m, low, high, mode=None):
        # The values are (n, m) or (n, m, a). A later register wins if two are the same. With an
        # element both halves of V(m) are in `low` and `high`, and the instruction uses one of them.
        sets = {}
        for r, k in ((d, 2), (m, 1), (n, 0)):
            if k < len(low):
                sets[32 + 2 * r], sets[33 + 2 * r] = low[k], high[k]
        line(w | d | n << 5 | m << 16, sets, mode)

    def registers(i):
        d, n, m = rng.sample(range(32), 3)
        return [(d, n, m), (d, n, m), (n, n, m), (m, n, m), (d, n, n), (n, n, n)][i % 6]

    def numbers(w, edge):
        for mode in (0, None):
            for low, high in zip(edge, rng.sample(edge, len(edge)), strict=True):
                number(w, *rng.sample(range(32), 3), low, high, mode)
        for i in range(count):
            low, high = (operands(rng, True)[: len(edge[0])] for _ in range(2))
            number(w, *registers(i), low, high)
        for r in range(32):
            x, y = rng.sample([k for k in range(32) if k != r], 2)
            for d, n, m in ((r, x, y), (x, r, y), (x, y, r)):
                number(w, d, n, m, *rng.sample(edge, 2))
        for i in range(2, 6):
            some = [rng.sample(edge, min(6, len(edge))) for _ in range(2)]
            for low, high in zip(*some, strict=True):
                number(w, *registers(i), low, high)

    pairs, triples = fused_numbers()
    numbers(0x4E60CC00, triples)
    for w, edge in ((0x4FC09000, pairs), (0x4FC01000, triples)):
        for index in (0, 1 << 11):
            numbers(w | index, edge)

    # The test memory is at the end of a page, and no page follows. X18 is no base.
    load, end = 0x4DDFCC00, DATA + 512
    bases = [k for k in range(31) if k != 18]
    for t in range(32):
        for n in rng.sample(bases, 2):
            line(load | n << 5 | t, {n: DATA + 8 * rng.randrange(64)})
    for n in (*bases, 31):
        line(load | n << 5 | rng.randrange(32), {n: DATA + 16 * rng.randrange(32)})
    for k in range(1, 8):
        inside = DATA + 8 * rng.randrange(1, 60) + k
        for at in (DATA + k, inside, end - 8 - k, end - 8 + k):
            n = rng.choice([1, 7, 17, 30])
            line(load | n << 5 | rng.randrange(32), {n: at})
    far = (0, 8, M64 - 7, 1 << 62, DATA - 0x8000, CODE + 8)
    for at in (end - 8, end, end + 8, *far):
        line(load | 5 << 5 | rng.randrange(32), {5: at})
    for k in range(16):  # SP has to be a multiple of 16.
        t = rng.randrange(32)
        line(load | 31 << 5 | t, {31: DATA + 32 * rng.randrange(1, 8) + k})
    for _ in range(count):
        t, n = rng.randrange(32), rng.choice(bases)
        line(load | n << 5 | t, {n: DATA + rng.randrange(505)})


def write_beside(rng, path):
    """Two tests of each word that differs from an instruction of FUSED in one or two bits outside of
    the register fields. The decoder refuses most of them (`ArmMicro.lean filter`)."""
    for line in Path(path).read_text().splitlines():
        if line[0] in "GF":
            print(line)
    words = (0x4E60CC00, 0x4DDFCC00, 0x4FC09000, 0x4FC01000, 0x4FC09800, 0x4FC01800)
    for w in words:
        load = w == 0x4DDFCC00
        bits = [b for b in range(10, 32) if load or not 16 <= b < 21]
        one, two = (itertools.combinations(bits, k) for k in (1, 2))
        for flip in (*one, *two):
            v = w ^ sum(1 << b for b in flip)
            for _ in range(2):
                d, n, m = rng.sample([k for k in range(31) if k != 18], 3)
                u = v | d | n << 5 | (0 if load else m << 16)
                if not loops(u):
                    print(test(rng, 0, u, FREE))


def write_words(rng, count, paths):
    words = {}
    for path in paths:
        for off, w, *_ in disassembly(path):
            if not loops(w):
                words[(off if relative(w) else 0, w)] = None
    for off, w in sorted(words, key=lambda x: (x[1], x[0])):
        for _ in range(count):
            print(test(rng, off, w, FREE))


def second(w, b):
    """The second operand of an addition or a logical instruction whose register has the value `b`."""
    if w >> 24 & 31 == 11 and w >> 21 & 1:  # extended
        option, k = w >> 13 & 7, w >> 10 & 7
        low = b & (1 << (8 << (option & 3))) - 1
        return (signed(low, 8 << (option & 3)) if option & 4 else low) << k
    if w >> 24 & 31 in (10, 11):  # shifted
        bits, k = 64 if w >> 31 else 32, w >> 10 & 63
        b &= (1 << bits) - 1
        ror = b >> k % bits | b << bits - k % bits
        return (b << k, b >> k, signed(b, bits) >> k, ror)[w >> 22 & 3]
    return b


def holds(c, nzcv):
    """Whether the condition `c` holds for these flags."""
    n, z, carry, v = (nzcv >> k & 1 for k in (3, 2, 1, 0))
    now = (z, carry, n, v, carry & 1 - z, n == v, n == v and not z, 1)[c >> 1]
    return bool(now) != (c & 1 and c != 15)


def twice(rng, w):
    """A register that is the base and also the index of a load or a store, so that the address is in
    the test memory."""
    option = w >> 13 & 7
    size = 4 if w >> 26 & 1 and w >> 23 & 1 else w >> 30
    k = size if w >> 12 & 1 else 0
    at = DATA + rng.randrange(0, 512 - (1 << size) + 1, 2)
    bits = 64 if option & 1 else 32
    # x + (x << k) = at in the low bits. The high ones then follow from the extension.
    x = (
        at * pow(1 + (1 << k), -1, 1 << bits)
        if k
        else at // 2 + rng.choice([0, 1 << bits - 1])
    )
    x &= (1 << bits) - 1
    index = signed(x, bits) if option & 4 else x
    return x + (at - x - (index << k) if bits == 32 else 0) & M64


def hard(rng, off, w):
    """A test at an edge of the instruction `w`: operands that are equal or opposite, or one step from
    a carry or an overflow, a condition that holds, and addresses that `test` seldom gives."""
    group = w >> 25 & 15
    rn, rm = w >> 5 & 31, w >> 16 & 31
    line = test(rng, off, w, FREE)
    if group & 5 == 4:
        sets = dict(x.split("=") for x in line.split(" ")[6:])
        register = w >> 28 & 3 == 3 and w >> 24 & 1 == 0 and w >> 21 & 1
        if register and w >> 10 & 3 == 2 and rn == rm != 31:
            sets[str(rn)] = f"{twice(rng, w):x}"
        elif rn == 31 and "31" in sets and rng.random() < 0.3:
            sets["31"] = (
                f"{int(sets['31'], 16) // 16 * 16 + rng.choice([1, 2, 4, 8]):x}"
            )
        line = " ".join(line.split(" ")[:6])
        return line + "".join(f" {r}={v}" for r, v in sets.items())
    if group & 14 == 10 or rng.random() < 0.25:
        return line
    if group & 7 == 7:
        double = w >> 22 & 1
        x = rng.choice(EDGE64 if double else EDGE32)
        sign = 1 << (63 if double else 31)
        y = rng.choice([x, x ^ sign, x + 1, max(x - 1, 0), rng.choice([0, sign]), x])
        sets = {32 + 2 * rn: x, 32 + 2 * rm: y}
    else:
        top = 1 << (63 if w >> 31 else 31)
        b = rng.choice([rng.getrandbits(64), rng.choice(WORDS), rng.randrange(70)])
        number = w >> 24 & 31 == 17 or w >> 21 & 0xFF == 0xD2 and w >> 11 & 1
        if w >> 24 & 31 == 17:
            b = (w >> 10 & 0xFFF) << 12 * (w >> 22 & 1)
        elif number:
            b = rm
        edges = [0, 1, -1, top, top - 1, top + 1, -2]
        if rn in (31, rm) and not number and rng.random() < 0.7:
            # Only one operand is free.
            b = rng.choice(edges) & M64
        register = b
        b = 0 if rm == 31 and not number else second(w, b)
        a = rng.choice(
            [b, ~b, -b, b + 1, b - 1, top + b, top - b, top - 1 - b, 0, -1, top]
        )
        if top >> 31 == 1:
            a = a & 0xFFFFFFFF | rng.choice([0, rng.getrandbits(32)]) << 32
        sets = {rn: a & M64} if number else {rm: register, rn: a & M64}
    head = line.split(" ")[:6]
    # A conditional comparison or selection seldom shows much if its condition is wrong.
    condition = w >> 21 & 0xFF in (0xD2, 0xD4)
    condition = condition or group & 7 == 7 and w >> 10 & 3 in (1, 3)
    if condition and rng.random() < 0.8:
        flags = [f for f in range(16) if holds(w >> 12 & 15, f)]
        head[5] = f"{rng.choice(flags):x}"
    return " ".join(head) + "".join(f" {r}={v:x}" for r, v in sorted(sets.items()))


def write_hard(rng, count, path):
    """`count` tests at the edges for each different word of a file with vectors. The numbers of
    `tables` are those of the file, so that the output can go there."""
    words = {}
    for line in Path(path).read_text().splitlines():
        if line[0] in "GF":
            print(line)
        elif line[0] == "T":
            words.setdefault(tuple(int(x, 16) for x in line.split(" ")[1:3]))
    for off, w in words:
        for _ in range(count):
            print(hard(rng, off, w))


def edge(rng, size, w, sets, nzcv):
    # The upper half of a register is no part of a 32-bit operand.
    upper = rng.getrandbits(32) << 32 if size == 32 else 0
    text = "".join(f" {r}={v | upper:x}" for r, v in sorted(sets.items()))
    return f"T 0 {w:08x} {rng.getrandbits(32):x} 0 {nzcv:x}{text}"


def edges(rng):
    """Tests that random operands do not reach: UDIV by zero and at the limits, and ADCS and SBCS where
    only the carry in makes the carry out or the overflow."""
    free = [r for r in range(31) if r != 18]  # macOS clears X18.
    for size in (32, 64):
        ones, top = (1 << size) - 1, 1 << (size - 1)
        sf = size // 64 << 31

        udiv = sf | 0x1AC00800
        numbers = [0, 1, 5, top - 1, top, ones - 1, ones]
        for a in numbers:
            for b in [0, 0, *rng.sample(numbers[1:], 2)]:
                d, n, m = rng.sample(free, 3)
                w = udiv | m << 16 | n << 5 | d
                yield edge(rng, size, w, {n: a, m: b}, rng.getrandbits(4))
        for a in (0, 5, ones):
            d, n = rng.sample(free, 2)
            for m, k in ((31, n), (n, 31), (n, n)):  # XZR as divisor and as dividend.
                yield edge(rng, size, udiv | m << 16 | k << 5 | d, {n: a}, 0)
        for subtract in (0, 1):
            for a, b in (
                (ones, 0),
                (0, ones),
                (top, top - 1),
                (top - 1, 0),
                (0, 0),
                (5, ones - 5),
            ):
                for carry in (0, 2):
                    d, n, m = rng.sample(free, 3)
                    w = sf | subtract << 30 | 0x3A000000 | m << 16 | n << 5 | d
                    yield edge(
                        rng, size, w, {n: a, m: b ^ (ones if subtract else 0)}, carry
                    )


def more_edges(rng):
    """Tests from changed rules that no vector noticed: signs, zeros, NaNs, limits and ties."""
    free = [r for r in range(30) if r != 18]

    def line(w, **sets):
        """`w` without its registers, and values for d, n, m and a. A name with f is a V register."""
        nzcv, upper = sets.pop("nzcv", 0), sets.pop("upper", 0)
        used = dict(zip("dnma", rng.sample(free, 4), strict=True))
        for name, shift in zip("dnma", (0, 5, 16, 10), strict=True):
            if name in sets or "f" + name in sets or name == "d":
                w |= used[name] << shift if w >> shift & 31 != 31 else 0
        state = {}
        for name, v in sets.items():
            low = rng.getrandbits(64 - upper) << upper if upper else 0
            r = 32 + 2 * used[name[1]] if name[0] == "f" else used[name]
            state[r] = v & M64 >> (64 - upper if upper else 0) | low
        text = "".join(f" {r}={v:x}" for r, v in sorted(state.items()))
        return f"T 0 {w:08x} {rng.getrandbits(32):x} 0 {nzcv:x}{text}"

    for size in (32, 64):
        top, ones, sf = 1 << size - 1, (1 << size) - 1, size // 64 << 31
        u = {"upper": 32} if size == 32 else {}
        # Bit fields where the last bit is the sign, and where it is not.
        fields = [(0, 7), (0, 15), (3, 9), (9, 9), (5, size - 1), (size - 4, 6)]
        fields += [(0, 31), (31, 31)] if size == 64 else [(0, 30)]
        for op, (immr, imms) in itertools.product((0, 1, 2), fields):
            w = sf | 0x13000000 | op << 29 | size // 64 << 22 | immr << 16 | imms << 10
            for a in (1 << imms, ones ^ 1 << imms, ones):
                yield line(w, n=a, d=5, **u)
        for op, count in itertools.product(range(4), (0, 1, 31, 32, 33, 63, 64)):
            for a in (top | 5, top - 2):
                yield line(sf | 0x1AC02000 | op << 10, n=a, m=count, **u)
        for op, b in itertools.product(
            (0, 0x400, 1 << 30, 1 << 30 | 0x400), (ones, 0, 1, top)
        ):
            for nzcv in (0, 4):  # EQ
                yield line(sf | 0x1A800000 | op, n=7, m=b, nzcv=nzcv, **u)
    for op, a, b in itertools.product(
        (0x9B407C00, 0x9BC07C00), (-1, 5, 1 << 63), (-1, 7, 1 << 63)
    ):
        yield line(op, n=a, m=b)
    # AND, ORR and EOR of a number can write SP. A move of 64 bits of V clears the upper half.
    for w in (0x927CEC1F, 0x121C6C1F, 0xB27C001F, 0xD27C001F):
        yield line(w, n=0x210000004321)
    for q in (0, 1):
        n, d = rng.sample(free, 2)
        halves = f"{32 + 2 * n}={5 << 40:x} {33 + 2 * n}={7 << 40:x}"
        yield f"T 0 {q << 30 | 0x0EA01C00 | n << 16 | n << 5 | d:08x} 77 0 0 {halves}"
    # A register as offset: below zero as a word, with another upper half.
    for v, size, load, option, scaled in itertools.product(
        (0, 1), range(4), (0, 1), (2, 3, 6, 7), (0, 1)
    ):
        if v and size < 2:
            continue
        n, m, t = rng.sample(free, 3)
        index = rng.getrandbits(32) << 32 | 0xFFFFFFF8
        offset = {2: index & 0xFFFFFFFF, 6: -8}.get(option, index) << size * scaled
        base = DATA + 0x80 - offset & M64
        w = size << 30 | v << 26 | 0x38200800 | load << 22 | option << 13 | scaled << 12
        w |= m << 16 | n << 5 | t
        sets = sorted({n: base, m: index}.items())
        text = "".join(f" {r}={x:x}" for r, x in sets)
        yield f"T 0 {w:08x} {rng.getrandbits(32):x} 0 0{text}"
    # SP as the base, at a multiple of 16 and not.
    for w in (
        0xF9400000,
        0xF8408000,
        0xF8408400,
        0xF8408C00,
        0xF8606800,
        0x39400000,
        0xBD400000,
    ):
        for load, sp in itertools.product((0, 1), (0x40, 0x48, 0x41)):
            m, t = rng.sample(free, 2)
            word = w & ~(1 << 22) | load << 22 | 31 << 5 | t
            index = f" {m}=8" if w == 0xF8606800 else ""
            word |= m << 16 if index else 0
            yield f"T 0 {word:08x} {rng.getrandbits(32):x} 0 0{index} 31={DATA + sp:x}"

    for double in (0, 1):
        kind, p, bits = double << 22, 53 if double else 24, 64 if double else 32
        num = b64 if double else b32
        neg, inf = 1 << bits - 1, (1 << bits - p) - 1 << p - 1
        one, half, quiet = num(1.0), num(0.5), inf | 1 << p - 2
        u = {} if double else {"upper": 32}
        nans = [(quiet | 5, one), (one, quiet | 5), (inf | 5, one), (one, inf | 5)]
        nans += [(quiet | 5, quiet | 9), (inf | 5, inf | 9), (quiet | 5, inf | 9)]
        zeros = [(0, 0), (0, neg), (neg, 0), (neg, neg), (one, one), (one, one | neg)]
        for op, (x, y) in itertools.product(
            (0, 1, 2, 3, 8), [*nans, *zeros, (0, one | neg)]
        ):
            yield line(0x1E200800 | kind | op << 12, fn=x, fm=y, **u)
        for x, y in [*nans, *zeros]:
            yield line(0x7EA0D400 | kind, fn=x, fm=y, **u)
        order = [
            *nans,
            *zeros,
            (inf, inf),
            (neg | 1, 0),
            (one, num(2.0)),
            (num(2.0), one),
        ]
        for (x, y), signal in itertools.product(order, (0, 0x10)):
            for w, v in ((0x1E202000, {"fm": y}), (0x1E202008, {})):
                n, m = rng.sample(free, 2)
                sets = {32 + 2 * n: x, **({32 + 2 * m: y} if v else {})}
                high = 0 if double else rng.getrandbits(32) << 32
                text = "".join(f" {r}={k | high:x}" for r, k in sorted(sets.items()))
                word = w | kind | signal | n << 5 | (m << 16 if v else 0)
                yield f"T 0 {word:08x} {rng.getrandbits(32):x} 0 5{text}"
        numbers = [
            0.0,
            0.25,
            0.5,
            0.75,
            1.0,
            1.5,
            2.5,
            3.5,
            2.0**31 - 0.5,
            2.0**31,
            2.0**32,
        ]
        numbers += [2.0**31 + 0.5, 2.0**63, 2.0**64, 2.0 ** (p - 2) + 0.5]
        xs = [num(x) | sign for x in numbers for sign in (0, neg)]
        xs += [
            num(2.0**63) - 1,
            num(2.0**31) - 1,
            inf,
            inf | neg,
            inf - 1,
            quiet | 5,
            inf | 5,
            1,
        ]
        xs += [quiet | neg | 5, neg | 1]
        for x in xs:
            for op in (0, 1, 2, 3, 4 + (not double), 8, 9, 10, 11, 14, 15):
                yield line(0x1E204000 | kind | op << 15, fn=x, **u)
            for sf, mode in itertools.product((0, 1), range(4)):
                yield line(sf << 31 | 0x1E200000 | kind | mode << 19, fn=x, **u)
        # One rounding against two, and the sign of an exact zero.
        k = (p + 1) // 2 - 2
        up, down = one + (1 << k), one - (1 << k + 1)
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
        fused += [
            (0, inf, quiet | 5),
            (quiet | 5, quiet | 9, one),
            (one, one, quiet | 5),
        ]
        for o1, o0, (x, y, z) in itertools.product((0, 1), (0, 1), fused):
            yield line(0x1F000000 | kind | o1 << 21 | o0 << 15, fn=x, fm=y, fa=z, **u)
        # Integers next to the middle of two numbers, also after a rounding to binary64.
        for sf, unsigned in itertools.product((0, 1), (0, 1)):
            for a in (
                0,
                1,
                -1,
                1 << 31,
                1 << 63,
                (1 << 63) - 1,
                (1 << 54) + (1 << 30) + 1,
                (1 << 62) + (1 << 38) + 1,
                (1 << 62) + (1 << 38),
                (1 << 53) + 1,
                (1 << 24) + 1,
            ):
                yield line(sf << 31 | 0x1E220000 | kind | unsigned << 16, n=a)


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
    kinds = [*forms(), *forms(PAIRS), *forms(FUSED)]
    count = {name: 0 for name, *_ in kinds}
    other = 0
    for line in Path(path).read_text().splitlines():
        if line[0] == "T":
            w = int(line.split(" ")[2], 16)
            names = [
                name for name, value, free in kinds if w & ~free & 0xFFFFFFFF == value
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
            # `dup.2d v0, v1[0]` and the products by one element read one half of the register.
            m = re.match(r"^v\d+\[([01])\]$", t)
            reads.update([r[int(m[1])]] if m and arrangement == "2d" else r)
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
    """The vectors with one bit changed in a result or in an instruction, or without a vector."""
    lines = Path(path).read_text().splitlines()
    tests = [
        i
        for i, l in enumerate(lines)
        if l[0] == "T" and re.search(r"> \S+ \S+ \d+=", l)
    ]
    i = tests[len(tests) // 2]
    if kind == "deleted":
        del lines[i]
        return "\n".join(lines) + "\n"
    if kind == "result":
        head, value = lines[i].rsplit("=", 1)
        lines[i] = f"{head}={int(value, 16) ^ 1:x}"
    else:  # the lowest bit of the target register
        f = lines[i].split(" ")
        f[2] = f"{int(f[2], 16) ^ 1:08x}"
        lines[i] = " ".join(f)
    return "\n".join(lines) + "\n"


# The flags of CCMP and CCMN, FCCMP, and the additions and subtractions of a number and a register.
CCMP = "(cond (w.testBit 30) (subFlags x a c) (addFlags x a c (.const 0))))) <|"
FCCMP = "(floatFlags dbl (vlo n) (vlo m)))) <|\n  -- C7.2, FCSEL"
IMMEDIATE = (
    "(cond (w.testBit 30) (subFlags x a b) (addFlags x a b (.const 0)) ++ put d r)"
)
SHIFTED = "let f := cond (w.testBit 30) (subFlags x a c) (addFlags x a c (.const 0))"


def flag(rule, flags, where, r, wrong):
    """A wrong rule: another value for the flag `r` after `flags`, for some instructions."""
    new = f"({flags} ++ cond ({where}) [.set {r} ({wrong})] [])"
    return rule, rule.replace(flags, new, 1)


# name, text of a rule in AsIf/AArch64/Micro.lean, a wrong text
# Three wrong decoders, one for each way to differ: every test without a fault stops, every such test
# gets another N, and every instruction is refused. `plant` checks that it counts them apart.
DECODE = "need (Nat.beq (off % 4) 0) (decodeWord (b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3))) off)"
CONTROLS = {
    "all-other": (
        f"({DECODE}).map fun i =>\n"
        "    { i with body := i.body ++ [.set 96 (.bi .xor (.reg 96) (.const 1))] }"
    ),
    "all-stop": f"({DECODE}).map fun i => {{ i with body := .guard (.const 0) :: i.body }}",
    "all-refused": f"need (Nat.blt off 0) ({DECODE})",
}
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
    (
        "branch-sign",
        "(off n v : Nat) : Nat := (off + sx (n+2) (4*v))",
        "(off _ v : Nat) : Nat := (off + 4*v)",
    ),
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
    (
        "udiv-zero",
        "(.tr .quot (.const 0) a b)",
        "(.tr .sel (bi .eq b (.const 0)) (inv x b) (.tr .quot (.const 0) a b))",
    ),
    ("smulh", "(op (put d (bi .mulhs a b)))", "(op (put d (bi .mulhu a b)))"),
    ("unsigned", "(cond uns (.u2d w) (.i2d w))", "(.i2d w)"),
    (
        "word-result",
        "def fit (x : Bool) (a : Exp) : Exp := cond x a (zext 32 a)",
        "def fit (x : Bool) (a : Exp) : Exp := cond x a a",
    ),
    # Two binary64 numbers in a register.
    ("fadd-pair", "0x4e60d400) (each .dadd)", "0x4e60d400) (each .dsub)"),
    ("fsub-pair", "0x4ee0d400) (each .dsub)", "0x4ee0d400) (each .dadd)"),
    ("fdiv-pair", "0x6e60fc00) (each .ddiv)", "0x6e60fc00) (each .dmul)"),
    ("pair-low", "(vput d (bi o (vlo n) (vlo m))", "(vput d (bi o (vlo m) (vlo n))"),
    ("pair-high", "(bi o (vhi n) (vhi m)))", "(bi o (vhi m) (vhi n)))"),
    ("pair-lane", "(bi o (vhi n) (vhi m)))", "(bi o (vhi n) (vlo m)))"),
    ("pair-scalar", "(bi o (vhi n) (vhi m)))", "(.const 0))"),
    (
        "dup-index",
        "cond (w.testBit 20) (vhi n) (vlo n)",
        "cond (w.testBit 20) (vlo n) (vhi n)",
    ),
    ("dup-scalar", "op (vput d e e)", "op (vput d e (.const 0))"),
    ("dup-insert", "op (vput d e e)", "op (vput d e (vhi d))"),
    # These pass the first 3943 vectors. They need operands next to a carry, to an overflow or to
    # each other, or two zeros.
    ("adcs-word-carry-in", "(shr (add (add a b) k) 32))", "(shr (add a b) 32))"),
    ("csinc-wrap", "| 1 => fit x (add b (.const 1))", "| 1 => add b (.const 1)"),
    (
        "ccmp-word-equal",
        *flag(CCMP, "(subFlags x a c)", "!x && w.testBit 11", 98, "bi .ult c a"),
    ),
    ("ccmp-word-overflow", *flag(CCMP, "(subFlags x a c)", "!x", 99, ".const 0")),
    ("ccmn-overflow", *flag(CCMP, "(addFlags x a c (.const 0))", "x", 99, ".const 0")),
    ("cmp-equal", *flag(IMMEDIATE, "(subFlags x a b)", "true", 98, "bi .ult b a")),
    ("cmp-overflow", *flag(IMMEDIATE, "(subFlags x a b)", "x", 99, ".const 0")),
    (
        "cmn-overflow",
        *flag(IMMEDIATE, "(addFlags x a b (.const 0))", "true", 99, ".const 0"),
    ),
    (
        "adds-word-carry",
        *flag(SHIFTED, "(addFlags x a c (.const 0))", "!x", 98, ".const 0"),
    ),
    (
        "fccmp-zeros",
        *flag(
            FCCMP,
            "(floatFlags dbl (vlo n) (vlo m))",
            "dbl",
            97,
            "bi .eq (vlo n) (vlo m)",
        ),
    ),
    (
        "fccmp-unordered",
        *flag(
            FCCMP,
            "(floatFlags dbl (vlo n) (vlo m))",
            "dbl",
            99,
            "bi .duno (vlo m) (vlo m)",
        ),
    ),
]


# The rules of FUSED in the decoder.
FMLA_VECTOR = "(.tr .dfma (vlo n) (vlo m) (vlo d)) (.tr .dfma (vhi n) (vhi m) (vhi d))"
ELEMENT = "let half := cond (w.testBit 11) (vhi m) (vlo m)"
FMUL_ELEMENT = "(op (.set 112 half :: vput d (bi .dmul (vlo n) (.reg 112)) (bi .dmul (vhi n) (.reg 112))))"
FMLA_ELEMENT = """(op (.set 112 half :: vput d (.tr .dfma (vlo n) (.reg 112) (vlo d))
      (.tr .dfma (vhi n) (.reg 112) (vhi d))))"""
LD1R = "[.load (lane t 0) 8 (.reg n), .set (lane t 1) (vlo t), .set n (plus n 8)]"
TWICE_ROUNDED = "(bi .dadd (bi .dmul (vlo n) (vlo m)) (vlo d)) (bi .dadd (bi .dmul (vhi n) (vhi m)) (vhi d))"


# Wrong rules for FUSED. Each still decodes the instruction and gives another result.
def change(text, *pairs):
    """The text with each old part of `pairs` replaced by the new one."""
    for old, new in pairs:
        assert text.count(old) >= 1, old
        text = text.replace(old, new)
    return text


FUSED_RULES = [
    ("fmla-separate", FMLA_VECTOR, TWICE_ROUNDED),
    (
        "fmla-separate-low",
        FMLA_VECTOR,
        change(
            FMLA_VECTOR,
            (
                "(.tr .dfma (vlo n) (vlo m) (vlo d))",
                "(bi .dadd (bi .dmul (vlo n) (vlo m)) (vlo d))",
            ),
        ),
    ),
    (
        "fmla-separate-high",
        FMLA_VECTOR,
        change(
            FMLA_VECTOR,
            (
                "(.tr .dfma (vhi n) (vhi m) (vhi d))",
                "(bi .dadd (bi .dmul (vhi n) (vhi m)) (vhi d))",
            ),
        ),
    ),
    ("fmla-lane", FMLA_VECTOR, change(FMLA_VECTOR, ("(vhi m)", "(vlo m)"))),
    ("fmla-lane-n", FMLA_VECTOR, change(FMLA_VECTOR, ("(vhi n)", "(vlo n)"))),
    ("fmla-addend-lane", FMLA_VECTOR, change(FMLA_VECTOR, ("(vhi d)", "(vlo d)"))),
    (
        "fmla-addend",
        FMLA_VECTOR,
        "(.tr .dfma (vlo d) (vlo m) (vlo n)) (.tr .dfma (vhi d) (vhi m) (vhi n))",
    ),
    (
        "fmla-order",
        FMLA_VECTOR,
        "(.tr .dfma (vlo m) (vlo n) (vlo d)) (.tr .dfma (vhi m) (vhi n) (vhi d))",
    ),
    (
        "fmla-sign",
        FMLA_VECTOR,
        change(
            FMLA_VECTOR,
            ("(vlo n)", "(.un .dneg (vlo n))"),
            ("(vhi n)", "(.un .dneg (vhi n))"),
        ),
    ),
    ("fmla-width", FMLA_VECTOR, change(FMLA_VECTOR, (".dfma", ".sfma"))),
    ("fmla-scalar", FMLA_VECTOR, "(.tr .dfma (vlo n) (vlo m) (vlo d)) (.const 0)"),
    (
        "fmla-upper-kept",
        "(op (vput d " + FMLA_VECTOR + "))",
        "(op [.set (lane d 0) (.tr .dfma (vlo n) (vlo m) (vlo d))])",
    ),
    ("fmla-mul", FMLA_VECTOR, "(bi .dmul (vlo n) (vlo m)) (bi .dmul (vhi n) (vhi m))"),
    ("element-index", ELEMENT, "let half := cond (w.testBit 11) (vlo m) (vhi m)"),
    ("element-low", ELEMENT, "let half := vlo m"),
    ("element-high", ELEMENT, "let half := vhi m"),
    (
        "element-register",
        ELEMENT,
        "let half := cond (w.testBit 11) (vhi (m % 16)) (vlo (m % 16))",
    ),
    (
        "fmul-element-late",
        FMUL_ELEMENT,
        "(op (vput d (bi .dmul (vlo n) half) (bi .dmul (vhi n) half)))",
    ),
    (
        "fmul-element-each",
        FMUL_ELEMENT,
        "(op (vput d (bi .dmul (vlo n) (vlo m)) (bi .dmul (vhi n) (vhi m))))",
    ),
    (
        "fmul-element-order",
        FMUL_ELEMENT,
        "(op (.set 112 half :: vput d (bi .dmul (.reg 112) (vlo n)) (bi .dmul (.reg 112) (vhi n))))",
    ),
    ("fmul-element-add", FMUL_ELEMENT, change(FMUL_ELEMENT, (".dmul", ".dadd"))),
    ("fmul-element-div", FMUL_ELEMENT, change(FMUL_ELEMENT, (".dmul", ".ddiv"))),
    ("fmul-element-width", FMUL_ELEMENT, change(FMUL_ELEMENT, (".dmul", ".smul"))),
    (
        "fmul-element-scalar",
        FMUL_ELEMENT,
        "(op (.set 112 half :: vput d (bi .dmul (vlo n) (.reg 112)) (.const 0)))",
    ),
    (
        "fmul-element-kept",
        FMUL_ELEMENT,
        "(op [.set 112 half, .set (lane d 0) (bi .dmul (vlo n) (.reg 112))])",
    ),
    ("fmul-element-lane-n", FMUL_ELEMENT, change(FMUL_ELEMENT, ("(vhi n)", "(vlo n)"))),
    (
        "fmla-element-separate",
        FMLA_ELEMENT,
        "(op (.set 112 half :: vput d (bi .dadd (bi .dmul (vlo n) (.reg 112)) (vlo d))\n      (bi .dadd (bi .dmul (vhi n) (.reg 112)) (vhi d))))",
    ),
    (
        "fmla-element-late",
        FMLA_ELEMENT,
        "(op (vput d (.tr .dfma (vlo n) half (vlo d)) (.tr .dfma (vhi n) half (vhi d))))",
    ),
    ("fmla-element-each", FMLA_ELEMENT, "(op (vput d " + FMLA_VECTOR + "))"),
    (
        "fmla-element-order",
        FMLA_ELEMENT,
        change(
            FMLA_ELEMENT,
            ("(vlo n) (.reg 112)", "(.reg 112) (vlo n)"),
            ("(vhi n) (.reg 112)", "(.reg 112) (vhi n)"),
        ),
    ),
    (
        "fmla-element-sign",
        FMLA_ELEMENT,
        change(
            FMLA_ELEMENT,
            ("(vlo n)", "(.un .dneg (vlo n))"),
            ("(vhi n)", "(.un .dneg (vhi n))"),
        ),
    ),
    ("fmla-element-width", FMLA_ELEMENT, change(FMLA_ELEMENT, (".dfma", ".sfma"))),
    (
        "fmla-element-scalar",
        FMLA_ELEMENT,
        "(op (.set 112 half :: vput d (.tr .dfma (vlo n) (.reg 112) (vlo d)) (.const 0)))",
    ),
    (
        "fmla-element-kept",
        FMLA_ELEMENT,
        "(op [.set 112 half, .set (lane d 0) (.tr .dfma (vlo n) (.reg 112) (vlo d))])",
    ),
    ("fmla-element-addend", FMLA_ELEMENT, change(FMLA_ELEMENT, ("(vhi d)", "(vlo d)"))),
    ("ld1r-base", LD1R, "[.load (lane t 0) 8 (.reg n), .set (lane t 1) (vlo t)]"),
    ("ld1r-base-16", LD1R, change(LD1R, ("(plus n 8)", "(plus n 16)"))),
    (
        "ld1r-before",
        LD1R,
        "[.set n (plus n 8), .load (lane t 0) 8 (.reg n), .set (lane t 1) (vlo t)]",
    ),
    ("ld1r-width", LD1R, change(LD1R, ("(lane t 0) 8", "(lane t 0) 4"))),
    (
        "ld1r-upper-zero",
        LD1R,
        change(LD1R, ("(lane t 1) (vlo t)", "(lane t 1) (.const 0)")),
    ),
    ("ld1r-upper-kept", LD1R, "[.load (lane t 0) 8 (.reg n), .set n (plus n 8)]"),
    (
        "ld1r-pair",
        LD1R,
        "[.load (lane t 0) 8 (.reg n), .load (lane t 1) 8 (plus n 8), .set n (plus n 8)]",
    ),
    ("ld1r-sp", "(op (checked n ++ " + LD1R, "(op (" + LD1R),
]
RULES += FUSED_RULES


def rule(name):
    """One file with the decoder, where a rule is wrong, and tests/isa/ArmMicro.lean."""
    source = Path("AsIf/AArch64/Micro.lean").read_text()
    source = source[
        source.index("\n") + 1 : source.index("/-! The flags are those of the manual")
    ]
    if name != "none":
        rules = [*RULES, *((n, DECODE, new) for n, new in CONTROLS.items())]
        old, new = next((o, n) for r, o, n in rules if r == name)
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


def pinned(data):
    """Whether this is the archive, by its hash."""
    return hashlib.sha256(data).hexdigest() == SHA


def pins():
    """How many answers of `pinned` are wrong: it has to take the archive, and no changed one."""
    data = ARCHIVE.read_bytes()
    lines = data.splitlines(keepends=True)
    missed = not pinned(data)
    print(f"{'MISSED' if missed else 'ok'} archive: SHA-256 {SHA[:8]}")
    for name, text in {
        "without its last vector": lines[:-1],
        "with a vector twice": [*lines, lines[-1]],
    }.items():
        bad = pinned(b"".join(text))
        missed += bad
        print(f"{'MISSED' if bad else 'ok'} archive {name}: refused")
    return missed


VECTOR_EDITS = ("vector-result", "vector-word", "vector-deleted")


def trials(names=None):
    """An omitted filter means the full plan. An explicit filter must select work."""
    plan = ["none", *VECTOR_EDITS, *CONTROLS, *(n for n, _, _ in RULES)]
    if len(RULES) != 112 or len(plan) != 119 or len(plan) != len(set(plan)):
        raise ValueError("incomplete or duplicate Arm rule inventory")
    if names is None:
        return plan
    if not names or len(names) != len(set(names)) or set(names) - set(plan):
        raise ValueError(f"empty, repeated or unknown Arm trials: {names}")
    return [name for name in plan if name in names]


def inventory(vectors):
    rows = [s for s in vectors.splitlines() if s.startswith("T ")]
    words = {int(s.split()[2], 16) for s in rows}
    return rows, len(words), sum(s.endswith(" > fault") for s in rows)


def outcome(name, counts, run):
    """Check the whole summary, status and first twenty examples printed by ArmMicro.check."""
    rows, words, faults = counts
    total = len(rows)
    lines = [s for s in run.stdout.splitlines() if not s.startswith("#")]
    if not total or run.returncode != int(name != "none") or run.stderr:
        raise ValueError("unexpected status or diagnostics")
    if name == "vector-deleted" and (
        not lines or lines.pop() != f"{total} tests, and not the number in the file"
    ):
        raise ValueError("missing wrong-count diagnostic")
    if (
        len(lines) < 2
        or lines[-2] != f"{total} vectors, {words} different words, {faults} faults"
    ):
        raise ValueError("wrong vector inventory")
    m = re.fullmatch(
        r"([0-9]+) different: ([0-9]+) another result, ([0-9]+) stops, ([0-9]+) refused",
        lines[-1],
    )
    if not m:
        raise ValueError("missing difference counts")
    bad, *ways = map(int, m.groups())
    if bad != sum(ways) or bad > total or ways[0] > total - faults:
        raise ValueError("inconsistent difference counts")
    # Examples must be a subsequence of the input. A second totals block
    # or a Lean error cannot stand in for a vector and a reason.
    shown = [0, 0, 0]
    remaining = iter(rows)
    for vector, reason in zip(lines[:-2:2], lines[1:-2:2], strict=True):
        if (
            not vector.startswith("DIFFERENT ")
            or vector.removeprefix("DIFFERENT ") not in remaining
        ):
            raise ValueError("unexpected Arm replay output")
        fault = vector.endswith(" > fault")
        if reason.startswith("  model ") and not fault:
            shown[0] += 1
        elif (fault and reason.startswith("  hardware ")) or (
            not fault and reason == "  the model faults"
        ):
            shown[1] += 1
        elif reason == "  refused":
            shown[2] += 1
        else:
            raise ValueError("unrecognized Arm difference")
    if sum(shown) != min(bad, 20) or any(a > b for a, b in zip(shown, ways)):
        raise ValueError("inconsistent difference examples")
    went = total - faults
    if name in CONTROLS and not (faults and went):
        raise ValueError("Arm controls require both faults and results")
    expected = {
        "none": [0, 0, 0],
        "vector-deleted": [0, 0, 0],
        "vector-result": [1, 0, 0],
        "vector-word": [1, 0, 0],
        "all-other": [went, 0, 0],
        "all-stop": [0, went, 0],
        "all-refused": [0, 0, total],
    }
    if name in expected and ways != expected[name]:
        raise ValueError("wrong effect of control")
    if not bad and name not in ("none", "vector-deleted"):
        raise ValueError("wrong effect of planted change")
    return ways


def plant(path, names, jobs):
    """Replay each requested control and require its own diagnostic."""
    selected = trials(names)
    jobs = min(jobs, int(os.environ.get("LEAN_NUM_THREADS", jobs)))
    if jobs < 1:
        raise ValueError("Arm replay needs a positive worker budget")
    if Path(path).resolve() == ARCHIVE.resolve() and pins():
        return 1
    vectors = Path(path).read_text()
    counts = inventory(vectors)
    right = rule("none")
    with tempfile.TemporaryDirectory() as tmp:

        def run(name):
            sample = (
                mutate(name.removeprefix("vector-"), path)
                if name in VECTOR_EDITS
                else vectors
            )
            lean = right if name == "none" or name in VECTOR_EDITS else rule(name)
            program = Path(tmp) / f"{name}.lean"
            data = Path(tmp) / f"{name}.vectors"
            program.write_text(lean)
            data.write_text(sample)
            r = subprocess.run(
                ["lake", "env", "lean", "--run", program, "check", data],
                env=dict(os.environ, LEAN_NUM_THREADS="1"),
                capture_output=True,
                text=True,
                check=False,
            )
            return name, inventory(sample) if name in VECTOR_EDITS else counts, r

        missed = 0
        # A deleted vector fails by count alone, outside these three categories.
        by = {"another result": 0, "a stop": 0, "a refusal": 0}
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            for planned, (name, inputs, r) in zip(
                selected, pool.map(run, selected), strict=True
            ):
                if planned != name:
                    raise ValueError(f"expected {planned}, got {name}")
                if len(inputs[0]) != len(counts[0]) - (name == "vector-deleted"):
                    raise ValueError("wrong number of input vectors")
                try:
                    ways = outcome(name, inputs, r)
                except ValueError as e:
                    print(
                        f"MISSED {name}: {e}\n{(r.stdout + r.stderr)[-2000:]}",
                        flush=True,
                    )
                    missed += 1
                    continue
                if name not in CONTROLS and any(ways):
                    by[next(w for w, n in zip(by, ways) if n)] += 1
                print(
                    f"ok {name}: {ways[0]} another result, "
                    f"{ways[1]} stops, {ways[2]} refused",
                    flush=True,
                )
        planted = [name for name in selected if name != "none" and name not in CONTROLS]
        print(f"{len(planted)} planted defects, {missed} missed")
        print("found by " + ", ".join(f"{w}: {n}" for w, n in by.items()))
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
            "hard",
            "cases",
            "missing",
            "edges",
            "pairs",
            "fused",
            "beside",
            "shapes",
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
    if o.command in ("forms", "words", "vectors", "near", "cases", "edges", "modes"):
        print(*tables(rng), sep="\n")
    if o.command == "vectors":
        write_vectors(rng, o.n, *o.files)
    elif o.command == "forms":
        write_forms(rng, o.n)
    elif o.command == "words":
        write_words(rng, o.n, o.files)
    elif o.command == "near":
        write_near(rng, o.n)
    elif o.command == "hard":
        write_hard(rng, o.n, *o.files)
    elif o.command == "cases":
        write_cases(rng, o.n)
    elif o.command == "missing":
        missing(*o.files)
    elif o.command == "edges":
        print(*edges(rng), *more_edges(rng), sep="\n")
    elif o.command == "pairs":
        write_pairs(rng, o.n, *o.files)
    elif o.command == "fused":
        write_fused(rng, o.n, *o.files)
    elif o.command == "beside":
        write_beside(rng, *o.files)
    elif o.command == "shapes":
        write_shapes(rng, o.n, *o.files)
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
        if not o.files:
            a.error("plant requires a vector file")
        return 1 if plant(o.files[0], o.files[1:] or None, o.j) else 0
    else:
        print(rule(*o.files))
    return 0


if __name__ == "__main__":
    sys.exit(main())
