"""Reproducible input selection. Candidate outputs never enter the oracle."""

import argparse
import hashlib
import re
import struct
import sys
from pathlib import Path

SOURCE = Path("kernels/x86_64/math_core_cr.h")
FUNCTIONS = re.findall(
    r"FUNCTION\((\w+)\)", Path("tests/oracle/functions.inc").read_text()
)
ALIASES = {"NDTRI": "normcdfinvf", "NORM_PDF": "norm_pdf_f"}


def corrections(source):
    tables = re.findall(
        r"static const uint32_t ASIF_HARD_(\w+)\[(\d+)\]\[2\]\s*=\s*\{(.*?)\};",
        source,
        re.DOTALL,
    )
    if len(tables) != source.count("static const uint32_t ASIF_HARD_"):
        raise ValueError("unparsed correction table")
    for key, size, body in tables:
        name = ALIASES.get(key, key.lower() + "f")
        pairs = re.findall(r"\{\s*0x([\da-fA-F]+)u?\s*,\s*0x([\da-fA-F]+)u?\s*\}", body)
        inputs = [int(x, 16) for x, _ in pairs]
        if (
            name not in FUNCTIONS
            or len(inputs) != int(size)
            or len(set(inputs)) != len(inputs)
        ):
            raise ValueError((name, size, len(inputs)))
        for word, output in pairs:
            yield name, int(word, 16), int(output, 16)


def bits(value):
    return struct.unpack(">I", struct.pack(">f", value))[0]


def corpus(samples):
    source = SOURCE.read_text()
    if set(re.findall(r"static inline float as_if_(\w+)_cr\(", source)) != set(
        FUNCTIONS
    ):
        raise ValueError("function manifest and scalar header disagree")
    selected = {name: set() for name in FUNCTIONS}

    def neighbors(name, word):
        for delta in (-1, 0, 1):
            for sign in (0, 0x80000000):
                selected[name].add(((word + delta) & 0xFFFFFFFF) ^ sign)

    for name, word, _ in corrections(source):
        neighbors(name, word)
        if name == "softplusf":
            neighbors("logsigmoidf", word)
        if name == "expm1f":
            neighbors("eluf", word)
    neighbors("acospif", 0x3F019994)
    # Sine cut witnesses, significand shifts and proof intervals.
    for x in (
        0x003F054E,
        0x00839C0D,
        5340354,
        10680708,
        0x33000000,
        0x33800000,
        0x33A7D8C0,
        0x33FC1538,
    ):
        neighbors("sinpif", x)
        neighbors("cospif", x)
    for name in ("k0ef", "k1ef"):
        for base in (0x5798825D, 0x581BFFA4):
            for word in range(base, 0x7F800000, 1 << 24):
                neighbors(name, word)
    # The scaled I functions have exceptional mantissas outside their
    # dictionaries. Exercise both signs at every admitted exponent.
    for name, base in (("i0ef", 0x56D36D77), ("i1ef", 0x58D36D77)):
        for word in range(base, 0x7F800000, 1 << 24):
            neighbors(name, word)
    for name, word in (
        ("exp2m1f", 0x41C80000),
        ("softplusf", 0x39EA41D0),
        ("logsigmoidf", 0xB9EA41D0),
        ("mishf", 0xB3A00000),
        ("normcdff", 0x33A06C99),
        ("normcdff", 0xB3206C99),
        ("normcdfinvf", 0x34378022),
        ("erfcxf", 0x4A4ECF8B),
        ("logndtrf", 0xCB000800),
        ("logerfcf", 0x4B000800),
        ("logndtrf", 0xDFB504F3),
        ("trigammaf", 0x500005A7),
        ("dawsnf", 0x4680057B),
        ("e1ef", 0x4C0005A9),
        ("lambert_w0f", 0xBEBC5AB2),
    ):
        neighbors(name, word)
    # For 30 <= |x| < 34, exp(-|x|) < 27/2^48. Only reciprocals
    # within this relative distance of the midpoint below can change.
    for word in range(0x41F00000, 0x42080000):
        m = (word & 0x7FFFFF) + (1 << 23)
        r = ((1 << 48) // m + 1) // 2
        if (1 << 48) - (2 * r - 1) * m <= 27:
            neighbors("exprelf", word)
    for name, values in selected.items():
        for word in (
            0,
            2,
            0x400000,
            0x800000,
            0x1000000,
            0x7F800000,
            0x7FC00000,
            0x7FA12345,
        ):
            neighbors(name, word)
        for value in (
            0.25,
            0.5,
            1,
            1.5,
            2,
            3,
            5,
            6,
            10,
            12,
            14,
            20,
            88,
            104,
            128,
            150,
            256,
        ):
            neighbors(name, bits(value))
        for e in range(1, 255):
            neighbors(name, e << 23)
        for i in range(samples):
            data = hashlib.sha256(f"as-if-1/{name}/{i}".encode()).digest()
            values.add(int.from_bytes(data[:4], "big"))
        for word in sorted(values):
            yield f"{name} {word:08x}\n".encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=32)
    args = parser.parse_args()
    digest = hashlib.sha256()
    for line in corpus(args.samples):
        sys.stdout.buffer.write(line)
        digest.update(line)
    print(f"input sha256={digest.hexdigest()}", file=sys.stderr)
