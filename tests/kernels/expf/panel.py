"""Rotate difficult inputs through every lane in arrays of varying length."""

import hashlib
import struct
import subprocess
import sys

import design
import generate

SPECIAL = {
    0x4202422F: 0x56FC9F1C,
    0xC27C65D9: 0x11FA2993,
    0xBE000000: 0x3F61EB51,
    0xBE3C5000: 0x3F54FF41,
    0x3E000230: 0x3F910B52,
}


def cases():
    points = {
        u
        for rows in design.sites(design.HERE / "sites.txt").values()
        for u, _, _ in rows
    }
    points.update(SPECIAL)
    points.update(
        u | sign
        for sign in (0, 1 << 31)
        for u in (
            0,
            1,
            0x007FFFFF,
            0x00800000,
            0x32800000,
            0x33000000,
            0x42B17218,
            0x42AEAC50,
            0x42CFF1B5,
            0x42D20000,
            0x43000000,
            0x7F7FFFFF,
            0x7F800000,
            0x7F800001,
            0x7FBFFFFF,
            0x7FC00001,
            0x7FFFFFFF,
        )
    )
    table = {}
    for u in sorted(points):
        a, b = max(0, u - 2), min(2**32, u + 3)
        data = subprocess.check_output([generate.PROGRAM, f"{a:x}", f"{b:x}"])
        for i, t in enumerate(struct.unpack(f"<{b - a}I", data), a):
            table[i] = t
    ordered = sorted(table, key=lambda x: (x * 0x9E3779B1) & 0xFFFFFFFF)
    ordered += ordered[: (-len(ordered)) % 16]
    # Rotate every word through all lanes. The short prefix also forces a
    # final partial block and includes both glibc dispatch discrepancies.
    panel = list(SPECIAL) + ordered[: 16 - len(SPECIAL)]
    for i in range(16):
        panel += ordered[i:] + ordered[:i]
    return panel, table


def validate(panel, table, data):
    start = 0
    for base in range(0, len(panel), 256):
        block = panel[base : base + 256]
        n = len(block)
        for method in range(14):
            words = struct.unpack_from(f"<{n}I", data, start)
            start += 4 * n
            if method == 0:
                first = words
            if method == 1 and words != first:
                raise ValueError("host kernels differ")
            for u, y in zip(block, words, strict=True):
                t = table[u]
                if (
                    method >= 2
                    or (u & 0x7FFFFFFF) >= 0x7F800000
                    or not (u & 0x7FFFFFFF)
                ):
                    if y != t:
                        raise ValueError(
                            f"MPFR input={u:08x} method={method} {y:08x} != {t:08x}"
                        )
                elif abs(y - t) > 1 or (u in SPECIAL and y != SPECIAL[u]):
                    raise ValueError(f"host control input={u:08x} method={method}")
    if start != len(data):
        raise ValueError("extra data")


def main():
    panel, table = cases()
    payload = struct.pack(f"<{len(panel)}I", *panel)
    raw = subprocess.check_output([sys.argv[1]], input=payload)
    validate(panel, table, raw)
    if (
        hashlib.sha256(raw).hexdigest()
        != "4692a64b882f245f0e01793d15f728fb1c2569019404d81fab319f23b8485f6d"
    ):
        raise ValueError("changed panel output")
    print(
        f"Exponential x86 panel {len(panel)} inputs sha256={hashlib.sha256(raw).hexdigest()}"
    )


if __name__ == "__main__":
    main()
