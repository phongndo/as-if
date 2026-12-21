"""Portable exact tests and optional physical replay. No network access."""

import argparse
import hashlib
import struct
import subprocess
from pathlib import Path

import ggml_probe
from q8_ref import encode, reference
from state import require
from test_state import rejects

SHA = "529e78644a7741b58f60c50d67cc4a8295e0a8ab55e8b28a4dc6583b73c6d08f"
INPUT = "7aeb6e4c3face46b0ad9a462fda87921f71d36379bb364ed94744b892a3c7bc2"
LIBRARY = (
    "a4123961eed595f6c834405e2555ec37242ff81024215cc328ff775182a997e5",
    "f1b44e8613f9c69e4789971eca41397596ff59c4dde9cf971dd16418d1c54631",
)


def packet(w, x):
    b = len(x) // 17
    return struct.pack("<II", len(w) // (9 * b), b) + w + x


def quant_cases():
    for name, data, w in ggml_probe.cases():
        for direct in (False, True):
            q = encode(data, direct)
            if name == "inverse":
                first = struct.pack("<Hbb", 0x2D8B, 127, int(direct))
                require(q == first + bytes(64), "two RN divisions")
                z = 0x3DB16000 if direct else 0
                expect = struct.pack("<II", z, z)
            else:
                expect = struct.pack("<II", 0, 0x3A800000)
                require(
                    q
                    == struct.pack(
                        "<H32bH32b",
                        0x3C00,
                        127,
                        *([0] * 15),
                        1,
                        *([0] * 15),
                        0x3C00,
                        127,
                        *([0] * 31),
                    ),
                    "exact codes",
                )
            require(reference(w, q) == expect, (name, direct))
            yield f"{name}-{int(direct)}", w * 16, q


def synthetic():
    yield from quant_cases()
    for i, (rows, n) in enumerate(
        ((16, 1), (32, 2), (48, 5), (16, 18), (16, 36), (32, 64))
    ):
        stream = iter(hashlib.shake_128(bytes([i])).digest(36 * rows * n + 34 * n))
        w = bytearray()
        for b in range(rows * n):
            w.extend((4 * b + k) % 127 for k in range(4))
            w.extend(next(stream) for _ in range(32))
        x = bytearray()
        extremes = (0, 1, 0x3FF, 0x400, 0x7BFF, 0x3C00)
        for b in range(2 * n):
            h = (
                extremes[(b + i) % len(extremes)]
                if b < 8
                else (256 * next(stream) + next(stream)) % 0x7C00
            )
            x.extend(struct.pack("<H", h))
            x.extend((next(stream) % 255 - 127) & 255 for _ in range(32))
        yield f"mixed-{n}", bytes(w), bytes(x)
    for code in (7, 15):
        w = (bytes([126] * 4) + bytes([code * 17] * 32)) * 64 * 16
        x = (b"\xff\x7b" + bytes([127] * 32)) * 128
        yield f"maximum-{code}", w, x


# Direct mode sends each complete native result twice, first unaligned
# and then adjacent to the protected page. The packed Arm result comes
# first and the packed x86 result last.
DIRECT_VARIANTS = 10


def output(expected, direct):
    if not direct:
        return expected
    mid = len(expected) // 2
    return expected[:mid] + expected[mid:] * (2 * DIRECT_VARIANTS + 1)


def check_output(data, expected, name, direct):
    require(data == output(expected, direct), ("wrong result or missing path", name))


def check_scales(data, mode):
    suffix = " expanded=64503808" if mode == "direct" else ""
    require(
        data == f"NV Q8 {mode} scale pairs=4031488{suffix}\n".encode(),
        "mode or scale coverage",
    )


def driver(exe, w, x, expected, name, direct=False):
    r = subprocess.run([exe], input=packet(w, x), capture_output=True, check=False)
    if r.returncode or r.stderr:
        raise ValueError(("driver failed", name, r.returncode, r.stderr[:200]))
    check_output(r.stdout, expected, name, direct)


def controls(exe, direct):
    w, x = next(iter(quant_cases()))[1:]
    data = packet(w, x)
    for case, bad in (
        ("tail", data + b"x"),
        ("short", data[:-1]),
        ("rows", b"\x0f" + data[1:]),
        ("zero", bytes(4) + data[4:]),
        ("blocks", data[:4] + bytes(4) + data[8:]),
    ):
        reject(exe, case, bad)
    for bad in (127, 128, 255):
        t = w[:-33] + bytes([bad]) + w[-32:]
        rejects(reference, t, x)
        reject(exe, "weight", packet(t, x))
    for val in (0x7C00, 0x7C01, 0x8000, 0xFFFF):
        t = x[:34] + struct.pack("<H", val) + x[36:]
        rejects(reference, w, t)
        reject(exe, "scale", packet(w, t))
    t = x[:-1] + b"\x80"
    rejects(reference, w, t)
    reject(exe, "-128", packet(w, t))
    answer = reference(w, x)
    # Run the wire checks even on portable hosts. Returning only the
    # packed answers used to satisfy the direct-mode reader.
    rejects(check_scales, b"NV Q8 direct scale pairs=4031488\n", "direct")
    rejects(check_output, answer, answer, "packed only", True)
    both = output(answer, True)
    n = len(answer) // 2
    rejects(check_output, both[:-n], answer, "one missing", True)
    rejects(check_output, both + both[-n:], answer, "duplicate result", True)
    for i in range(n, len(both) - n, n):
        bad = both[:i] + bytes([both[i] ^ 1]) + both[i + 1 :]
        rejects(check_output, bad, answer, "changed direct result", True)
    rejects(
        driver,
        exe,
        w,
        x,
        answer[:-1] + bytes([answer[-1] ^ 1]),
        "wrong last byte",
        direct,
    )


def reject(exe, case, payload):
    r = subprocess.run([exe], input=payload, capture_output=True, check=False)
    require(
        r.returncode == 2 and not r.stdout and r.stderr.startswith(b"NV Q8 failed"),
        case,
    )


def physical(exe, paths, direct):
    inp, a, b = (f.read_bytes() for f in paths)
    for data, sha in zip((inp, a, b), (INPUT, *LIBRARY), strict=True):
        require(hashlib.sha256(data).hexdigest() == sha, "physical digest")
    off = 0
    for w, vectors in ggml_probe.batches(inp):
        counts = []
        for raw in vectors:
            x = encode(raw, False)
            n = len(x)
            require(
                x == encode(raw, True) == a[off : off + n] == b[off : off + n],
                "physical codes",
            )
            off += n
            arm, amd = (t[off : off + 9216] for t in (a, b))
            off += 9216
            require(len(arm) == len(amd) == 9216, "dot length")
            counts.append(
                sum(
                    l != r
                    for l, r in zip(
                        struct.iter_unpack("<I", arm),
                        struct.iter_unpack("<I", amd),
                        strict=True,
                    )
                )
            )
            driver(exe, w, x, arm + amd, "physical", direct)
        print("GGML physical raw differences", len(vectors[0]) // 4, counts)
    require(off == len(a) == len(b), "physical length")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("portable", "vnni", "direct"))
    p.add_argument("exe", type=Path)
    p.add_argument("--physical", nargs=3, type=Path, metavar=("BATCH", "APPLE", "AMD"))
    a = p.parse_args()
    r = subprocess.run([a.exe, "scales"], capture_output=True, check=True)
    direct = a.mode == "direct"
    require(not r.stderr, "scale driver diagnostics")
    check_scales(r.stdout, a.mode)
    check = hashlib.sha256()
    for name, w, x in synthetic():
        expected = reference(w, x)
        check.update(name.encode() + packet(w, x) + expected)
        driver(a.exe, w, x, expected, name, direct)
    controls(a.exe, direct)
    require(check.hexdigest() == SHA, ("coverage", check.hexdigest()))
    if a.physical:
        physical(a.exe, a.physical, direct)
    print(f"NV Q8 {a.mode} exact trees and 4031488 scale pairs {SHA}")


if __name__ == "__main__":
    main()
