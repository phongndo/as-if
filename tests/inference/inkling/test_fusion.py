"""A three-product cancellation that detects FMA order and contraction."""

import argparse
import hashlib
import shutil
import struct
from pathlib import Path

import ggml_probe
from q8_ref import encode, reference
from state import require

LIBS = {
    "amd": (
        "libggml-cpu-zen4.so",
        "4d3ca8ed63e17340d8bd2364b5819a5e6598d50960b5c801dc86ef382a56e857",
    ),
    "apple": (
        "libggml-cpu-apple_m4.so",
        "55da8817408eeb8866a1ead4f40c675d264eb3759f215b2b8f5c96334385f5d7",
    ),
}


def cases():
    # As integers in units of 2**(k+j-34). The second product ties
    # halfway between two floats. Its even neighbor cancels the first.
    require(12 * 87 * 11 * 1461 == 16778124, "first term")
    require((101 + 12 * 127) * 7 * 1475 == 16778125, "second group")
    for k in range(30):
        for j in range(15 if k else 1):
            for neg in (0, 8):
                # Each half is normal. For k > 0, normalize both E4M3FN
                # scales by transferring one factor of two from half B.
                a, b = 1461 + 1024 * k, 1475 + 1024 * max(k - 1, 0)
                w = bytearray(36)
                w[0], w[2] = 11 + 8 * j, 14 + 8 * j if k else 7
                w[4], w[20], w[21] = 15 ^ neg, 1 ^ neg, 7 ^ neg
                x = bytearray(68)
                struct.pack_into("<H", x, 0, a)
                struct.pack_into("<H", x, 34, b)
                # A zero weight pairs with code 127 in the first half.
                x[2], x[33], x[36], x[37] = 87, 127, 101, 127
                expect = ((93 + k + j) << 23) | (neg << 28)
                for swap in (False, True):
                    if swap:
                        w[0], w[2] = w[2], w[0]
                        w[4:20], w[20:36] = w[20:36], w[4:20]
                        x[:34], x[34:] = x[34:], x[:34]
                    values = [
                        h * q
                        for h, *codes in struct.iter_unpack("<e32b", x)
                        for q in codes
                    ]
                    source = struct.pack("<64f", *values)
                    answer = struct.pack("<II", 0, 0 if swap else expect)
                    yield (k, j, neg, swap), source, bytes(w), bytes(x), answer


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--physical", choices=LIBS)
    p.add_argument("--driver", type=Path)
    a = p.parse_args()
    h = hashlib.sha256()
    count = called = 0
    lib = None
    if a.physical:
        exe = shutil.which("llama-cli")
        if exe is None:
            raise FileNotFoundError("llama-cli")
        filename, digest = LIBS[a.physical]
        path = Path(exe).resolve().with_name(filename)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, filename)
        lib = ggml_probe.Library(path)
        print(a.physical, filename, digest)
    for case, source, w, x, answer in cases():
        require(encode(source, False) == x == encode(source, True), ("encode", case))
        require(reference(w, x) == answer, ("dot", case))
        if lib:
            q = lib.convert(source)
            require(q == x, ("physical encoder", case))
            expected = answer[4:] if a.physical == "amd" else answer[:4]
            require(lib.project(w, q) == expected, ("physical dot", case))
        if a.driver and (case[:2] in ((0, 0), (7, 6), (29, 14))):
            from test_q8 import driver

            driver(
                a.driver,
                w * 16,
                x,
                answer[:4] * 16 + answer[4:] * 16,
                case,
                direct=True,
            )
            called += 1
        h.update(source + w + x + answer)
        count += 1
    require(count == 1744 and called == (12 if a.driver else 0), "coverage")
    require(
        h.hexdigest()
        == "bb0c5e936fe06260f050fc90a557ccb83dfc622e83a45461ce13429875c90c30",
        "fixture identity",
    )
    print("NV Q8 fusion", count, called, h.hexdigest())


if __name__ == "__main__":
    main()
