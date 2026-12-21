"""Send bounded, length-checked exact fixtures to one compiled NVFP4 driver."""

import argparse
import hashlib
import struct
import subprocess
from pathlib import Path

from nv_reference import SHA256, cases, reference


def packet(w, x):
    counts, words = reference(w, x)
    r = len(counts)
    data = struct.pack("<II", r, len(x) // 9) + w + x
    return data + struct.pack(f"<{r}q{r}I", *counts, *words), counts, words


def invoke(driver, payload, mode, case):
    proc = subprocess.run([driver], input=payload, capture_output=True, check=False)
    rows, blocks = struct.unpack_from("<II", payload)
    # Two bits per path, with and without the integer output. All ten
    # invocations must complete. The invalid mode never writes, and
    # forced narrow must also reject when its range check fails.
    suffix = (" 3fff3", " 3ffff") if mode == "vnni" else ("", "")
    valid = [f"{mode} {rows} {blocks} {n}{suffix[n]}\n".encode() for n in (0, 1)]
    if proc.returncode or proc.stderr or proc.stdout not in valid:
        raise ValueError((case, proc.returncode, proc.stdout[:256], proc.stderr[:512]))
    return valid.index(proc.stdout)


def negatives(driver, data, mode):
    rows, blocks = struct.unpack_from("<II", data)

    def corrupt(i):
        return data[:i] + bytes([data[i] ^ 1]) + data[i + 1 :]

    # Last word, last integer sum (lost by rounding), invalid final scale,
    # short packet and extra bytes. Require the intended rejection.
    end = 8 + 9 * blocks * rows
    for bad, error in (
        (corrupt(len(data) - 4), b"bits ==" if mode == "vnni" else b"rounded("),
        (corrupt(len(data) - 4 * rows - 8), b"z == expected"),
        (data[: end - 9] + b"\xff" + data[end - 8 :], b"asif_nv_pack("),
        (data[:-1], b"fread("),
        (data + b"\x00", b"getchar()"),
    ):
        p = subprocess.run([driver], input=bad, capture_output=True, check=False)
        if p.returncode != 1 or p.stdout or error not in p.stderr:
            raise ValueError(
                ("unexpected mutation response", error, p.returncode, p.stderr[:256])
            )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("portable", "vnni"))
    p.add_argument("driver", type=Path)
    args = p.parse_args()
    binary = args.driver.resolve(strict=True)
    seen = set()
    rows = narrow = 0
    coverage = hashlib.sha256(b"nv-reference-v1\0")
    selection = hashlib.sha256()
    for name, w, x in cases():
        data, counts, words = packet(w, x)
        r = len(counts)
        if name in seen:
            raise ValueError(name)
        seen.add(name)
        coverage.update(struct.pack("<IIII", len(name), len(w), len(x), r))
        coverage.update(name.encode("ascii") + w + x)
        for c, v in zip(counts, words, strict=True):
            coverage.update(struct.pack("<qI", c, v))
        small = invoke(binary, data, args.mode, name)
        selection.update(bytes([small]))
        narrow += small
        rows += r
        if name == "fp64-76":
            negatives(binary, data, args.mode)
    coverage.update(struct.pack("<I", len(seen)))
    if coverage.hexdigest() != SHA256 or (len(seen), rows, narrow) != (88, 1664, 34):
        raise ValueError(("incomplete coverage", rows, narrow))
    print(
        f"NVFP4 {args.mode} cases={len(seen)} rows={rows} narrow={narrow} selection={selection.hexdigest()}"
    )


if __name__ == "__main__":
    main()
