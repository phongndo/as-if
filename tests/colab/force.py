"""Private T4 run with whole-frame hashes and reproducible boundary samples."""

import json
import math
import struct
import subprocess
import sys
import time
from pathlib import Path

import t4


def summarize(data):
    cursor = 0

    def take(n):
        nonlocal cursor
        chunk = data[cursor : cursor + n]
        if len(chunk) != n:
            raise ValueError("short force record")
        cursor += n
        return chunk

    records = []
    for seed in (11, 29, 47):
        for n, tile, unroll in (
            (4096, 128, 4),
            (20480, 128, 4),
            (40960, 128, 4),
            (20480, 256, 8),
        ):
            if struct.unpack("<4I", take(16)) != (n, tile, unroll, seed):
                raise ValueError("force frame order")
            inputs = take(n * 16)
            exact = take(n * 12)
            approx = take(n * 12)
            # These are diagnostics only. The weaker arm never enters a
            # same-contract ratio, even when a sampled row happens to agree.
            wrong, max_error = 0, 0.0
            for (a,), (b,) in zip(
                struct.iter_unpack("<f", exact),
                struct.iter_unpack("<f", approx),
                strict=True,
            ):
                if not math.isfinite(a) or not math.isfinite(b):
                    raise ValueError("nonfinite force")
                wrong += struct.pack("<f", a) != struct.pack("<f", b)
                max_error = max(max_error, abs(a - b))
            indices = (
                0,
                1,
                2,
                31,
                32,
                63,
                127,
                128,
                129,
                255,
                256,
                257,
                n // 2 - 1,
                n // 2,
                n - 2,
                n - 1,
            )
            records.append(
                {
                    "n": n,
                    "tile": tile,
                    "unroll": unroll,
                    "seed": seed,
                    "input_sha256": t4.digest(inputs),
                    "direct_sha256": t4.digest(exact),
                    "raw_sha256": t4.digest(approx),
                    "raw_wrong": wrong,
                    "raw_max_abs": max_error,
                    "sample": [exact[12 * i : 12 * i + 12].hex() for i in indices],
                }
            )
    if cursor != len(data):
        raise ValueError("extra force frame bytes")
    return (json.dumps(records, sort_keys=True, indent=1) + "\n").encode()


def main():
    dest = Path(sys.argv[1])
    print("python", sys.version)
    t4.identify()
    start = time.perf_counter()
    t4.build(dest, "force.cu", "force")
    print("built", time.perf_counter() - start, flush=True)
    try:
        subprocess.run(["./force"], check=True, timeout=240)
        t4.export(
            dest, "force-output", summarize(Path("force-vectors.bin").read_bytes())
        )
    finally:
        for name in ("force-check", "force-times"):
            path = Path(name + ".csv")
            if path.exists():
                t4.export(dest, name, path.read_bytes())
        print("elapsed", time.perf_counter() - start)


if __name__ == "__main__":
    main()
