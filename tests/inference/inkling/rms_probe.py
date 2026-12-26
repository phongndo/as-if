"""Replay the public, synthetic RMSNorm experiment without a model or a GPU."""

import argparse
import hashlib
import struct
import subprocess
from math import isqrt
from pathlib import Path
from typing import TYPE_CHECKING

from rms import EPS, witness

if TYPE_CHECKING:
    from tests.kernels.square_mean_ref import mean, rounded, scale, units
else:
    from square_mean_ref import mean, rounded, scale, units
from state import require
from test_state import rejects

WIDTHS = (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2304)
ROOT = Path(__file__).resolve().parent
LOG = "82e5589497b66312777bbd7389a83c8f34f292fe80c885abf9aef464e008207a"
SOURCE = "c26033dd5314acea10f216535424528919c1be808cc9eabeb3cdea9f088fcc1e"


def observations(data):
    """Store one scale per k per device. Verify both traversal orders by
    reconstructing the entire stdout transcript including all labels."""
    require(len(data) == 16 * sum(WIDTHS), "scale table size")
    log = []
    pairs = {}
    off = 0
    for engine in ("CPU", "MTL0"):
        log.append(f"device {engine} Apple M5 Pro {engine}\n")
        for n in WIDTHS:
            for eps in (0, EPS):
                scales = struct.unpack_from(f"<{n}I", data, off)
                off += 4 * n
                for rev in (0, 1):
                    for k in range(n, 0, -1) if rev else range(1, n + 1):
                        log.append(
                            f"rms {engine} {n} {k} {eps:08x} {rev} {scales[k - 1]:08x}\n"
                        )
                for k, s in enumerate(scales, 1):
                    pairs.setdefault((n, k, eps), []).append(s)
    log.append("complete\n")
    payload = "".join(log).encode()
    require(hashlib.sha256(payload).hexdigest() == LOG, "scale table or device order")
    return pairs, payload


def direct(k, n, eps):
    """Round sqrt(n / (k + n*eps)) directly using squared midpoints."""
    top = n << 447
    den = (k << 149) + units(eps) * n
    low = isqrt(top // den)
    shift = low.bit_length() - 24
    q = low >> shift
    diff = 4 * top - (((2 * q + 1) << shift) ** 2) * den
    return (shift << 23) + q + int(diff > 0 or (diff == 0 and q & 1))


def compare(pairs, mpfr, verbose=False):
    stats = {}
    for ((n, k, eps), (cpu, gpu)), line in zip(pairs.items(), mpfr, strict=True):
        m = mean(rounded(k << 1074, 1, 52, 0x7FF0000000000000), n)
        staged = scale(m, eps)
        arg = rounded(units(m) + units(eps), 1)
        single = direct(units(arg), 1 << 149, 0)
        real = direct(k, n, eps)
        require(
            line == f"{n} {k} {eps:08x} {staged:08x} {single:08x} {real:08x}",
            ("MPFR", line),
        )
        require(cpu == staged, ("CPU", n, k, eps))
        gap = cpu != gpu and witness([0x3F800000], [gpu], gpu) is not None
        record = stats.setdefault((n, eps), [0] * 5)
        for i, hit in enumerate(
            (cpu != gpu, gap, cpu != real, gpu != real, gpu != single)
        ):
            record[i] += hit
    require(
        stats[128, 0] == [24, 7, 27, 7, 7]
        and stats[2304, EPS] == [643, 190, 612, 291, 329],
        "coverage",
    )
    if verbose:
        print(
            "n epsilon changed gaps CPU-vs-real Metal-vs-real Metal-vs-rounded-argument"
        )
        for (n, eps), v in stats.items():
            print(n, f"{eps:08x}", *v)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mpfr", type=Path)
    p.add_argument(
        "--log", type=Path, help="compare raw stdout from both physical backends"
    )
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    table = (ROOT / "rms_m5.u32").read_bytes()
    require(
        hashlib.sha256((ROOT / "rms_probe.cpp").read_bytes()).hexdigest() == SOURCE,
        "probe source",
    )
    pairs, payload = observations(table)
    if args.log:
        require(args.log.read_bytes() == payload, "physical stdout differs")
    ref = subprocess.check_output([args.mpfr]).decode("ascii").splitlines()
    compare(pairs, ref, args.show)
    rejects(observations, table[4:])
    rejects(observations, table[:-1] + bytes([table[-1] ^ 1]))
    rejects(observations, table[len(table) // 2 :] + table[: len(table) // 2])
    rejects(compare, pairs, ref[:1])
    rejects(compare, pairs, [ref[0].replace("3f800000", "3f800001"), *ref[1:]])
    print(
        "Inkling synthetic RMSNorm record matched two orders and three integer and MPFR references"
    )


if __name__ == "__main__":
    main()
