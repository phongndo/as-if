"""Reproduce the worst-case center-seed gap on the restricted BF16 domain."""

import argparse
import tempfile
from pathlib import Path

import checkpoint
import compare_projection
import readout
import screen


def gap(folder, binary, rows, width):
    path = folder / "gap"
    pad = bytes(2 * (width - 2))
    # Values in units 2^-48. Query (4,1); first rows (254,1);
    # final row (256,0). Both weight scales are 2.
    x = screen.encode((0x2880, 0x2780)) + pad
    miss = screen.encode((0x2B7E, 0x2780)) + pad
    win = screen.encode((0x2B80, 0)) + pad
    path.write_bytes(miss * (rows - 1) + win)
    spec = checkpoint.Tensor(path, 0, 2 * rows * width, (rows, width))
    (out,) = screen.infer(binary, spec, [x])
    ids, score, lo, hi = out
    expected = [1017] * (rows - 1) + [1024]
    if (
        ids != (0, rows - 1, rows)
        or score != 1024
        or lo != [1013] * (rows - 1) + [1006]
        or hi != [1023] * (rows - 1) + [1026]
    ):
        raise ValueError("unexpected center schedule")
    if [v >> 170 for v in readout.exact(spec, x, screen.ORACLE)] != expected:
        raise ValueError("unexpected exact scores")
    _, cpu, asked, uniform = compare_projection.schedule(
        lo, hi, expected, rows - 1, rows
    )
    if len(cpu) != rows or asked != [rows - 1] or len(uniform) != rows:
        raise ValueError("expected a single adaptive query")
    print("gap", binary, rows, width, ids, score, "mandatory", asked)
    return spec, x


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--full", action="store_true")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for b in (screen.BIN, screen.CONTROL):
            for n, w in [(2, 2), (132, 4096), (151936 if args.full else 19, 2)]:
                gap(Path(tmp), b, n, w)
