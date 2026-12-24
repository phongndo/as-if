"""Hard inputs for tests/cross/tpu_hlo.py: the files NAME.bin of its option --hard.

  python3 -B tests/cross/tpu_lists.py WORK [--core-math DIR] [--scale N] [NAME...]

They are the inputs of the tests in tests/kernels/math64, which compare each of them with MPFR while
this program writes them down, and the edges and the reading of CORE-MATH's lists from ptx64_lists.py.
CORE-MATH is an outside checkout, and its lists stay out of this repository. A file has the first
arguments of all rows, then the second ones, in words of 64 bits.
"""

import argparse
import hashlib
import json
from array import array
from pathlib import Path

from ptx64_lists import FUNCTIONS, LACKING, edges, listed, tests


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("work", type=Path)
    ap.add_argument("--core-math", type=Path)
    ap.add_argument("--scale", type=int, default=4000)
    ap.add_argument("names", nargs="*")
    args = ap.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    index = {}
    for name in args.names or FUNCTIONS:
        arity, bits = FUNCTIONS[name]
        parts = {
            "edges": edges(arity, bits),
            "tests": tests(name, arity, args.work, args.scale),
        }
        if args.core_math and name not in LACKING:
            parts["listed"] = listed(name, arity, bits, args.core_math)[0]
        rows = [r for part in parts.values() for r in part]
        data = b"".join(
            array("Q", column).tobytes() for column in zip(*rows, strict=True)
        )
        (args.work / f"{name}.bin").write_bytes(data)
        index[name] = {k: len(v) for k, v in parts.items()} | {
            "sha256": hashlib.sha256(data).hexdigest()
        }
        for kind in ("test", "dump"):
            (args.work / f"{name}{'-' if kind == 'test' else '.'}{kind}").unlink()
        print(name, index[name], flush=True)
    (args.work / "index.json").write_text(json.dumps(index, indent=1) + "\n")


if __name__ == "__main__":
    main()
