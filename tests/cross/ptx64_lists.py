"""The inputs and the CPU results for the device test of kernels/ptx/math64.

  python3 -B tests/cross/ptx64_lists.py WORK CORE_MATH [--blocks N] [--core-blocks N] [-j N]
  python3 -B tests/cross/ptx64_lists.py WORK --find RUN

The second form reads the results that a device run kept where a digest was wrong, and prints the
first wrong input of each. The first form makes the inputs. For each of the 38 functions this writes to WORK:

- NAME.edges: zeros, every power of two with its neighbors, infinities and NaNs, with both signs. A
  function of two or three numbers gets all pairs or triples of a shorter list.
- NAME.tests: the inputs of its test in tests/kernels/math64, most of them near a midpoint. The test
  compares each of them with MPFR while this program writes them down.
- NAME.listed: up to 2^15 lines of the list of hard inputs of CORE-MATH, each with a second sign.
- NAME.digests: the digest of each block of 2^20 pseudorandom inputs.

NAME.*.sums has the digest of each 1,024 rows, with the results of the headers on this CPU. CORE-MATH has to agree with
them, and with the digests of the first blocks. It is an outside checkout: its code and its lists
stay out of this repository. It lacks fma, fmaf, fmod and fmodf, for which the host's instruction and
library take its place. A signaling NaN is an exception, for which C leaves the result open.
"""

import argparse
import hashlib
import json
import math
import os
import re
import struct
import subprocess
import sys
from array import array
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KIND = re.compile(r"^(UNARY|BINARY|TERNARY)(64|32)\((\w+)\)$", re.MULTILINE)
FUNCTIONS = {
    name: (["UNARY", "BINARY", "TERNARY"].index(arity) + 1, int(bits))
    for arity, bits, name in KIND.findall((HERE / "ptx64_functions.inc").read_text())
}
LACKING = ("fmod", "fmodf", "fma", "fmaf")  # CORE-MATH does not have these.
FLAGS = ["-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-fno-math-errno"]
FLAGS += ["-mcpu=native"] if os.uname().machine == "arm64" else ["-march=x86-64-v3"]
LISTED = 1 << 15


def sh(*command, **more):
    subprocess.run([str(c) for c in command], check=True, **more)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def edges(arity, bits):
    """Rows of words."""
    text = (ROOT / "tests/kernels/math64/check.h").read_text()
    table = re.search(rf"EDGES{bits}\[\] = \{{(.*?)\}};", text, re.DOTALL)
    if not table:
        sys.exit(f"check.h has no EDGES{bits}")
    known = [int(w, 0) for w in re.findall(r"\w+", table[1])]
    sign, low, top = (1 << 63, 52, 0x7FF) if bits == 64 else (1 << 31, 23, 0xFF)
    if arity == 1:
        found = {(e << low) + d for e in range(top + 1) for d in range(-2, 3)}
        found |= {(1 << k) + d for k in range(low) for d in range(-1, 2)} | {*known}
        found = {w for w in found if 0 <= w < sign}
        return [(w,) for w in sorted(found | {w | sign for w in found})]
    if arity == 3:
        known = [
            w for i, w in enumerate(known) if i % 3 == 0 or w in (0, 1, top << low)
        ]
    signed = sorted({*known} | {w | sign for w in known})
    pairs = [(a, b) for a in signed for b in signed]
    return pairs if arity == 2 else [(*p, c) for p in pairs for c in signed]


def tests(name, arity, work, scale):
    """The inputs of the test of a function. The test itself fails if MPFR disagrees."""
    exe, out = work / f"{name}-test", work / f"{name}.dump"
    libs = subprocess.run(["pkg-config", "--cflags", "--libs", "mpfr"], check=True,
                          capture_output=True, text=True).stdout.split()  # fmt: skip
    sh("clang", *FLAGS, "-DASIF_MODES", f'-DASIF_NAME="{name}"', f"-DASIF_ARGUMENTS={arity}", f"-I{ROOT}",
       "-Wno-unused-function", ROOT / f"tests/kernels/math64/{name}.c", HERE / "ptx64_dump.c",
       *libs, "-lm", "-o", exe)  # fmt: skip
    run = subprocess.run([exe, str(scale)], env=os.environ | {"ASIF_DUMP": str(out)}, check=False,
                         capture_output=True, text=True)  # fmt: skip
    if run.returncode or ": 0 of " not in run.stdout:
        sys.exit(f"the test of {name}: {run.stdout[-500:]}{run.stderr[-500:]}")
    flat = array("Q", out.read_bytes())
    return sorted({*zip(*[iter(flat)] * arity, strict=True)})


def number(text, bits):
    """The word of the number at the start of a text, which may end in f, and the rest of the text."""
    m = re.match(
        r"\s*([-+]?)(0x[\da-f.]+(?:p[-+]?\d+)?|[\d.]+(?:e[-+]?\d+)?|inf(?:inity)?|s?nan)f?",
        text,
        re.IGNORECASE,
    )
    if not m:
        sys.exit(f"no number: {text!r}")
    sign, digits = (1 << (bits - 1) if m[1] == "-" else 0), m[2].lower()
    if digits.endswith("nan"):
        quiet = 0x7FF8000000000000 if bits == 64 else 0x7FC00000
        word = (
            quiet
            if digits == "nan"
            else (0x7FF << 52 if bits == 64 else 0xFF << 23) | 1
        )
    else:
        value = float.fromhex(digits) if digits.startswith("0x") else float(digits)
        word = struct.unpack(
            "<Q" if bits == 64 else "<I",
            struct.pack("<d" if bits == 64 else "<f", value),
        )[0]
    return word | sign, text[m.end() :]


def listed(name, arity, bits, checkout):
    folder = "binary64" if bits == 64 else "binary32"
    path = (
        checkout
        / "src"
        / folder
        / name.removesuffix("f" if bits == 32 else "")
        / f"{name}.wc"
    )
    lines = [
        t for line in path.read_text().splitlines() if (t := line.split("#")[0].strip())
    ]
    step = max(1, math.ceil(len(lines) / LISTED))
    sign, rows = 1 << (bits - 1), set()
    for line in lines[::step]:
        row, rest = [], "," + line
        for _ in range(arity):
            if rest[:1] != ",":
                sys.exit(f"{path}: {line}")
            word, rest = number(rest[1:], bits)
            row.append(word)
        rows |= {tuple(row), (*row[:-1], row[-1] ^ sign)}
    return sorted(rows), len(lines), step


def signaling(word, bits):
    if bits == 64:
        return (word << 1) % 2**64 > 0xFFE0000000000000 and not word >> 51 & 1
    return (word << 1) % 2**32 > 0xFF000000 and not word >> 22 & 1


def references(work, checkout):
    ours, theirs = work / "reference", work / "reference-core-math"
    warn = ["-Wno-ignored-attributes"]
    sh(
        "clang",
        *FLAGS,
        *warn,
        HERE / "ptx64_reference.c",
        "-lm",
        "-lpthread",
        "-o",
        ours,
    )
    objects = []
    for name, (_, bits) in FUNCTIONS.items():
        if name not in LACKING:
            folder = "binary64" if bits == 64 else "binary32"
            stem = name.removesuffix("f" if bits == 32 else "")
            objects.append(work / f"cr_{name}.o")
            sh("clang", "-w", "-O3", *FLAGS[2:], "-c", checkout / "src" / folder / stem / f"{name}.c",
               "-o", objects[-1])  # fmt: skip
    sh("clang", *FLAGS, *warn, "-DCORE_MATH", HERE / "ptx64_reference.c", *objects, "-lm", "-lpthread",
       "-o", theirs)  # fmt: skip
    return ours, theirs


def find(work, run):
    """The first wrong input behind each file NAME.bad of a device run."""
    for file in sorted(run.glob("*.bad")):
        label, name, kind, block, _ = file.name.split(".")
        block, got, (arity, _) = (
            int(block),
            array("Q", file.read_bytes()),
            FUNCTIONS[name],
        )
        if kind == "random":
            sh(work / "reference", "random", name, block, work / "other")
            want = array("Q", (work / "other").read_bytes())
        else:
            want = array("Q", (work / f"{name}.{kind}.want").read_bytes())[
                1024 * block :
            ]
        wrong = [i for i, (a, b) in enumerate(zip(got, want, strict=False)) if a != b]
        if not wrong:
            sys.exit(f"{file.name} has no wrong result")
        at = wrong[0]
        if kind == "random":
            row = subprocess.run([work / "reference", "inputs", name, str(block), str(at)], check=True,
                                 capture_output=True, text=True).stdout.split(":")[0].split()[:arity]  # fmt: skip
        else:
            flat = array("Q", (work / f"{name}.{kind}").read_bytes())
            count = len(flat) // arity
            row = [f"{flat[c * count + 1024 * block + at]:016x}" for c in range(arity)]
        print(json.dumps({"module": label, "function": name, "inputs": kind, "block": block, "row": at,
                          "arguments": row, "device": f"{got[at]:016x}", "cpu": f"{want[at]:016x}",
                          "wrong": len(wrong)}))  # fmt: skip


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("work", type=Path)
    parser.add_argument("core_math", type=Path, nargs="?")
    parser.add_argument("--find", type=Path)
    parser.add_argument("--blocks", type=int, default=4096)
    parser.add_argument("--core-blocks", type=int, default=1024)
    parser.add_argument("--scale", type=int, default=4000)
    parser.add_argument("-j", type=int, default=os.cpu_count())
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    if args.find:
        find(args.work, args.find)
        return
    args.work.mkdir(parents=True, exist_ok=True)
    env = os.environ | {"THREADS": str(args.j)}
    ours, theirs = references(args.work, args.core_math)
    git = ["git", "-C", str(args.core_math), "rev-parse", "HEAD"]
    index = {
        "core_math": subprocess.run(git, check=True, capture_output=True, text=True).stdout.strip(),
        "blocks": args.blocks, "core_blocks": args.core_blocks, "scale": args.scale,
        "machine": f"{os.uname().sysname} {os.uname().machine}",
    }  # fmt: skip
    functions = index["functions"] = {}
    for name in args.names or FUNCTIONS:
        arity, bits = FUNCTIONS[name]
        lists = {
            "edges": edges(arity, bits),
            "tests": tests(name, arity, args.work, args.scale),
        }
        kept = {}
        entry = functions[name] = {"arguments": arity, "bits": bits, "lists": kept}
        if name not in LACKING:
            lists["listed"], entry["lines"], entry["step"] = listed(
                name, arity, bits, args.core_math
            )
        for kind, rows in lists.items():
            path = args.work / f"{name}.{kind}"
            want = args.work / f"{name}.{kind}.want"
            path.write_bytes(
                b"".join(
                    array("Q", column).tobytes() for column in zip(*rows, strict=True)
                )
            )
            sh(ours, "list", name, path, want, env=env)
            sums = args.work / f"{name}.{kind}.sums"
            sh(ours, "sums", name, path, sums, env=env)
            kept[kind] = {
                "count": len(rows),
                "sha256": sha(path),
                "sums": sha(sums),
            }
            other = args.work / "other"
            sh(theirs, "list", name, path, other, env=env)
            a, b = array("Q", want.read_bytes()), array("Q", other.read_bytes())
            bad = [r for r, x, y in zip(rows, a, b, strict=True)
                   if x != y and not any(signaling(w, bits) for w in r)]  # fmt: skip
            if bad:
                sys.exit(
                    f"{name}: the second reference differs at {[hex(w) for w in bad[0]]}"
                )
        digests = args.work / f"{name}.digests"
        sh(ours, "digest", name, args.blocks, digests, env=env)
        entry["digests"] = sha(digests)
        sh(theirs, "digest", name, args.core_blocks, other, env=env)
        if digests.read_bytes()[: 8 * args.core_blocks] != other.read_bytes():
            sys.exit(f"{name}: the second reference has another digest")
        counts = " ".join(f"{k}={len(r)}" for k, r in lists.items())
        print(f"{name} {counts} random={args.blocks << 20}", flush=True)
    (args.work / "index.json").write_text(json.dumps(index, indent=1) + "\n")


if __name__ == "__main__":
    main()
