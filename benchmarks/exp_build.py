"""Build and exhaustively compare the exact objects used in the exponential trial."""

import argparse
import gzip
import hashlib
import json
import os
import subprocess as sp
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from record import digest, require

BIN = Path("build")
TEST = Path("tests/kernels/expf")
KERNEL = Path("kernels/x86_64")
TRUTH = BIN / "expf-truth"
CORE = "598f2e509a1296fa0e4a239e2499e7bb1753fee29a056ce92d7a930b96279e90"
LEDGER = "b3a48354b20ad2ac0599fd518b9994c83ff863814fa4e4cce020dcd585fd9c35"
COMPILERS = ("clang", "gcc")
LAYOUTS = tuple(f"xp-{cc}{alt}" for cc in COMPILERS for alt in ("", "-alt"))
FLAGS = [
    "-O3",
    "-fPIC",
    "-std=c11",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-fno-math-errno",
    "-fno-lto",
    "-march=znver5",
    "-fno-builtin-exp",
    "-fno-builtin-expf",
    "-Itests/kernels/expf",
    "-Ikernels/x86_64",
    "-Ibenchmarks",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wno-unknown-pragmas",
]
PARTS = ("4", "8", "16", "controls", "core")
NATIVE = Path("benchmarks/exp-native.json")
SOURCES = [
    "benchmarks/exp_build.py",
    "benchmarks/exp_methods.h",
    "benchmarks/exp_controls.c",
    "benchmarks/exp_timer.c",
    "benchmarks/clock.h",
    *(
        str(TEST / f)
        for f in ("methods.c", "methods.h", "compare.c", "ledger.py", "mpfr.sha256")
    ),
    *(
        str(KERNEL / f)
        for f in (
            "expf_x86.h",
            "expf_fma.h",
            "expf_round.h",
            "expf_round.inc",
            "math_core_cr.h",
            "math_core_avx512.h",
        )
    ),
]


def file_hash(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run(*args, **kwargs):
    return sp.run(args, check=True, **kwargs)


def base():
    data = gzip.decompress((TEST / "results.gz").read_bytes())
    require(digest(data) == LEDGER, "wrong portable reference")
    return json.loads(data)


def images():
    for cc in COMPILERS:
        for part in (*PARTS, "timer"):
            yield BIN / f"xp-{cc}-{part}.o"
        yield BIN / f"xp-{cc}-check"
    for name in LAYOUTS:
        yield BIN / f"{name}.so"


def make(core):
    require(file_hash(core) == CORE, "different CORE-MATH expf.c")
    BIN.mkdir(exist_ok=True)
    for cc in COMPILERS:

        def obj(part, cc=cc):
            return BIN / f"xp-{cc}-{part}.o"

        for width in (4, 8, 16):
            run(
                cc,
                *FLAGS,
                f"-DWIDTH={width}",
                "-c",
                TEST / "methods.c",
                "-o",
                obj(width),
            )
        run(cc, *FLAGS, "-ffp-contract=fast", "-c", core, "-o", obj("core"))
        for part in ("timer", "controls"):
            run(cc, *FLAGS, "-c", f"benchmarks/exp_{part}.c", "-o", obj(part))
        objects = list(map(obj, PARTS))
        run(
            cc,
            "-std=c11",
            "-O3",
            "-fno-lto",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-march=x86-64",
            "-Itests/kernels/expf",
            "-include",
            "benchmarks/exp_methods.h",
            TEST / "compare.c",
            *objects,
            "-lmvec",
            "-lm",
            "-o",
            BIN / f"xp-{cc}-check",
        )
        objects.append(obj("timer"))
        for alt in ("", "-alt"):
            run(
                cc,
                "-shared",
                "-Wl,-z,defs,-Bsymbolic-functions",
                *(objects[::-1] if alt else objects),
                "-lmvec",
                "-lm",
                "-o",
                BIN / f"xp-{cc}{alt}.so",
            )
    require(file_hash(core) == CORE, "source changed")


def identity():
    env = json.loads(base()["environment"])
    require(
        not any(
            os.environ.get(v) for v in ("LD_PRELOAD", "LD_AUDIT", "GLIBC_TUNABLES")
        ),
        "overrides",
    )
    for name in [*LAYOUTS, "xp-clang-check", "xp-gcc-check"]:
        path = BIN / (name + ".so" if name in LAYOUTS else name)
        ldd = sp.check_output(["ldd", path]).decode().splitlines()
        for lib, h in env["libraries"].items():
            (library,) = [r.split()[2] for r in ldd if r.split()[:2] == [lib, "=>"]]
            require(file_hash(library) == h, lib)
    versions = {
        cc: sp.check_output([cc, "--version"]).decode().splitlines()[0]
        for cc in COMPILERS
    }
    require(versions == env["versions"], "compiler versions")
    return {
        "sources": {s: file_hash(s) for s in SOURCES},
        "core.c": CORE,
        "images": {str(f): file_hash(f) for f in images()},
        "libraries": env["libraries"],
        "compilers": versions,
    }


def expected():
    # The first 64 records are the contraction and glibc differentials.
    # The new methods must reproduce via64 on every shard. They are each
    # compared to the raw MPFR words in C, even if their sums agree.
    records = iter(base()["records"][64:])
    for cc in COMPILERS:
        for mode in ("ordered", "mixed"):
            for j in range(512):
                lo, hi = j << 23, (j + 1) << 23
                r = next(records)
                require(r.startswith(f"{mode} {lo:x} {hi:x} 8388608 "), "order")
                via = r.splitlines()[2]
                require(via.startswith("via64 0 "), "rounded baseline")
                more = "".join(
                    f"{name} {via.split(' ', 1)[1]}\n"
                    for name in ("core", "wide4", "wide8")
                )
                yield cc, mode, lo, hi, (r + more).encode()
    require(next(records, None) is None, "extra record")


def report(info):
    h = hashlib.sha256()
    for cc, mode, lo, hi, want in expected():
        h.update(f"{cc} {mode} {lo:x} {hi:x}\n".encode() + want)
    return {**info, "comparisons": h.hexdigest()}


def check(output, jobs, resume):
    run("python3", "-BO", TEST / "ledger.py", "--objects")
    run("python3", "-BO", TEST / "generate.py", "--verify")
    before = identity()
    meta = (json.dumps(before, sort_keys=True, indent=2) + "\n").encode()
    if resume:
        require((output / "objects.json").read_bytes() == meta, "stale native records")
    else:
        output.mkdir(parents=True)
        (output / "objects.json").write_bytes(meta)

    def verify(item):
        cc, mode, lo, hi, want = item
        path = output / f"{cc}-{mode}-{lo:08x}"
        if not resume or not path.exists():
            p = sp.run(
                [BIN / f"xp-{cc}-check", TRUTH, mode, f"{lo:x}", f"{hi:x}"],
                capture_output=True,
                check=False,
            )
            with path.open("xb") as out:
                out.write(str(p.returncode).encode() + b"\n" + p.stdout + p.stderr)
            p.check_returncode()
            require(not p.stderr, "unexpected stderr")
        require(path.read_bytes() == b"0\n" + want, f"native comparison {path}")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, _ in enumerate(pool.map(verify, expected()), 1):
            if i % 128 == 0:
                print(f"Checked {i} of 2048 native intervals", flush=True)
    require(before == identity(), "objects changed")
    run("python3", "-BO", TEST / "generate.py", "--verify")
    data = (json.dumps(report(before), sort_keys=True, indent=2) + "\n").encode()
    if NATIVE.exists():
        require(data == NATIVE.read_bytes(), "different native trial")
    (output / "native.json").write_bytes(data)
    print("Native ordered and mixed reports matched", digest(data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, help="build using this pinned expf.c")
    parser.add_argument(
        "--check", type=Path, help="collect native comparisons in this directory"
    )
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if not (args.core or args.check) or (args.resume and not args.check):
        parser.error("choose --core, --check or both")
    if args.core:
        make(args.core)
    if args.check:
        check(args.check, args.jobs, args.resume)


if __name__ == "__main__":
    main()
