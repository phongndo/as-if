"""Regenerate the nonconstant region of a direct binary32 exp reference."""

import argparse
import hashlib
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).parent
HERE = Path("build/expf-truth")
PROGRAM = Path("build/expf-oracle")
START = 0x32800000
STOP = 0x43000000
STRIDE = 1 << 23


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def ranges():
    for sign in (0, 1 << 31):
        for lo in range(START + sign, STOP + sign, STRIDE):
            yield lo, min(lo + STRIDE, STOP + sign)


def path(directory, lo):
    return directory / f"{lo:08x}.u32"


def create(program, binary, directory, lo, hi, fresh):
    target = path(directory, lo)
    receipt = target.with_suffix(".sha256")
    size = 4 * (hi - lo)
    if target.exists() or receipt.exists():
        if fresh:
            raise ValueError(f"existing {target}, choose another directory or --resume")
        if (
            target.stat().st_size != size
            or receipt.read_text() != f"{binary} {lo:x} {hi:x} {digest(target)}\n"
        ):
            raise ValueError(f"stale or corrupt {target}")
    else:
        cmd = [program, f"{lo:x}", f"{hi:x}"]
        with tempfile.TemporaryDirectory(dir=directory) as home:
            tmp = Path(home) / "result"
            meta = Path(home) / "receipt"
            with tmp.open("wb") as out:
                p = subprocess.run(cmd, stdout=out, stderr=subprocess.PIPE, check=True)
            if p.stderr or tmp.stat().st_size != size or digest(program) != binary:
                raise ValueError(f"incomplete reference {cmd}")
            meta.write_text(f"{binary} {lo:x} {hi:x} {digest(tmp)}\n")
            os.replace(tmp, target)
            os.replace(meta, receipt)
    return receipt.read_text()


def verify(directory, manifest):
    expected = manifest.read_text().splitlines()
    for row, (lo, hi) in zip(expected, ranges(), strict=True):
        source = path(directory, lo)
        if (
            source.stat().st_size != 4 * (hi - lo)
            or row != f"{lo:x} {hi:x} {digest(source)}"
        ):
            raise ValueError(f"wrong reference at {lo:x}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--resume", action="store_true")
    p.add_argument(
        "--stage",
        action="store_true",
        help="generate an unreviewed manifest for independent review",
    )
    p.add_argument("--verify", action="store_true")
    p.add_argument("--directory", type=Path, default=HERE)
    args = p.parse_args()
    if args.verify and (args.resume or args.stage):
        p.error("--verify only checks the reviewed reference")
    directory = args.directory
    reviewed = ROOT / "mpfr.sha256"
    if not args.verify:
        directory.mkdir(parents=True, exist_ok=True)
        binary = digest(PROGRAM)

        def task(interval):
            lo, hi = interval
            return create(PROGRAM, binary, directory, lo, hi, not args.resume)

        with (
            ThreadPoolExecutor(max_workers=args.jobs) as pool,
            (directory / "generated.sha256").open("w") as output,
        ):
            for result in pool.map(task, ranges()):
                print(result, end="", flush=True)
                output.write(result.split(" ", 1)[1])
        if args.stage:
            verify(directory, directory / "generated.sha256")
            print("Staged unreviewed reference data")
            return
    verify(directory, reviewed)
    print(f"Checked both exponential transition regions against {digest(reviewed)}")


if __name__ == "__main__":
    main()
