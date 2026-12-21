"""Replace the scale constant in both MIR arms, keeping .text identical."""

import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path

from pin import BUILD, require, section


def probe(root, expect_gap):
    d = root / BUILD
    d.mkdir()
    for name in ("PinMerge.so", "nvqd-row.o"):
        shutil.copyfile(BUILD / name, d / name)
    stock = (BUILD / "pin-base.mir").read_text()
    key = "value:           float f0x77800000"
    require(stock.count(key) == 1, "missing scale")
    bad = stock.replace(key, "value:           float f0x77000000")
    (d / "pin-base.mir").write_text(bad)
    common = ["llc", "-O3", "-relocation-model=pic", "-verify-machineinstrs"]
    for name, opts in (
        ("row", ["-run-pass=none"]),
        (
            "merge",
            [
                "-load",
                "build/PinMerge.so",
                "-as-if-pin-unobserved-status",
                "-run-pass=as-if-pin-merge",
            ],
        ),
    ):
        prefix = f"build/pin-{name}"
        subprocess.run(
            [*common, *opts, "build/pin-base.mir", "-o", prefix + ".mir"],
            cwd=root,
            check=True,
        )
        subprocess.run(
            [
                *common,
                "-start-after=x86-compress-evex",
                "-filetype=obj",
                prefix + ".mir",
                "-o",
                prefix + ".o",
            ],
            cwd=root,
            check=True,
        )
        old = Path(prefix + ".o")
        altered = root / old
        require(
            old.read_bytes() != altered.read_bytes()
            and section(old) == section(altered),
            "expected non-text mutation",
        )

    test = Path(__file__).resolve().with_name("pin.py")
    p = subprocess.run(
        ["python3", "-BO", test], check=False, cwd=root, text=True, capture_output=True
    )
    if expect_gap:
        require(
            p.returncode == 0 and not p.stderr and "controls" in p.stdout,
            "missing false pass",
        )
        print("Reproduced an accepted change to both scale constants")
    else:
        require(
            p.returncode == 1
            and not p.stdout
            and p.stderr.rstrip().endswith(
                "ValueError: stock ELF differs outside text"
            ),
            ("unexpected result", p.returncode, p.stdout, p.stderr[-200:]),
        )
        print("PinMerge rejected shared constant drift with unchanged instructions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expect-gap", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=BUILD) as directory:
        probe(Path(directory), args.expect_gap)
