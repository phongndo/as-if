"""Reproduce a status difference in an observer outside the dot contract."""

import argparse
import subprocess
import tempfile
from pathlib import Path

from pin import BUILD, require, run

HERE = Path(__file__).parent


def probe(work, program, driver="pin_status.c"):
    obj, exe = work / "probe.o", work / "probe"
    subprocess.run(
        [
            "llc",
            "-O3",
            "-relocation-model=pic",
            "-verify-machineinstrs",
            "-start-after=x86-compress-evex",
            "-filetype=obj",
            "-x=mir",
            "-",
            "-o",
            obj,
        ],
        input=program,
        text=True,
        check=True,
    )
    subprocess.run(["clang", "-O2", HERE / driver, obj, "-o", exe], check=True)
    return subprocess.check_output([exe], text=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--expect-gap", action="store_true")
    a = p.parse_args()
    src = (HERE / "pin_status.mir").read_text()
    before = run(src, False)
    after = run(src, True)
    if a.expect_gap:
        require(before != after, "no substitution")
    else:
        require(before == after, "unexpected change under direct observer")
    # Keep the deliberately unsafe counterfactual even after the fix.
    key = "VPINSRWrmi undef renamable $xmm0"
    require(before.count(key) == 1, "unexpected probe")
    forced = before.replace(key, "VPINSRWrmi $xmm2")
    if a.expect_gap:
        require(forced == after, "different change")
    with tempfile.TemporaryDirectory(dir=BUILD) as d:
        old, new, bad = (probe(Path(d), text) for text in (before, after, forced))
    require(
        old == "1 00001f81\n"
        and bad == "1 00001f80\n"
        and new == (bad if a.expect_gap else old),
        ("status", old, new, bad),
    )
    print(
        "PinMerge MXCSR",
        "reproduced" if a.expect_gap else "blocked",
        "1.0 with invalid vs 1.0 without",
    )


if __name__ == "__main__":
    main()
