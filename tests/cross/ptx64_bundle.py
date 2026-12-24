"""Put together what one device run needs, and nothing else.

  python3 -B tests/cross/ptx64_bundle.py WORK OUT [--blocks N] [--only NAME...]

WORK is the output of ptx64_lists.py. OUT/ptx.tgz gets the tracked modules of kernels/ptx, the kernels
that call them, a module with a counter in each block and the modules with a planted defect, for
`ptx64_device.py compile`. OUT/data.tgz gets the inputs and the digests, for `ptx64_device.py run`,
which also needs the native code that the first step made. No header and no C file of this repository
goes to a VM.
"""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "tools")]
import ptx64
from ptx64_cover import instrument
from ptx64_lists import FUNCTIONS

NAMES32 = re.findall(
    r"^FUNCTION\((\w+)\)$",
    (ROOT / "tests/oracle/functions.inc").read_text(),
    re.MULTILINE,
)
# One change each: a name, the module, the function or table, the old and new text, the functions to
# test, and whether the results must differ. `slack` changes only an intermediate rounding whose
# error the library allows for: it shows that a test of results does not see every change. `carry` is
# not tried on pow, where the wrong product made a kernel run on without an end.
DEFECTS = [
    ("reduction", "math64/library", "as_if_exp_cr", "0dBF762E42FEFA0000", "0dBF762E42FEFA0001", ["exp"], True),
    ("floor", "math64/library", "as_if_exp_cr", "cvt.rni.f64.f64", "cvt.rmi.f64.f64", ["exp"], True),
    ("narrow", "math64/library", "as_if_fmaf_cr", "cvt.rn.f32.f64", "cvt.rm.f32.f64", ["fmaf"], True),
    ("table", "math64/library", "ASIF_M64_SINE", "{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113,",
     "{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 112,", ["sin", "cos"], True),
    ("carry", "math64/library", "asif_m64_mul_limb", "addc.cc.s64", "add.s64", ["exp", "sin", "log"], True),
    ("slack", "math64/library", "asif_m64_power_round", "add.rn.f64", "add.rm.f64", ["exp"], False),
    ("coefficient", "math32/library", "as_if_atanhf", "0f3D690C3D", "0f3D6D0C3D", ["atanhf"], True),
    ("final", "math32/library", "as_if_softsignf", "add.rn.f32 \t%r96, %r91, %r93", "add.rm.f32 \t%r96, %r91, %r93",
     ["softsignf"], True),
]  # fmt: skip
# Wrong last bits that the sweep of all words has to show, as in tests/colab/math_core.py.
PLANTED = [
    ("softsignf", 0x3F800000),
    ("softsignf", 0x80000000),
    ("lgammaf", 1),
    ("eluf", 0x7F800000),
]


def plant(text, where, old, new):
    """Change the first copy of `old` in the body of a function or in a table."""
    start = re.search(
        rf"// @{where}$|^\.visible \.global [^\n]* {where}\[", text, re.MULTILINE
    )
    if not start:
        sys.exit(f"no {where}")
    at = text.find(old, start.start())
    end = (
        re.search(r"^\}|;$", text[start.start() :], re.MULTILINE)
        if "@" not in start[0]
        else re.search(r"^\}", text[start.start() :], re.MULTILINE)
    )
    if at < 0 or not end or at > start.start() + end.end():
        sys.exit(f"no {old} in {where}")
    return text[:at] + new + text[at + len(old) :]


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("work", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--blocks", type=int, default=4096)
    parser.add_argument("--cover-blocks", type=int, default=64)
    parser.add_argument("--defect-blocks", type=int, default=64)
    parser.add_argument("--only", nargs="*")
    args = parser.parse_args()
    shutil.rmtree(args.out, ignore_errors=True)
    out, data = args.out / "ptx", args.out / "data"
    out.mkdir(parents=True)
    data.mkdir()
    for name in ptx64.IMPORTS:
        shutil.copyfile(
            ROOT / ptx64.PTX / f"{name}.ptx", out / f"{name.replace('/', '-')}.ptx"
        )
    ptx64.compile_ptx(HERE / "ptx64_kernels.c", out / "kernels64.ptx")
    ptx64.compile_ptx(HERE / "ptx64_kernels.c", out / "kernels32.ptx", ["-DMATH32"])
    library, rest = "math64-library.ptx", ["math64-memory.ptx", "kernels64.ptx"]
    names = [n for n in FUNCTIONS if not args.only or n in args.only]
    names32 = [n for n in NAMES32 if not args.only or n in args.only]
    covered, blocks = instrument((out / library).read_text())
    (out / "cover64.ptx").write_text(covered)
    modules = {
        "math64": {"ptx": [library, *rest], "functions": names, "blocks": args.blocks},
        "math32": {"ptx": ["math32-library.ptx", "kernels32.ptx"], "sweeps": [
            *[(n, None) for n in names32], *[p for p in PLANTED if p[0] in names32]]},
        "cover": {"ptx": ["cover64.ptx", *rest], "functions": names, "blocks": args.cover_blocks,
                  "counters": True},
    }  # fmt: skip
    for label, module, where, old, new, tested, seen in DEFECTS:
        text = plant(
            (out / f"{module.replace('/', '-')}.ptx").read_text(), where, old, new
        )
        (out / f"defect-{label}.ptx").write_text(text)
        if {*tested}.isdisjoint([*names, *names32]):
            continue
        change = f"{where}: {old!r} => {new!r}".replace("\\t", " ")
        binary64 = module == "math64/library"
        modules[f"defect-{label}"] = {
            "defect": change, "must_differ": seen,
            "ptx": [f"defect-{label}.ptx", *(rest if binary64 else ["kernels32.ptx"])],
            "functions": tested if binary64 else [], "blocks": args.defect_blocks,
            "sweeps": [] if binary64 else [(n, None) for n in tested],
        }  # fmt: skip
    index = json.loads((args.work / "index.json").read_text())
    used = {*names, *(n for d in DEFECTS if f"defect-{d[0]}" in modules for n in d[5])}
    for name in sorted(used & {*FUNCTIONS}):
        for file in args.work.glob(f"{name}.*"):
            if file.suffix not in (".want", ".dump"):
                shutil.copyfile(file, data / file.name)
    git = ["git", "-C", str(ROOT), "rev-parse", "HEAD"]
    revision = subprocess.run(
        git, capture_output=True, text=True, check=False
    ).stdout.strip()
    plan = {"revision": revision, "listed": [library, "math32-library.ptx"], "counters": blocks,
            "modules": modules}  # fmt: skip
    for folder in (out, data):
        (folder / "plan.json").write_text(json.dumps(plan, indent=1) + "\n")
        (folder / "index.json").write_text(json.dumps(index, indent=1) + "\n")
        shutil.copyfile(HERE / "ptx64_device.py", folder / "ptx64_device.py")
        with tarfile.open(
            args.out / f"{folder.name}.tgz", "w:gz", compresslevel=6
        ) as archive:
            for file in sorted(folder.iterdir()):
                archive.add(file, file.name)
    total = sum(f.stat().st_size for f in args.out.glob("*.tgz"))
    print(
        f"{len(modules)} modules, {len(names)} and {len(names32)} functions, {total >> 20} MiB"
    )
    print("plan", hashlib.sha256((data / "plan.json").read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
