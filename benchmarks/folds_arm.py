"""Time the root and quotient folds on Apple Silicon, or read the archived record.

See benchmarks/folds-arm-plan.md. `build` runs on a host with the pinned LLVM and
the plugin, and writes Mach-O objects. `run` runs on the Mac: it links them with
the timer that the Intel study uses, checks every configuration and then times.
"""

import argparse
import gzip
import hashlib
import json
import platform
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests/colab"))
import folds  # The Intel study's cells, statistics and case names.

RECORD = ROOT / "benchmarks/evidence/folds-m4.json.gz"
TARGET = "arm64-apple-macosx15.0.0"
FLAGS = [f"--target={TARGET}", "-mcpu=apple-m4", "-ffreestanding", "-O3",
         "-fno-fast-math", "-ffp-contract=off", "-fno-math-errno", "-fno-lto"]  # fmt: skip
ARMS = ("stock", "fold", "again")
LOOPS = {
    "root": ("experiments/root/filters.c", "as-if", "root{}_clt", "fsqrt"),
    "quot": ("experiments/divide/filters.c", "as-if-divide", "filter{}_one", "fdiv"),
}
DRIVER = ("tests/colab/folds.c", "benchmarks/root.c", "benchmarks/quotient.c")
HEADERS = ("tests/cross/arm/immintrin.h", "benchmarks/clock.h")
SESSIONS = 2
LAYOUTS = ("main", "alt")


def sh(*args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def build(out):
    out.mkdir(parents=True, exist_ok=True)
    for kind, (source, fold, symbol, opcode) in LOOPS.items():
        ir = out / f"{kind}.ll"
        sh("clang", "-std=c11", *FLAGS, "-S", "-emit-llvm", source, "-o", ir)
        for arm in ARMS:
            stem = out / f"{kind}-{arm}"
            passes = (
                f"function({fold if arm == 'fold' else 'no-op-function'}),default<O3>"
            )
            sh("opt", "-load-pass-plugin=build/AsIf.so", "-verify-each",
               f"-passes={passes}", "-S", ir, "-o", f"{stem}.ll")  # fmt: skip
            text = Path(f"{stem}.ll").read_text()
            Path(f"{stem}.ll").write_text(
                re.sub(r"@((?:root|filter)\d+_\w+)", rf"@{arm}_\1", text)
            )
            sh("llc", "-O3", "-filetype=obj", f"{stem}.ll", "-o", f"{stem}.o")
            for bits in (32, 64):
                name = f"_{arm}_{symbol.format(bits)}"
                code = sh("llvm-objdump", "-d", f"--disassemble-symbols={name}",
                          f"{stem}.o", stdout=subprocess.PIPE).stdout  # fmt: skip
                count = len(re.findall(rf"\t{opcode}\S*\s+v|\t{opcode}\.", code))
                print(f"{name}: {count} vector {opcode}")
                if bool(count) == (arm == "fold") or "ret" not in code:
                    raise ValueError(f"unexpected code in {name}")
    for file in sorted(out.glob("*.o")):
        print(sha(file), file.name)


def link(folder):
    objects = [folder / f"{kind}-{arm}.o" for kind in LOOPS for arm in ARMS]
    driver = []
    for source in DRIVER:
        target = folder / (Path(source).stem + "-driver.o")
        sh("/usr/bin/clang", "-std=c11", "-O2", "-ffp-contract=off", "-fno-math-errno",
           "-D_DARWIN_C_SOURCE", "-Itests/cross/arm", "-Itests/llvm", "-c", source,
           "-o", target)  # fmt: skip
        driver.append(target)
    for layout, order in (
        ("main", [*driver, *objects]),
        ("alt", [*objects[::-1], *driver]),
    ):
        sh("/usr/bin/clang", *order, "-o", folder / f"folds-{layout}")


def host():
    def ask(*args):
        return sh(*args, stdout=subprocess.PIPE).stdout.strip()

    return {
        "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "load": ask("sysctl", "-n", "vm.loadavg"),
        "external_power": "'AC Power'" in ask("pmset", "-g", "batt"),
        "thermal": ask("pmset", "-g", "therm"),
        "low_power": re.findall(r"powermode\s+(\d)", ask("pmset", "-g")),
        # Shares only. Names would say what else its owner runs.
        "busy": ask("ps", "-Aceo", "pcpu", "-r").split()[1:6],
    }


def run(folder, out):
    link(folder)
    record = {
        "cpu": sh("sysctl", "-n", "machdep.cpu.brand_string", stdout=subprocess.PIPE).stdout.strip(),
        "macos": platform.mac_ver()[0],
        "compiler": sh("/usr/bin/clang", "--version", stdout=subprocess.PIPE).stdout.splitlines()[0],
        "sources": {s: sha(s) for s in (*DRIVER, *HEADERS)},
        "objects": {f.name: sha(f) for f in sorted(folder.glob("*-*.o"))},
        "runs": [],
    }  # fmt: skip
    for layout in LAYOUTS:
        checks = sh(folder / f"folds-{layout}", "check", stdout=subprocess.PIPE).stdout
        if len(checks.splitlines()) != 3 * (len(folds.CASES) * len(folds.SIZES) + 2):
            raise SystemExit("incomplete check")
    for session in range(SESSIONS):
        if session:
            time.sleep(600)
        for layout in LAYOUTS:
            before = host()
            text = sh("caffeinate", "-i", folder / f"folds-{layout}", "time",
                      stdout=subprocess.PIPE).stdout  # fmt: skip
            record["runs"].append({"session": session, "layout": layout, "before": before,
                                   "after": host(), "csv": text})  # fmt: skip
            print(
                "done",
                session,
                layout,
                before["load"],
                record["runs"][-1]["after"]["load"],
                flush=True,
            )
    with gzip.GzipFile(out, "wb", mtime=0) as f:
        f.write(json.dumps(record).encode())


def show(path):
    """Require the plan's sessions, checks and host limits, then print each cell."""
    record = json.loads(gzip.decompress(path.read_bytes()))
    runs = record["runs"]
    if [(r["session"], r["layout"]) for r in runs] != [
        (s, layout) for s in range(SESSIONS) for layout in LAYOUTS
    ]:
        raise ValueError("missing or repeated run")
    print(record["cpu"], "macOS", record["macos"])
    for r in runs:
        load = [float(r[w]["load"].split()[1]) for w in ("before", "after")]
        if load[0] > 3 or load[1] > 4:
            raise ValueError("the host was not quiet")
        if not all(r[w]["external_power"] for w in ("before", "after")):
            raise ValueError("the host was on battery")
        print(f"session {r['session']} {r['layout']}: load {load[0]} then {load[1]}")
    table = folds.tabulate(
        (r["session"], case, n, rows)
        for r in runs
        for (case, n, _), rows in folds.planned(r["csv"], f"session {r['session']}")
    )
    folds.lines("session", table)
    print(f"{sum(map(len, table.values()))} cells of {folds.BLOCKS} blocks")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("build", "run", "show"))
    parser.add_argument("folder", type=Path, help="for show, the record")
    parser.add_argument("out", type=Path, nargs="?")
    args = parser.parse_args()
    if args.mode == "build":
        build(args.folder)
    elif args.mode == "show":
        show(args.folder)
    else:
        run(args.folder, args.out)


if __name__ == "__main__":
    main()
