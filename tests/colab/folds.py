"""Build the static fold timers, run them on a VM, or read the archived record.

See benchmarks/folds-plan.md. `build` needs the pinned toolchain and the plugin.
`run` needs only Python and the four binaries, and refuses a CPU without
AVX-512 or not made by Intel. `show` recomputes every reported number.
"""

import argparse
import csv
import gzip
import hashlib
import io
import json
import os
import platform
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path

VECTORS = (256, 512)
LAYOUTS = ("main", "alt")
NAMES = [f"folds-{w}-{layout}" for w in VECTORS for layout in LAYOUTS]
CASES = ("root32", "root64", "quot32", "quot64")
SIZES = (7, 17, 257, 2048, 65539, 8388608)
SEEDS = (11, 29, 47)
BLOCKS = 30
HERE = Path(__file__).parent
RECORD = HERE / "evidence" / "folds-intel.json.gz"
LOOPS = {
    "root": ("experiments/root/filters.c", "as-if", "root{}_clt", "vsqrt"),
    "quot": ("experiments/divide/filters.c", "as-if-divide", "filter{}_one", "vdiv"),
}
FLAGS = "-O3 -march=x86-64-v4 -fno-fast-math -ffp-contract=off -fno-math-errno -fno-lto"


def sh(*args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


def build(out, static):
    out.mkdir(parents=True, exist_ok=True)
    driver = []
    for source in ("tests/colab/folds.c", "benchmarks/root.c", "benchmarks/quotient.c"):
        target = out / (source.replace("/", "-") + ".o")
        sh("clang", "-std=c11", "-O2", "-ffp-contract=off", "-fno-math-errno",
           "-Itests/llvm", "-c", source, "-o", target)  # fmt: skip
        driver.append(target)
    for width in VECTORS:
        objects = []
        for kind, (source, fold, symbol, opcode) in LOOPS.items():
            ir = out / f"{kind}-{width}.ll"
            sh("clang", "-std=c11", *FLAGS.split(), f"-mprefer-vector-width={width}",
               "-S", "-emit-llvm", source, "-o", ir)  # fmt: skip
            for arm in ("stock", "fold", "again"):
                stem = out / f"{kind}-{width}-{arm}"
                strategy = fold if arm == "fold" else "no-op-function"
                sh("opt", "-load-pass-plugin=build/AsIf.so", "-verify-each",
                   f"-passes=function({strategy}),default<O3>", "-S", ir,
                   "-o", f"{stem}.ll")  # fmt: skip
                sh("llc", "-O3", "-filetype=obj", "-relocation-model=pic",
                   f"{stem}.ll", "-o", f"{stem}.o")  # fmt: skip
                sh("llvm-objcopy", f"--prefix-symbols={arm}_", f"{stem}.o")
                for bits in (32, 64):
                    name = f"{arm}_{symbol.format(bits)}"
                    text = sh("llvm-objdump", "-d", f"--disassemble-symbols={name}",
                              f"{stem}.o", stdout=subprocess.PIPE).stdout  # fmt: skip
                    count = len(re.findall(rf"\t{opcode}p[sd]", text))
                    zmm = "zmm" in text
                    print(f"{width} {name}: {count} packed {opcode}, zmm {zmm}")
                    # The stock loop must do the operation and the fold must not.
                    if bool(count) == (arm == "fold") or zmm != (width == 512):
                        raise ValueError(f"unexpected code in {name}")
                objects.append(f"{stem}.o")
        for layout in LAYOUTS:
            order = (
                [*driver, *objects] if layout == "main" else [*objects[::-1], *driver]
            )
            sh(
                "clang",
                "-static",
                f"-L{static}",
                *order,
                "-o",
                out / f"folds-{width}-{layout}",
            )
    for name in NAMES:
        print(hashlib.sha256((out / name).read_bytes()).hexdigest(), name)


def cpuinfo():
    first = Path("/proc/cpuinfo").read_text().split("\n\n")[0]
    return {
        k.strip(): v.strip() for k, v in (s.split(":", 1) for s in first.splitlines())
    }


def accounting():
    fields = Path("/proc/stat").read_text().splitlines()[0].split()[1:9]
    return dict(
        zip(
            ["user", "nice", "system", "idle", "iowait", "irq", "softirq", "steal"],
            map(int, fields),
        )
    )


def run(folder, out, vendor):
    info = cpuinfo()
    if info["vendor_id"] != vendor or "avx512f" not in info["flags"].split():
        sys.exit(f"stop: {info['model name']} is not the planned CPU")
    cpu = max(os.sched_getaffinity(0))
    record = {
        "cpu": {k: info[k] for k in ("vendor_id", "cpu family", "model", "model name",
                                     "stepping", "microcode", "cpu MHz", "cache size", "flags")},
        "logical_cpus": os.cpu_count(),
        "pinned": cpu,
        "kernel": platform.release(),
        "binaries": {},
        "runs": [],
    }  # fmt: skip
    for name in NAMES:
        binary = folder / name
        binary.chmod(0o755)
        record["binaries"][name] = hashlib.sha256(binary.read_bytes()).hexdigest()
        # Every output byte of every configuration, before any timing.
        checks = sh(binary, "check", stdout=subprocess.PIPE).stdout.splitlines()
        if len(checks) != 3 * (len(CASES) * len(SIZES) + 2):
            sys.exit(f"stop: {name} checked {len(checks)} configurations")
    for name in NAMES:
        before, start = accounting(), time.time()
        text = sh(
            "taskset", "-c", str(cpu), folder / name, "time", stdout=subprocess.PIPE
        ).stdout
        after = accounting()
        record["runs"].append({
            "binary": name,
            "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(start)),
            "seconds": round(time.time() - start, 1),
            "ticks": {k: after[k] - before[k] for k in after},
            "csv": text,
        })  # fmt: skip
        print(
            name,
            record["runs"][-1]["seconds"],
            "s",
            record["runs"][-1]["ticks"],
            flush=True,
        )
    with gzip.GzipFile(out, "wb", mtime=0) as f:
        f.write(json.dumps(record).encode())


def cells(record):
    """Yield (width, layout, case, n, seed, rows) and require the whole plan."""
    if [r["binary"] for r in record["runs"]] != NAMES or list(
        record["binaries"]
    ) != NAMES:
        raise ValueError("missing or repeated binary")
    for r in record["runs"]:
        _, width, layout = r["binary"].split("-")
        for key, rows in planned(r["csv"], r["binary"]):
            yield int(width), layout, *key, rows


def planned(text, name):
    """Yield ((case, n, seed), rows) for one timed run of the driver."""
    cases = [
        (c, n, s)
        for s in SEEDS
        for c in (*CASES, "root32-same", "quot32-same")
        for n in SIZES
        if c in CASES or n == 2048
    ]
    groups = {}
    for row in csv.DictReader(io.StringIO(text)):
        groups.setdefault((row["case"], int(row["n"]), int(row["seed"])), []).append(
            row
        )
    if list(groups) != cases:
        raise ValueError(f"{name} does not hold the planned cells")
    for key, rows in groups.items():
        if [int(x["block"]) for x in rows] != list(range(BLOCKS)):
            raise ValueError(f"{name} {key} blocks")
        if len({x["reps"] for x in rows}) != 1 or any(
            int(x[a]) <= 0 for x in rows for a in ("reps", "stock_ns", "fold_ns")
        ):
            raise ValueError(f"{name} {key} times")
        yield key, rows


def tabulate(found):
    """Group (label, case, n, rows) by the first three and reduce every cell."""
    sys.path.insert(0, str(HERE.parents[1] / "benchmarks"))
    from pairs import bootstrap

    table = {}
    for width, case, n, rows in found:
        per = n * int(rows[0]["reps"])
        ratios = [int(r["stock_ns"]) / int(r["fold_ns"]) for r in rows]
        stats = bootstrap(ratios, draws=2000)
        table.setdefault((width, case, n), []).append((
            statistics.median(int(r["stock_ns"]) for r in rows) / per,
            statistics.median(int(r["fold_ns"]) for r in rows) / per,
            stats["median_speedup"],
            *stats["bootstrap_95"],
            sum(x < 1 for x in ratios),
        ))  # fmt: skip
    return table


def show(path, detail):
    record = json.loads(gzip.decompress(path.read_bytes()))
    table = tabulate((w, case, n, rows) for w, _, case, n, _, rows in cells(record))
    print(record["cpu"]["model name"], "microcode", record["cpu"]["microcode"])
    for r in record["runs"]:
        print(
            r["binary"],
            r["utc"],
            f"{r['seconds']} s, steal {r['ticks']['steal']} ticks",
        )
    if detail:
        lines("bits", table)
    print(f"{sum(map(len, table.values()))} cells of {BLOCKS} blocks")


def lines(label, table):
    print(
        f"{label} case n | stock ns/element | fold ns/element | median ratios | interval envelope | losing blocks"
    )
    for (width, case, n), rows in table.items():
        stock, fold, ratio, low, high, lost = zip(*rows)
        print(
            f"{width} {case} {n} | {min(stock):.4f}-{max(stock):.4f} | "
            f"{min(fold):.4f}-{max(fold):.4f} | {min(ratio):.3f}-{max(ratio):.3f} | "
            f"{min(low):.3f}-{max(high):.3f} | {sum(lost)}/{BLOCKS * len(rows)}"
        )


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    sub = parser.add_subparsers(dest="mode", required=True)
    p = sub.add_parser("build")
    p.add_argument("out", type=Path)
    p.add_argument("--static", required=True, help="directory with a static libc")
    p = sub.add_parser("run")
    p.add_argument("folder", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--vendor", default="GenuineIntel")
    p = sub.add_parser("show")
    p.add_argument("record", type=Path, nargs="?", default=RECORD)
    p.add_argument("--detail", action="store_true")
    args = parser.parse_args()
    if args.mode == "build":
        build(args.out, args.static)
    elif args.mode == "run":
        run(args.folder.resolve(), args.out, args.vendor)
    else:
        show(args.record, args.detail)


if __name__ == "__main__":
    main()
