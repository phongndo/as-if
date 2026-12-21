"""Replay the direct-root T4 run and paired contrasts without CUDA."""

import argparse
import json
import re
import statistics
import struct
from pathlib import Path

import direct_graph
from cubic import (
    ROOT,
    SEEDS,
    bundle,
    digest,
    exact,
    paired_trials,
    require,
    transfer,
)
from cubic import WORK as CUBIC_WORK
from pairs import bootstrap

DIR = Path(__file__).with_name("evidence") / "direct"
LOG_SHA = "f1828bb770e7f2a3bb21725079f30dbec8de08fb7be3874d25f6f67b90465592"
WORK = {k: v for k, v in CUBIC_WORK.items() if k != "inv"}
ORDER = ("native", "late", "normal", "linear", "wide", "staged", "g", "gn")
STRIDE = 1 << 23


def arms(task):
    return [a for a in ORDER[:5] if a != "normal" or task != "mixed"]


def source_match(lines):
    return json.loads(lines[0].removeprefix("ASIF ")) == {
        path: digest((ROOT / path).read_bytes()) for path in bundle.BATCHES["direct"]
    }


def device(lines, name):
    exact(lines, "GPU ", ["GPU Tesla T4, 7.5, 15360 MiB, 580.82.07"])
    exact(
        lines,
        "pilot ",
        [
            "pilot name=Tesla T4 arch=7.5 sm=40 memory=15637086208 warp=32 runtime=13000 driver_api=13000"
        ],
    )
    exact(lines, "Cuda compilation", ["Cuda compilation tools, release 13.0, V13.0.88"])
    exact(
        lines,
        "compile ",
        [
            (
                "compile nvcc -std=c++17 -O3 -arch=sm_75 --fmad=false --ftz=false "
                f"--prec-div=true --prec-sqrt=true -Xcompiler=-ffp-contract=off --keep {name}.cu -lcublas -o {name}"
            )
        ],
    )


def metadata(lines):
    device(lines, "direct")
    exact(lines, "forced ", ["forced 3f000001 3f000000 3f16209f 1"])
    exact(lines, "mutated ", ["mutated 8388608 rejected"])
    exact(lines, "exponent ", [f"exponent {i} complete" for i in range(0, 255, 32)])
    exact(
        lines,
        "checked ",
        [
            f"checked {t} seed={s} arms={len(arms(t))} outputs={n} work={work}"
            for s in SEEDS
            for t, (n, work) in WORK.items()
        ],
    )
    exact(lines, "direct complete", ["direct complete"])


def census(data, lines):
    # Staged counts and first disagreements follow from direct_count.cpp.
    # The counts of estimates outside 1.75 U are measured, device-specific.
    rows = ["exponent,arm,seen,wrong,first,outside_tight"]
    counts = {a: [0, 0, 0] for a in ORDER}
    for e in range(255):
        n = STRIDE - (e == 0)
        for a in ORDER:
            if not e and a in ("normal", "gn"):
                continue
            wrong, first, outside = 0, 0xFFFFFFFF, 0
            if a == "staged":
                wrong, offset = (
                    (1938864, 3) if not e else (2907055, 1) if e & 1 else (1455737, 2)
                )
                first = STRIDE * e + offset
            if a in ("g", "gn"):
                outside = 7665 if not e else 0 if e & 1 else 11759
            rows.append(f"{e},{a},{n},{wrong},{first:08x},{outside}")
            counts[a][0] += n
            counts[a][1] += wrong
            counts[a][2] += outside
    require(data == ("\n".join(rows) + "\n").encode(), "exponent census")
    exact(
        lines,
        "census ",
        [f"census {a} n={n} wrong={w}" for a, (n, w, _) in counts.items()],
    )
    return counts


def listing(data, lines, name):
    require(len(data) > 8, "code header")
    size = struct.unpack_from("<Q", data)[0]
    ptx, sass = data[8 : 8 + size], data[8 + size :]
    record = [s for s in lines if s.startswith("code ")]
    require(
        len(record) == 1
        and re.fullmatch(
            f"code {name} [0-9a-f]{{64}} {digest(ptx)} {digest(sass)}", record[0]
        ),
        "instruction archive",
    )
    require(
        all(
            s in ptx
            for s in (
                b".target sm_75",
                b"mul.rp.f32",
                b"rsqrt.approx.f32",
                b"rsqrt.approx.ftz.f32",
                b"sqrt.rn.f64",
                b"rcp.rn.f64",
            )
        ),
        "PTX",
    )
    return sass.decode()


def code(data, lines):
    assembly = listing(data, lines, "direct")
    # Identify the actual native comparator, independently of the fast paths.
    native = [
        b
        for b in assembly.split("Function : ")[1:]
        if "pointwiseILNS_3ArmE0E" in b.splitlines()[0]
    ]
    require(len(native) == 1, "native map")
    ops = direct_graph.parse(native[0])
    require(
        [s.split()[0] for s in ops[17:31]]
        == [
            "LOP3.LUT",
            "MOV",
            "LOP3.LUT",
            "IADD3",
            "MUFU.RSQ",
            "@!P0",
            "FMUL",
            "FFMA",
            "FFMA",
            "FFMA",
            "FFMA",
            "FMUL",
            "FFMA",
            "LEA.HI.SX32",
        ]
        and "0x3ec00000" in ops[18],
        "native rescaling and correction",
    )
    direct_graph.validate(assembly)


def check(folder=DIR, *, current=False, capture=False):
    raw = (folder / "t4.txt").read_bytes()
    lines = raw.decode().splitlines()
    if not capture:
        require(digest(raw) == LOG_SHA, "unexpected transcript")
    require(lines and lines[0].startswith("ASIF "), "missing source manifest")
    exact(lines, "ASIF ", [lines[0], "ASIF END direct.py"])
    equal = source_match(lines)
    if current or capture:
        require(equal, "source drift since recorded T4 run")
    metadata(lines)
    files = transfer.pieces(folder, lines, "direct")
    counts = census(files["direct-check"], lines)
    code(files["direct-code"], lines)
    trials = paired_trials(files["direct-times"], WORK, arms)
    print(
        "new capture" if capture else "2a2990c0 T4",
        "sources unchanged" if equal else "historical only",
    )
    print(
        "native/late/linear/wide",
        counts["native"][0],
        "normal",
        counts["normal"][0],
        "staged disagreements",
        counts["staged"][1],
        "outside tight",
        counts["g"][2],
        counts["gn"][2],
    )
    return trials


def report(obs):
    print(
        "task arm paired ratios by seed, pooled median [bootstrap 95%], median event ms"
    )
    for task in WORK:
        base, *others = arms(task)
        records = [obs[task, seed] for seed in SEEDS]
        for arm in others:
            times = [r[arm] for trial in records for r in trial]
            groups = [[r[base] / r[arm] for r in trial] for trial in records]
            pooled = bootstrap([v for group in groups for v in group])
            lo, hi = pooled["bootstrap_95"]
            print(
                task,
                arm,
                *(f"{statistics.median(group):.4f}" for group in groups),
                f"{pooled['median_speedup']:.4f} [{lo:.4f}, {hi:.4f}]",
                f"{statistics.median(times):.6f}",
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--current", action="store_true")
    options.add_argument(
        "--capture", type=Path, help="same T4 configuration, fresh measurements"
    )
    args = parser.parse_args()
    report(
        check(args.capture, capture=True)
        if args.capture
        else check(current=args.current)
    )
