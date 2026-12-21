"""Replay the private T4 pilot. See cuda-root-plan.md.

Check the captured words, source identities, device records and trial
design separately. This can verify an archive without rerunning a GPU.
"""

import argparse
import csv
import hashlib
import io
import json
import math
import re
import statistics
import struct
import sys
from pathlib import Path

from pairs import bootstrap

ROOT = Path(__file__).resolve().parents[1]
DIR = Path(__file__).with_name("evidence") / "cubic"
LOG_SHA = "203d5a3ec76c92bcd50a0916ab495569fbabe27bbdbf19d3507682515f1e1237"
sys.path[:0] = [str(ROOT), str(ROOT / "tests/cross")]
from tests.colab import bundle, transfer
from tests.cross import cubic_grid, trees
from tests.cross.staged_grid import N, Q, fixed, fma, normalized_word, root_sig, round24

del sys.path[:2]

# Output words and units of work, respectively.
WORK = {
    "four": (1 << 20, 1 << 26),
    "one": (1 << 18, 1 << 26),
    "map": (1 << 24, 1 << 24),
    "mixed": (1 << 24, 1 << 24),
    "unit": (3 << 21, 1 << 21),
    "inv": (1 << 20, 1 << 26),
}
SEEDS = (11, 29, 47)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def arms(task):
    if task == "inv":
        return ("divide", "reciprocal", "cubic")
    return ("source", "explicit", "guarded", "short", "final")


def exact(lines, prefix, expected):
    require(
        [s for s in lines if s.startswith(prefix)] == expected,
        f"unexpected {prefix} records",
    )


def census(lines):
    exact(
        lines, "progress ", [f"progress {i - 1} {i << 24}" for i in range(32, 257, 32)]
    )
    counts = {"count": 1 << 32, "common": 230 << 23, "guards": 3 * 115}
    for name in [
        "seed",
        "root",
        "short_root",
        "source",
        "explicit",
        "guarded",
        "short",
        "final",
        "divide",
        "reciprocal",
        "cubic",
    ]:
        counts[name] = 0
    expected = [f"census {n} {v} ffffffff" for n, v in counts.items()]
    exact(lines, "census ", expected + ["census mutation 230 0d7ffffe"])
    exact(lines, "short_eligible ", ["short_eligible 1"])
    exact(
        lines,
        "checked ",
        [
            f"checked task={t} seed={s} arms={len(arms(t))} outputs={n} work={u}"
            for s in SEEDS
            for t, (n, u) in WORK.items()
        ],
    )
    exact(lines, "cubic complete", ["cubic complete"])


def forced(lines):
    # Inputs x, synthetic seeds r, observed hardware estimates at x.
    probes = [
        (0x3FA97BEF, 0x3F5E797E, 0x3F5E797F),
        (0x3FFC114A, 0x3F366D09, 0x3F366D08),
        (0x406E9372, 0x3F049780, 0x3F04977F),
        (0x3F9FB52D, 0x3F652ECD, 0x3F652ECB),
        (0x407FFFFF, 0x3F000000, 0x3F000000),
        (0x3FC100C1, 0x3F29C79F, 0x3F507AB5),
        (0x3FC100C1, 0x3F29C7A2, 0x3F507AB5),
    ]
    expected = []
    cubic = cubic_grid.cubic
    for iw, ir, actual in probes:
        x, r = fixed(iw), fixed(ir)
        y = root_sig(x * N // Q) * (Q // N)
        a = round24(x * r)
        z = fma(r // 2, fma(-a, a, x), a)
        values = [
            y,
            z,
            cubic(y, r),
            cubic(z, r),
            cubic(y, r, first=round24),
            cubic(y, r, second=round24),
            cubic(x, r),
        ]
        row = [iw, ir, actual, *map(normalized_word, values)]
        expected.append("forced " + " ".join(f"{i:08x}" for i in row))
    exact(lines, "forced ", expected)


def scores(data, lines):
    n = trees.ROWS
    require(len(data) == 3 * 17 * n * 4, "score length")
    rows, source = trees.generate()
    exact(lines, "input ", ["input " + digest(source)])
    exact(
        lines,
        "sparse ",
        [
            f"sparse phase={p} q={q} words={n * q} wrong=0"
            for p in range(3)
            for q in (1, 16)
        ],
    )
    exact(
        lines,
        "winner ",
        [f"winner q={q} col={i} row={int(q == 16)}" for q in (1, 16) for i in range(q)],
    )
    patterns = {
        q: b"".join(struct.pack("<I", trees.predict(row, q)) for row in rows)
        for q in (1, 16)
    }
    cursor = 0
    view = memoryview(data)
    for phase in range(3):
        for q, base in patterns.items():
            if phase == 2:
                one = struct.pack(
                    "<II", 0x33800000 if q == 1 else 0, 0x33000000
                ) + bytes((n - 2) * 4)
            else:
                start = 4 * 17 * phase
                one = (base * (2 + n // len(rows)))[start : start + n * 4]
            for col in range(q):
                require(
                    view[cursor : cursor + 4 * n] == one,
                    f"score words {phase}/{q}/{col}",
                )
                cursor += 4 * n
    require(cursor == len(data), "score coverage")


def paired_trials(data, work, allowed):
    table = csv.reader(io.StringIO(data.decode("ascii")), strict=True)
    require(
        next(table, None) == ["task", "seed", "block", "slot", "arm", "items", "ms"],
        "timing header",
    )
    obs = {}
    for seed in SEEDS:
        for task, (_, items) in work.items():
            for block in range(-5, 30):
                values = {}
                for slot in range(len(allowed(task))):
                    row = next(table, [])
                    require(
                        len(row) == 7
                        and row[:4] == [task, str(seed), str(block), str(slot)],
                        "trial position",
                    )
                    arm = row[4]
                    require(
                        arm in allowed(task)
                        and arm not in values
                        and row[5] == str(items),
                        "work or arm",
                    )
                    ms = float(row[6])
                    require(math.isfinite(ms) and ms > 0, "timing")
                    values[arm] = ms
                if block >= 0:
                    obs.setdefault((task, seed), []).append(values)
    require(next(table, None) is None, "trailing trial")
    return obs


def read_times(data):
    return paired_trials(data, WORK, arms)


def code(data, lines):
    length = struct.unpack_from("<Q", data)[0]
    ptx, sass = data[8 : 8 + length], data[8 + length :]
    records = [s.split() for s in lines if s.startswith("code cubic ")]
    require(
        len(records) == 1 and records[0][3:] == [digest(ptx), digest(sass)],
        "instruction archive",
    )
    require(
        b".target sm_75" in ptx
        and b"fma.rp.f32" in ptx
        and b"rsqrt.approx.ftz.f32" in ptx,
        "PTX",
    )
    four = {}
    for block in sass.decode().split("Function : ")[1:]:
        m = re.search(r"chainILNS_3ArmE(\d)ELi4E", block.splitlines()[0])
        if m:
            k = int(m[1])
            require(k not in four, "duplicate chain")
            four[k] = re.findall(r"/\*([0-9a-f]{4,})\*/ +([^*/]+?) ;", block)
    require(
        set(four) == set(range(9)) and four[0] == four[1] and four[0],
        "chain disassembly",
    )
    # Static witnesses in the captured build. Other paths, including a
    # native fallback, use additional instructions.
    hot = [s for a, s in four[4] if 0x130 <= int(a, 16) <= 0x1E0]
    require(
        [s.split()[0] for s in hot]
        == [
            "MUFU.RSQ",
            "FMUL",
            "FMUL",
            "FFMA",
            "FFMA",
            "LOP3.LUT",
            "FFMA.RP",
            "ISETP.NE.AND",
            "FFMA.RP",
            "FFMA",
            "IADD3",
            "@!P0",
        ]
        and "0xfc114a" in hot[7]
        and "LOP3.LUT" in hot[-1],
        "unexpected final-only path",
    )


def source_match(lines):
    return json.loads(lines[0].removeprefix("ASIF ")) == {
        path: digest((ROOT / path).read_bytes()) for path in bundle.CUBIC
    }


def check(folder=DIR, *, current=False, capture=False):
    raw = (folder / "t4.txt").read_bytes()
    lines = raw.decode().splitlines()
    if not capture:
        require(digest(raw) == LOG_SHA, "unexpected transcript")
    require(lines and lines[0].startswith("ASIF "), "missing source manifest")
    equal = source_match(lines)
    if current or capture:
        require(equal, "source drift since recorded T4 run")
    print(
        "unarchived capture" if capture else "bbcf04ef T4 pilot",
        "allowlisted file identities",
        "unchanged" if equal else "historical only",
    )
    exact(lines, "GPU ", ["GPU Tesla T4, 7.5, 15360 MiB, 580.82.07"])
    exact(
        lines,
        "pilot ",
        [
            "pilot name=Tesla T4 arch=7.5 sm=40 memory=15637086208 warp=32 runtime=13000 driver_api=13000"
        ]
        * 2,
    )
    exact(lines, "sgemm ", ["sgemm TN 151936 4096 cuBLAS=130101 mode=0"])
    census(lines)
    forced(lines)
    files = transfer.pieces(folder, lines, "cubic")
    scores(files["scores"], lines)
    code(files["cubic-code"], lines)
    return read_times(files["cubic-times"])


def report(obs):
    for task in WORK:
        base, *candidates = arms(task)
        for arm in candidates:
            times = []
            speed = []
            for seed in SEEDS:
                sample = obs[task, seed]
                times.append(statistics.median(row[arm] for row in sample))
                speed.append(bootstrap([row[base] / row[arm] for row in sample]))
            ratios = [s["median_speedup"] for s in speed]
            lo, hi = zip(*(s["bootstrap_95"] for s in speed), strict=True)
            print(
                task,
                base,
                arm,
                f"{min(ratios):.4f}–{max(ratios):.4f}",
                f"[{min(lo):.4f}–{max(hi):.4f}]",
                f"{min(times):.5f}–{max(times):.5f}ms",
            )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    inputs = p.add_mutually_exclusive_group()
    inputs.add_argument(
        "--capture", type=Path, help="check an unarchived rerun with the same sources"
    )
    inputs.add_argument(
        "--current", action="store_true", help="require unchanged device source set"
    )
    args = p.parse_args()
    if args.capture is not None:
        report(check(args.capture, capture=True))
    else:
        report(check(current=args.current))
