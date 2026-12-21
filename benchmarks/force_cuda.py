"""Audit the T4 force archive on a CPU. See force-cuda-plan.md."""

import argparse
import functools
import io
import json
import math
import re
import statistics
import struct
from pathlib import Path
from typing import TYPE_CHECKING

import direct
import force_graph
import force_reference as ref
from cubic import ROOT, SEEDS, bundle, digest, exact, paired_trials, require, transfer
from pairs import bootstrap
from reference_import import references

if TYPE_CHECKING:
    from tests.oracle.direct_finish import hard_pairs
    from tests.oracle.direct_seeds import P, cubic_finish
else:
    with references("oracle", "direct_finish", "direct_seeds", "midpoint_strips"):
        from direct_finish import hard_pairs
        from direct_seeds import P, cubic_finish

DIR = Path(__file__).with_name("evidence") / "force"
LOG_SHA = "ac8664acf880c99274274fe75237dd3d5bb8aa9f68126f30f8463164fa95c15f"
CPU_SHA = "32b41fd32fce592838904af9877c45157cc620a5adf96cd8cc6dae2db614d89b"
CPU_SRC = "71e9b8e1a37250ab96edce03885785c32eb1631ddeb2c19d90ea0cd90d15720a"
SIZES = (4096, 20480, 40960)
TASKS = [(n, 128, 4) for n in SIZES] + [(20480, 256, 8)]
WORK = {f"{n}x{tile}": (3 * n, n * n) for n, tile, _ in TASKS}
ARMS = ("native", "late", "normal", "nearest", "linear", "wide", "raw")


def source_match(lines):
    return (
        json.loads(lines[0].removeprefix("ASIF "))
        == {p: digest((ROOT / p).read_bytes()) for p in bundle.BATCHES["force"]}
        and digest((ROOT / "tests/oracle/force_reference.cpp").read_bytes()) == CPU_SRC
    )


def metadata(lines):
    direct.device(lines, "force")
    exact(
        lines,
        "qualified ",
        [
            "qualified normal=0 inputs=767 forced=1152 standard_failure=1",
            "qualified normal=1 inputs=762 forced=1143 standard_failure=1",
        ],
    )
    exact(lines, "normal census", ["normal census 2130706432 controls 8388608"])
    exact(
        lines,
        "checked ",
        [
            f"checked n={n} tile={tile} unroll={u} seed={s} words={3 * n} exact=6 raw=1"
            for s in SEEDS
            for n, tile, u in TASKS
        ],
    )
    exact(lines, "force complete", ["force complete"])


def word(value):
    return struct.unpack("<I", struct.pack("<f", value))[0]


def value(word):
    return struct.unpack("<f", struct.pack("<I", word))[0]


@functools.cache
def forbidden():
    """Recover raw tests without parsing linear_witness.h or its lift code."""
    triples = {}
    for x, g, q, _, _ in hard_pairs():
        if cubic_finish(x, g, 0xA00000) == q:
            continue
        for k in range(-76, 64):
            raw = math.ldexp(x / P, 2 * k)
            i = word(raw)
            if value(i) != raw:
                continue
            correct = word(math.ldexp(q / P, -k))
            bad = word(math.ldexp(g / P, -k))
            original, scale, target, values = triples.setdefault(i, (x, k, correct, []))
            require((original, scale, target) == (x, k, correct), "orbit collision")
            values.append(bad)
    require(
        len(triples) == 767 and sum(len(t[-1]) for t in triples.values()) == 1152,
        "bad-pair coverage",
    )
    return sorted(triples.items())


def census(data):
    table = iter(data.decode("ascii").splitlines())
    observations = {}
    medians = []
    for normal in range(2):
        count = 0
        for raw, (x, k, q, bad) in forbidden():
            if normal and raw < (1 << 23):
                continue
            row = next(table, "").split(",")
            fields = (raw, q, *sorted(bad), *([0] if len(bad) == 1 else []))
            require(
                len(row) == 7
                and row[:-1] == ["seed", str(normal), *(f"{f:08x}" for f in fields)]
                and re.fullmatch("[0-9a-f]{8}", row[-1]),
                "probe record",
            )
            got = int(row[-1], 16)
            require(0 < got < 0x7F800000 and got not in bad, "forbidden estimate")
            g = math.ldexp(value(got), k) * P
            require(
                g.is_integer()
                and (P - 5) ** 2 * P <= x * int(g) ** 2 <= (P + 5) ** 2 * P,
                "estimate bound",
            )
            require(
                cubic_finish(x, int(g), 0xA00000) == math.ldexp(value(q), k) * P,
                "linear correction",
            )
            observations.setdefault(x, set()).add(int(g))
            count += 1
        require(count == (762 if normal else 767), "probe count")
        events = []
        for block in range(-5, 30):
            row = next(table, "").split(",")
            require(
                len(row) == 4 and row[:3] == ["probe", str(normal), str(block)],
                "qualification order",
            )
            ms = float(row[-1])
            require(math.isfinite(ms) and ms > 0, "qualification timing")
            if block >= 0:
                events.append(ms)
        medians.append(1000 * statistics.median(events))
    for exp in range(1, 255):
        controls = 8388608 if exp == 127 else 0
        require(
            next(table, None) == f"exponent,{exp},8388608,0,0,0,0,{controls}",
            "normal census",
        )
    require(next(table, None) is None, "trailing census")
    return medians, {
        word(x / P): sorted(word(g / P) for g in gs) for x, gs in observations.items()
    }


def cpu_pins():
    raw = (DIR / "cpu.txt").read_bytes()
    require(digest(raw) == CPU_SHA, "CPU transcript")
    pins = {}
    for row, (s, n) in zip(
        raw.decode().splitlines(), ((s, n) for s in SEEDS for n in SIZES), strict=True
    ):
        seed, size, inputs, exact = row.split()
        require((s, n) == (int(seed), int(size)), "CPU record order")
        pins[s, n] = inputs, exact
    return pins


def outputs(data):
    records = json.loads(data)
    expect = [(s, n, t, u) for s in SEEDS for n, t, u in TASKS]
    pins = cpu_pins()
    seen = {}
    for record, (s, n, t, u) in zip(records, expect, strict=True):
        require(
            set(record)
            == {
                "seed",
                "n",
                "tile",
                "unroll",
                "input_sha256",
                "direct_sha256",
                "raw_sha256",
                "raw_wrong",
                "raw_max_abs",
                "sample",
            },
            "result fields",
        )
        require(
            tuple(record[k] for k in ("seed", "n", "tile", "unroll")) == (s, n, t, u),
            "frame order",
        )
        require(
            (record["input_sha256"], record["direct_sha256"]) == pins[s, n],
            "CPU agreement",
        )
        wrong, err = record["raw_wrong"], record["raw_max_abs"]
        require(
            re.fullmatch("[0-9a-f]{64}", record["raw_sha256"])
            and record["raw_sha256"] != record["direct_sha256"]
            and type(wrong) is int
            and 0 < wrong <= 3 * n
            and math.isfinite(err)
            and err > 0,
            "raw estimate control",
        )
        samples = record["sample"]
        require(
            len(samples) == 16
            and all(re.fullmatch("[0-9a-f]{24}", r) for r in samples),
            "sample count or format",
        )
        require(
            all(samples[j] == samples[j + 1] for j in (6, 9, 12)),
            "coincident particles",
        )
        same = {k: v for k, v in record.items() if k not in ("tile", "unroll")}
        require(seen.setdefault((s, n), same) == same, "different tile answers")
    return seen


def vectors(records, data, full):
    stream = io.BytesIO(data)
    for s in SEEDS:
        for n in SIZES:
            r = records[s, n]
            require(stream.read(8) == struct.pack("<II", n, s), "CPU header")
            require(digest(stream.read(n * 16)) == r["input_sha256"], "CPU inputs")
            if full:
                result = stream.read(n * 12)
                require(digest(result) == r["direct_sha256"], "CPU outputs")
                samples = [result[i * 12 : i * 12 + 12].hex() for i in ref.indices(n)]
            else:
                samples = [stream.read(12).hex() for _ in ref.indices(n)]
            require(samples == r["sample"], "CPU samples")
    require(not stream.read(1), "trailing CPU record")


def integer_reference(records, extended):
    rows = 0
    for s in SEEDS:
        points = ref.particles(s, max(SIZES))
        data = ref.frame(points)
        for n in SIZES:
            r = records[s, n]
            require(digest(data[: 16 * n]) == r["input_sha256"], "generated inputs")
            for i, want in zip(ref.indices(n), r["sample"], strict=True):
                if extended or (n == 4096 and i in (0, 127, 129, n - 1)):
                    require(
                        ref.acceleration(points[:n], i).hex() == want,
                        ("integer reference", s, n, i),
                    )
                    rows += 1
    print(
        "integer force check, full input frames",
        len(records),
        "acceleration triples",
        rows,
    )


def load(folder=DIR, *, current=False, capture=False):
    raw = (folder / "t4.txt").read_bytes()
    lines = raw.decode().splitlines()
    if not capture:
        require(digest(raw) == LOG_SHA, "unexpected transcript")
    require(lines and lines[0].startswith("ASIF "), "source manifest")
    exact(lines, "ASIF ", [lines[0], "ASIF END force.py"])
    equal = source_match(lines)
    if current or capture:
        require(equal, "source drift since recorded force run")
    metadata(lines)
    files = transfer.pieces(folder, lines, "force")
    return lines, files, equal


def report(obs, records):
    print(
        "task arm median event ms, native/arm by seed, pooled median [paired bootstrap 95%]"
    )
    for n, t, _ in TASKS:
        task = f"{n}x{t}"
        trials = [obs[task, s] for s in SEEDS]
        for arm in ARMS:
            ms = statistics.median(r[arm] for group in trials for r in group)
            times = f"{task} {arm} {ms:.6f}"
            if arm == "raw":
                wrong = [records[s, n]["raw_wrong"] for s in SEEDS]
                print(times, "wrong words", *wrong, "of", 3 * n)
            elif arm == "native":
                print(times)
            else:
                groups = [[r["native"] / r[arm] for r in group] for group in trials]
                pooled = bootstrap([x for group in groups for x in group])
                lo, hi = pooled["bootstrap_95"]
                print(
                    times,
                    *(f"{statistics.median(g):.4f}" for g in groups),
                    f"{pooled['median_speedup']:.4f} [{lo:.4f}, {hi:.4f}]",
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--current", action="store_true")
    options.add_argument(
        "--capture", type=Path, help="fresh T4 run, same toolchain and code generation"
    )
    options.add_argument(
        "--sample", type=Path, help="compare a fresh CPU sample with archived words"
    )
    options.add_argument(
        "--full", type=Path, help="compare full CPU frames with archived hashes"
    )
    options.add_argument(
        "--exact", action="store_true", help="integer replay of all sampled triples"
    )
    args = parser.parse_args()
    lines, files, equal = load(
        args.capture or DIR,
        current=any((args.current, args.sample, args.full, args.exact)),
        capture=bool(args.capture),
    )
    records = outputs(files["force-output"])
    if args.sample or args.full:
        vectors(records, (args.full or args.sample).read_bytes(), bool(args.full))
        print(
            "T4 force CPU",
            "full" if args.full else "sample",
            "matches all 12 GPU frames",
        )
        return
    integer_reference(records, args.exact)
    durations, observed = census(files["force-check"])
    force_graph.validate(direct.listing(files["force-code"], lines, "force"))
    obs = paired_trials(files["force-times"], WORK, lambda _: ARMS)
    print(
        "new capture" if args.capture else "601569a8 T4",
        "sources unchanged" if equal else "historical only",
    )
    print(
        "positive normals",
        254 << 23,
        "corruptions",
        1 << 23,
        "median us 767 and 762",
        *(f"{v:.3f}" for v in durations),
    )
    print("observed estimates across lifts")
    for x, gs in sorted(observed.items()):
        print(f"{x:08x}", *(f"{g:08x}" for g in gs))
    report(obs, records)


if __name__ == "__main__":
    main()
