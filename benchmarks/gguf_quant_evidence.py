"""Replay the sessions, the record of whole files and the decisions of gguf-quant-plan.md, or of gguf-quant-iq-plan.md with --iq."""

import argparse
import csv
import io
import itertools
import json
import statistics
import sys
from collections import Counter
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any, NamedTuple

import parts
from gguf_quant_time import (
    ARMS,
    BLOCKS,
    CELLS,
    CONTROL,
    IQ_ARMS,
    IQ_CELLS,
    IQ_CLONES,
    IQ_NEW,
    IQ_PRIMARY,
    K_CELLS,
    MATRIX,
    MODEL,
    NEW,
    ORDERS,
    PARTS,
    PRIMARY,
    SEEDS,
    STOCK,
    STOCK_CLANG,
    baseline,
    inputs_of,
    plan,
    signature,
)
from llama_batch_evidence import ZONE, host
from pairs import summarize
from record import check_build, duration, require, sha256_ok

# Last, because other studies have a driver here and a test there with the same name
sys.path.append(str(Path(__file__).resolve().parents[1] / "tests/kernels"))
import gguf_quant_iq
from gguf_quant import ARMS as FILE_ARMS
from gguf_quant import COMPILERS, RELEASE, THREADS, TYPES, sources

ROOT = Path(__file__).with_name("evidence")
FILES = ROOT / "gguf-quant-files.json"
IQ_FILES = ROOT / "gguf-quant-iq-files.json"
SESSIONS = (1, 2)
REVISION = "05e0b2851e3446e869baa5591ee4d79e07c0fed5"
IQ_REVISION = "e656b3d77ea265b80a38103380b446173585658e"
LOWEST = 1.7
IQ_LOWEST = {IQ_NEW: 1.5, IQ_CLONES: 2.0}
LOSS = 0.95
# Of quiet time for a session, rejected parts included, and the hours between two sessions
LIMIT = 45 * 60 * 10**9
APART = timedelta(hours=6)


def check(files):
    """One part by itself: the limits of the host, its blocks and their order."""
    m = json.loads(files["manifest.json"])
    check_build(m)
    cell, part = m["cell"], m["part"]
    host(m, CELLS[cell][1])
    require(set(files) == {"manifest.json", f"{cell}.csv"}, f"{cell} {part}: files")
    require(m["plan"] == signature(cell, part), f"{cell} {part}: another plan")
    require((m["model_sha256"], m["matrix_sha256"]) == tuple(sha for _, sha in inputs_of(cell)), "another model")  # fmt: skip
    rows = list(csv.DictReader(io.StringIO(files[f"{cell}.csv"].decode()), strict=True))
    want = [(str(b), str(s), link, arm) for b, s, link, arms in plan(cell, part) for arm in arms]  # fmt: skip
    require([(r["block"], r["seed"], r["link"], r["arm"]) for r in rows] == want, f"{cell} {part}: blocks or their order")  # fmt: skip
    made, programs = m["artifacts"], build(m)[1]
    # The K programs have the options of a release. The IQ programs were built and measured before release.sh, see the plans
    release = cell not in IQ_CELLS
    require(any(p.name in made for p in RELEASE) == release, f"{cell} {part}: {'not ' if release else ''}built by release.sh")  # fmt: skip
    # iq/build.sh also records the lists that build.sh wrote for its baselines
    lists = set() if release else {f"built-{cc}.txt" for cc in COMPILERS}
    require(lists <= set(made), f"{cell} {part}: no list of the baselines")
    require({n: sha for n, sha in made.items() if "/" not in n and n not in lists} == sources(release), f"{cell} {part}: not built from the committed sources")  # fmt: skip
    if cell in IQ_CELLS:
        require({n: sha for n, sha in made.items() if n.startswith("iq/")} == gguf_quant_iq.sources(), f"{cell} {part}: not built from the committed sources")  # fmt: skip
    require(
        len(set(programs.values())) == len(programs),
        f"{cell} {part}: two programs are equal",
    )
    require(all(made.get(f"{name}/llama-quantize") == sha for name, sha in programs.items()), f"{cell} {part}: timed another program than build.sh made")  # fmt: skip
    times = [int(r["ns"]) for r in rows]
    require(min(times) > 0 and sum(times) < duration(m), f"{cell} {part}: times")
    sha = m["runs"][cell]["output_sha256"]
    require(sha256_ok(sha) and all(r["sha256"] == sha for r in rows), f"{cell} {part}: files differ")  # fmt: skip
    m["rows"] = rows
    return m


class Study(NamedTuple):
    cells: tuple[str, ...]
    primary: tuple[str, ...]
    arms: tuple[str, ...]
    lowest: dict[
        str, float
    ]  # the patched arms that carry a claim, and what the lower end of the interval must exceed
    files: Path
    revision: str
    file_arms: tuple[str, ...]
    types: tuple[
        str, ...
    ]  # of the whole files, with "-matrix" for those with an importance matrix


K = Study(K_CELLS, tuple(c for c in PRIMARY if c not in IQ_PRIMARY), ARMS, {NEW: LOWEST}, FILES, REVISION,
          FILE_ARMS, tuple(t + m for t in TYPES for m in ("", "-matrix")))  # fmt: skip
IQ = Study(tuple(IQ_CELLS), IQ_PRIMARY, IQ_ARMS, IQ_LOWEST, IQ_FILES, IQ_REVISION, gguf_quant_iq.ARMS, gguf_quant_iq.CELLS)  # fmt: skip


def build(m):
    """What must be the same in every part: the revision, the timed programs and all that build.sh recorded."""
    return m["revision"], {Path(k).parent.name: v["sha256"] for k, v in m["libraries"].items()}, m["artifacts"]  # fmt: skip


def pooled(cell, rows):
    """The rule for the pairs of all parts together: 30 for each comparison, ten for each seed, one output.
    In the primary cells five of the ten have each link order, and each order gets a median of its own."""
    require(len({r["sha256"] for r in rows}) == 1, f"{cell}: files differ")
    of = {arm: {} for arm in CELLS[cell][2]}
    for r in rows:
        require(int(r["block"]) not in of[r["arm"]], f"{cell}: a pair twice")
        of[r["arm"]][int(r["block"])] = r
    stock = baseline(cell)
    results: dict[str, dict[str, Any]] = {}
    for arm, runs in of.items():
        require(sorted(runs) == list(range(BLOCKS)), f"{cell} {arm}: a pair is missing")
        orders = ORDERS if cell in PRIMARY else ORDERS[:1]
        share = Counter((int(r["seed"]), r["link"]) for r in runs.values())
        each = BLOCKS // len(SEEDS) // len(orders)
        require(share == {(s, o): each for s in SEEDS for o in orders}, f"{cell} {arm}: seeds or link orders")  # fmt: skip
        results[arm] = {"seconds": statistics.median(int(r["ns"]) for r in runs.values()) / 1e9}  # fmt: skip
        if arm != stock:
            results[arm] |= summarize([{
                "block": str(b),
                "baseline_ns": of[stock][b]["ns"], "candidate_ns": r["ns"],
                "baseline_hash": of[stock][b]["sha256"], "candidate_hash": r["sha256"],
            } for b, r in runs.items()])  # fmt: skip
            results[arm]["orders"] = [statistics.median(
                int(of[stock][b]["ns"]) / int(r["ns"]) for b, r in runs.items() if r["link"] == o
            ) for o in orders]  # fmt: skip
            results[arm]["cells"] = [statistics.median(
                int(of[stock][b]["ns"]) / int(r["ns"]) for b, r in runs.items() if (r["link"], int(r["seed"])) == (o, s)
            ) for o in orders for s in SEEDS]  # fmt: skip
    return results


def read(cell, path):
    """All parts of a cell: from one build, and with the pooled rule."""
    found, excluded = parts.load_parts(path, check)
    require([(m["cell"], m["part"]) for m in found] == [(cell, i) for i in range(PARTS[cell])], f"{cell}: parts")  # fmt: skip
    require(all(build(m) == build(found[0]) for m in found), f"{cell}: the parts differ in their build")  # fmt: skip
    sha = found[0]["runs"][cell]["output_sha256"]
    if cell == CONTROL:
        require(found[0].get("control_sha256") == sha, f"{cell}: nothing shows that it is a control")  # fmt: skip
    return {
        "results": pooled(cell, [r for m in found for r in m["rows"]]),
        "sha": sha,
        "build": build(found[0]),
        "ns": sum(map(duration, found)),
        # The archive names the rejected parts without their length. Each counts like the longest accepted one
        "used": sum(map(duration, found)) + len(excluded) * max(map(duration, found)),
        "excluded": len(excluded),
        "again": sum(m["inputs_read_again"] for m in found),
        "start": min(m["utc_start"] for m in found),
        "end": max(m["utc_end"] for m in found),
    }


def judge(name, sessions):
    """The plan's rule for losses. For each session the medians of its cells, one for each link order and seed."""
    lost = [sum(m < LOSS for m in cells) for cells in sessions]
    if not any(lost):
        return ""
    if name == CONTROL:
        return "control"
    return "BLOCKS" if max(lost) >= 2 else "accident"


def separate(first, second):
    """The second session starts after the first has ended, on a later day of the host and at least six hours later."""
    ended, started = (
        datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%S%z").astimezone(ZONE)
        for stamp in (max(c["end"] for c in first), min(c["start"] for c in second))
    )
    require(ended <= started, "the sessions overlap")
    require(ended.date() < started.date() and started - ended >= APART, "the sessions are not on two days")  # fmt: skip


def in_order(session):
    """The plan runs the cells one after the other: none starts before the one before it has all its parts."""
    for before, after in itertools.pairwise(session):
        require(before["end"] <= after["start"], "a cell started before the one before it was complete")  # fmt: skip


def on_time(sessions):
    """For each cell, in the order of the table, whether it was complete within the limit in every session."""
    return [
        all(sum(c["used"] for c in found[: i + 1]) <= LIMIT for found in sessions)
        for i in range(len(sessions[0]))
    ]


def whole_files(path, made, study=K):
    """The record of `tests/kernels/gguf_quant.py files`: the programs of the timed build, all types, one SHA-256 per type.
    `made` is all that build.sh recorded, also the programs that nobody timed."""
    record = json.loads(path.read_text())
    programs = record["programs"]
    require(programs == {arm: made.get(f"{arm}/llama-quantize") for arm in study.file_arms}, "programs of another build")  # fmt: skip
    require(all(map(sha256_ok, programs.values())), "a program without a hash")
    require(len(set(programs.values())) == len(programs), "two programs of the whole files are equal")  # fmt: skip
    require((record["model"], record["matrix"]) == (MODEL[1], MATRIX[1]), "another model")  # fmt: skip
    want = set(study.types)
    require(set(record["files"]) == want, "file types")
    runs = {f"{arm}-{n}" for arm in study.file_arms for n in THREADS}
    for cell, found in record["files"].items():
        require(set(found) == runs, f"{cell}: runs")
        require(all(map(sha256_ok, found.values())), f"{cell}: a file without a hash")
        require(len(set(found.values())) == 1, f"{cell}: files differ")
    require(len({f[f"{STOCK}-1"] for f in record["files"].values()}) == len(want), "two types gave one file")  # fmt: skip
    print(f"small model: {len(want)} file types, {len(want) * len(runs)} files, one SHA-256 per type")  # fmt: skip


def archive(cell, session):
    return ROOT / f"gguf-quant-{cell}-{session}.tar.gz"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save", nargs=2, type=Path, metavar="DIR", help="first archive two sessions, each with one directory per cell")  # fmt: skip
    p.add_argument("--files", type=Path, help="with --save, the record of whole files")
    p.add_argument("--iq", action="store_true", help="the study of the IQ types")
    a = p.parse_args()
    study = IQ if a.iq else K
    if bool(a.save) != bool(a.files):
        p.error("--save and --files belong together")
    if a.save:
        study.files.write_bytes(a.files.read_bytes())
        for cell in study.cells:
            n = PARTS[cell]
            if cell in study.primary or all(
                (d / cell / str(n - 1)).exists() for d in a.save
            ):
                for s, d in zip(SESSIONS, a.save, strict=True):
                    parts.save(d / cell, n, archive(cell, s), check)
    results, shas, timed = {}, {}, []
    # How many cells come before the first one that is not in both sessions
    whole = len(study.cells)
    for cell in study.cells:
        if cell in study.primary or any(archive(cell, s).exists() for s in SESSIONS):
            timed.append(cell)
        else:
            whole = min(whole, len(timed))
            print(f"{cell}: not in both sessions, no claim for it or a later cell")
    sessions = {s: [read(cell, archive(cell, s)) for cell in timed] for s in SESSIONS}
    for i, (cell, good) in enumerate(zip(timed, on_time([*sessions.values()]), strict=True)):  # fmt: skip
        good = good and i < whole
        for s in SESSIONS:
            found = sessions[s][i]
            # The number of threads does not change the file
            require(shas.setdefault((inputs_of(cell)[0], CELLS[cell][0]), found["sha"]) == found["sha"], f"{cell}: another file")  # fmt: skip
            if not good:
                continue
            for arm, r in found["results"].items():
                results[cell, arm, s] = r
                line = f"{cell:14} session {s} {arm:12} {r['seconds']:7.3f} s"
                if arm != baseline(cell):
                    low, high = r["bootstrap_95"]
                    line += f"  {r['median_speedup']:.3f} [{low:.3f}, {high:.3f}]"
                    if cell in PRIMARY:
                        one, other = r["orders"]
                        line += f"  link orders {one:.3f} and {other:.3f}"
                        if max(one, other) / min(one, other) > 1.03:
                            line += ", MORE THAN 3% APART"
                print(line)
            print(
                f"{'':14} {found['excluded']} parts excluded for their host, {found['again']} inputs read again into the page cache"
            )
        if not good:
            require(cell not in study.primary, f"{cell}: not within the 45 minutes")
            print(
                f"{cell}: not within the 45 minutes or after a missing cell, no claim"
            )
    separate(*sessions.values())
    for found in sessions.values():
        in_order(found)
    revision, programs, built = made = sessions[1][0]["build"]
    require(all(c["build"] == made for f in sessions.values() for c in f), "the cells differ in their build")  # fmt: skip
    require(revision.startswith(study.revision), "wrong revision")
    require(
        set(programs) == {arm + o for arm in study.arms for o in ORDERS}, "programs"
    )
    require(len(set(programs.values())) == len(programs), "two programs are equal")
    spent = [sum(c["ns"] for c in f) / 6e10 for f in sessions.values()]
    print("accepted parts took", ", ".join(f"{t:.1f}" for t in spent), "minutes")
    used = [sum(c["used"] for c in f) / 6e10 for f in sessions.values()]
    print("with the rejected ones", ", ".join(f"{t:.1f}" for t in used), "minutes")
    whole_files(study.files, built, study)
    for s in () if a.iq else SESSIONS:
        r = results["q4_k_m", STOCK_CLANG, s]
        require(r["bootstrap_95"][1] < 1, "stock from Clang is not the weaker baseline")
    marks = {}
    for cell, new in dict.fromkeys((c, n) for c, n, _ in results if n in study.lowest):
        cells = [results[cell, new, s]["cells"] for s in SESSIONS]
        if mark := judge(cell, cells):
            marks[cell, new] = mark
            print(f"{cell} {new}: {mark}, a median below {LOSS} in", "; ".join(" ".join(f"{m:.3f}" for m in c) for c in cells))  # fmt: skip
    require("BLOCKS" not in marks.values(), f"losses block: {marks}")
    for new, lowest in study.lowest.items():
        found = [results[c, new, s] for c in study.primary for s in SESSIONS]
        bound = min(r["bootstrap_95"][0] for r in found)
        order = min(t for r in found for t in r["orders"])
        print(f"primary, {new}: lowest bound {bound:.3f}, lowest median of a link order {order:.3f}, claimed {lowest}")  # fmt: skip
        require(min(bound, order) > lowest, f"the primary claim fails for {new}")


if __name__ == "__main__":
    main()
