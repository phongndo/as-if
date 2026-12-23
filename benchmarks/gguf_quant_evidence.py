"""Replay the sessions, the record of whole files and the decisions of gguf-quant-plan.md."""

import argparse
import csv
import io
import json
import statistics
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import parts
from gguf_quant_time import (
    ARMS,
    BLOCKS,
    CELLS,
    CONTROL,
    MATRIX,
    MODEL,
    NEW,
    ORDERS,
    PARTS,
    PRIMARY,
    SEEDS,
    STOCK,
    STOCK_CLANG,
    plan,
    signature,
)
from llama_batch_evidence import host
from pairs import summarize
from record import check_build, duration, require, sha256_ok

# Last, because other studies have a driver here and a test there with the same name
sys.path.append(str(Path(__file__).resolve().parents[1] / "tests/kernels"))
from gguf_quant import ARMS as FILE_ARMS
from gguf_quant import THREADS, TYPES, sources

ROOT = Path(__file__).with_name("evidence")
FILES = ROOT / "gguf-quant-files.json"
SESSIONS = (1, 2)
REVISION = "pending"
LOWEST = 1.7
LOSS = 0.95


def check(files):
    """One part by itself: the limits of the host, its blocks and their order."""
    m = json.loads(files["manifest.json"])
    check_build(m)
    cell, part = m["cell"], m["part"]
    host(m, CELLS[cell][1])
    require(set(files) == {"manifest.json", f"{cell}.csv"}, f"{cell} {part}: files")
    require(m["plan"] == signature(cell, part), f"{cell} {part}: another plan")
    require((m["model_sha256"], m["matrix_sha256"]) == (MODEL[1], MATRIX[1]), "another model")  # fmt: skip
    rows = list(csv.DictReader(io.StringIO(files[f"{cell}.csv"].decode()), strict=True))
    want = [(str(b), str(s), link, arm) for b, s, link, arms in plan(cell, part) for arm in arms]  # fmt: skip
    require([(r["block"], r["seed"], r["link"], r["arm"]) for r in rows] == want, f"{cell} {part}: blocks or their order")  # fmt: skip
    made, programs = m["artifacts"], build(m)[1]
    require({n: sha for n, sha in made.items() if "/" not in n} == sources(), f"{cell} {part}: not built from the committed sources")  # fmt: skip
    require(all(made.get(f"{name}/llama-quantize") == sha for name, sha in programs.items()), f"{cell} {part}: timed another program than build.sh made")  # fmt: skip
    times = [int(r["ns"]) for r in rows]
    require(min(times) > 0 and sum(times) < duration(m), f"{cell} {part}: times")
    sha = m["runs"][cell]["output_sha256"]
    require(sha256_ok(sha) and all(r["sha256"] == sha for r in rows), f"{cell} {part}: files differ")  # fmt: skip
    m["rows"] = rows
    return m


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
    results: dict[str, dict[str, Any]] = {}
    for arm, runs in of.items():
        require(sorted(runs) == list(range(BLOCKS)), f"{cell} {arm}: a pair is missing")
        orders = ORDERS if cell in PRIMARY else ORDERS[:1]
        share = Counter((int(r["seed"]), r["link"]) for r in runs.values())
        each = BLOCKS // len(SEEDS) // len(orders)
        require(share == {(s, o): each for s in SEEDS for o in orders}, f"{cell} {arm}: seeds or link orders")  # fmt: skip
        results[arm] = {"seconds": statistics.median(int(r["ns"]) for r in runs.values()) / 1e9}  # fmt: skip
        if arm != STOCK:
            results[arm] |= summarize([{
                "block": str(b),
                "baseline_ns": of[STOCK][b]["ns"], "candidate_ns": r["ns"],
                "baseline_hash": of[STOCK][b]["sha256"], "candidate_hash": r["sha256"],
            } for b, r in runs.items()])  # fmt: skip
            results[arm]["orders"] = [statistics.median(
                int(of[STOCK][b]["ns"]) / int(r["ns"]) for b, r in runs.items() if r["link"] == o
            ) for o in orders]  # fmt: skip
            results[arm]["cells"] = [statistics.median(
                int(of[STOCK][b]["ns"]) / int(r["ns"]) for b, r in runs.items() if (r["link"], int(r["seed"])) == (o, s)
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
    """No part of the second session may start before the first session has ended. The clock counts whole seconds."""
    require(max(c["end"] for c in first) <= min(c["start"] for c in second), "the sessions overlap")  # fmt: skip


def whole_files(path, timed):
    """The record of `tests/kernels/gguf_quant.py files`: the timed programs, all types, one SHA-256 per type."""
    record = json.loads(path.read_text())
    programs = record["programs"]
    require(set(programs) == set(FILE_ARMS), "programs")
    require(all(programs[arm] == timed[arm] for arm in ARMS), "other programs timed")
    require((record["model"], record["matrix"]) == (MODEL[1], MATRIX[1]), "another model")  # fmt: skip
    want = {t + m for t in TYPES for m in ("", "-matrix")}
    require(set(record["files"]) == want, "file types")
    runs = {f"{arm}-{n}" for arm in FILE_ARMS for n in THREADS}
    for cell, found in record["files"].items():
        require(set(found) == runs, f"{cell}: runs")
        require(len(set(found.values())) == 1, f"{cell}: files differ")
    require(len({f[f"{STOCK}-1"] for f in record["files"].values()}) == len(want), "two types gave one file")  # fmt: skip
    print(f"small model: {len(want)} file types, {len(want) * len(runs)} files, one SHA-256 per type")  # fmt: skip


def archive(cell, session):
    return ROOT / f"gguf-quant-{cell}-{session}.tar.gz"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save", nargs=2, type=Path, metavar="DIR", help="first archive two sessions, each with one directory per cell")  # fmt: skip
    p.add_argument("--files", type=Path, help="with --save, the record of whole files")
    a = p.parse_args()
    if bool(a.save) != bool(a.files):
        p.error("--save and --files belong together")
    if a.save:
        FILES.write_bytes(a.files.read_bytes())
        for cell, n in PARTS.items():
            if cell in PRIMARY or all((d / cell / str(n - 1)).exists() for d in a.save):
                for s, d in zip(SESSIONS, a.save, strict=True):
                    parts.save(d / cell, n, archive(cell, s), check)
    results, shas, sessions = {}, {}, {s: [] for s in SESSIONS}
    for cell in CELLS:
        if cell not in PRIMARY and not any(archive(cell, s).exists() for s in SESSIONS):
            print(f"{cell}: not in both sessions, no claim")
            continue
        for s in SESSIONS:
            found = read(cell, archive(cell, s))
            sessions[s].append(found)
            # The number of threads does not change the file
            require(shas.setdefault(CELLS[cell][0], found["sha"]) == found["sha"], f"{cell}: another file")  # fmt: skip
            for arm, r in found["results"].items():
                results[cell, arm, s] = r
                line = f"{cell:14} session {s} {arm:12} {r['seconds']:7.3f} s"
                if arm != STOCK:
                    low, high = r["bootstrap_95"]
                    line += f"  {r['median_speedup']:.3f} [{low:.3f}, {high:.3f}]"
                    if cell in PRIMARY:
                        a, b = r["orders"]
                        line += f"  link orders {a:.3f} and {b:.3f}"
                        if max(a, b) / min(a, b) > 1.03:
                            line += ", MORE THAN 3% APART"
                print(line)
            print(
                f"{'':14} {found['excluded']} parts excluded for their host, {found['again']} inputs read again into the page cache"
            )
    separate(*sessions.values())
    revision, programs, _ = made = sessions[1][0]["build"]
    require(all(c["build"] == made for f in sessions.values() for c in f), "the cells differ in their build")  # fmt: skip
    require(revision.startswith(REVISION), "wrong revision")
    require(set(programs) == {arm + o for arm in ARMS for o in ORDERS}, "programs")
    require(len(set(programs.values())) == len(programs), "two programs are equal")
    spent = [sum(c["ns"] for c in f) / 6e10 for f in sessions.values()]
    print("accepted parts took", ", ".join(f"{t:.1f}" for t in spent), "minutes")
    whole_files(FILES, programs)
    for s in SESSIONS:
        r = results["q4_k_m", STOCK_CLANG, s]
        require(r["bootstrap_95"][1] < 1, "stock from Clang is not the weaker baseline")
    marks = {}
    for cell in dict.fromkeys(c for c, _, _ in results):
        cells = [results[cell, NEW, s]["cells"] for s in SESSIONS]
        if mark := judge(cell, cells):
            marks[cell] = mark
            print(f"{cell}: {mark}, a median below {LOSS} in", "; ".join(" ".join(f"{m:.3f}" for m in c) for c in cells))  # fmt: skip
    require("BLOCKS" not in marks.values(), f"losses block: {marks}")
    bound = min(
        results[c, NEW, s]["bootstrap_95"][0] for c in PRIMARY for s in SESSIONS
    )
    order = min(
        t for c in PRIMARY for s in SESSIONS for t in results[c, NEW, s]["orders"]
    )
    print(f"primary: lowest bound {bound:.3f}, lowest median of a link order {order:.3f}, claimed {LOWEST}")  # fmt: skip
    require(min(bound, order) > LOWEST, "the primary claim fails")


if __name__ == "__main__":
    main()
