"""Replay the whole-model sessions, the grid of batch shapes and the decisions of llama-batch-plan.md."""

import argparse
import csv
import io
import json
import statistics
from pathlib import Path

from llama_batch_time import ARMS, FILES, GROUPS, NEW, PARTS, PLACES, WAIT, orders
from pairs import bootstrap
from record import check_build, encode, load, require
from trial import digest, team_activity, wait_ok

ROOT = Path(__file__).with_name("evidence")
GRID = ROOT / "llama-batch-grid.json"
SESSIONS = (1, 2)
REVISION = ""  # set when the sessions are recorded
LARGE = ("8b", "1.5b")
LONG = ("p512", "p2048")
PRIMARY = [
    (f"{m}-8", cell, "stock") for m in LARGE for cell in ("p40", *LONG, "decode")
]
SECONDARY = PARTS["3"]  # the plan allows that the host never accepts these
# Losses that the plan names before the sessions
EXPECTED = {
    *((f"{m}-{t}", cell, "ik") for m in LARGE for t in (8, 16) for cell in LONG),
    *((f"{m}-16", "decode", "ik") for m in LARGE),
    ("bf16-16", "decode", "stock"),
    ("q8_0-16", "p40", "stock"),
    ("q8_0-16", "decode", "stock"),
}


def host(m, threads):
    """The limits of trial.py, computed again from the recorded ticks."""
    require(
        m["status"] == "complete" and not m["exploratory"] and not m["changes"],
        "not a clean, complete session",
    )
    cpus, controller = PLACES[threads]
    require(m["team_cpus"] == cpus and m["controller_cpu"] == controller, "other CPUs")
    require(m["windows"], "no activity windows")
    for sample in [*m["windows"], m["activity"]]:
        again = team_activity(sample["ticks_by_cpu"], cpus, m["team_siblings"])
        require(
            all(sample[k] == v for k, v in again.items()),
            "activity does not follow from its ticks",
        )
        require(wait_ok(sample), "the driver waited for its CPU")
    require(
        all(
            w["peak"] <= 0.7 and w["foreign"] <= 1.25 and w["sibling"] <= 0.1
            for w in m["windows"]
        ),
        "a busy window",
    )
    require(
        m["activity"]["foreign"] <= 0.5 and m["activity"]["sibling"] <= 0.05,
        "a busy session",
    )


def comparison(group, plan, cell, stats, rows):
    base, cells, rounds, blocks = plan
    turns = [f"{r}.{b}" for r in range(rounds) for b in range(blocks)]
    require([r["block"] for r in rows] == turns, "blocks")
    for r in rows:
        first = next(
            new
            for unit, new in orders(f"{group}-{base}", r["block"], cells)
            if cell in unit
        )
        require(r["first"] == (NEW if first else base), "order of the arms")
    for side in ("baseline", "candidate"):
        times, waits = ([int(r[f"{side}_{k}"]) for r in rows] for k in ("ns", "wait"))
        require(
            min(times) > 0 and stats[f"{side}_ns"] == statistics.median(times), "median"
        )
        require(
            all(
                w <= WAIT * t
                for t, w in zip(times, waits, strict=True)
                if t >= 500_000_000
            ),
            "a worker waited",
        )
    again = bootstrap([int(r["baseline_ns"]) / int(r["candidate_ns"]) for r in rows])
    require(all(stats[k] == v for k, v in again.items()), "summary")


def read(path, group):
    files = load(path)
    m = json.loads(files["manifest.json"])
    model, threads = group.rsplit("-", 1)
    check_build(m)
    host(m, int(threads))
    require(
        m["group"] == group and m["model_sha256"] == FILES[model][1], "another model"
    )
    require(m["plan"] == digest(repr(GROUPS[group]).encode()), "another plan")
    require(REVISION and m["revision"].startswith(REVISION), "wrong revision")
    names = [
        (plan, cell, f"{group}-{cell}-{plan[0]}-vs-{NEW}")
        for plan in GROUPS[group]
        for cell in plan[1]
    ]
    require(set(m["runs"]) == {n for _, _, n in names}, "comparisons")
    for plan, cell, name in names:
        rows = list(csv.DictReader(io.StringIO(files[f"{name}.csv"].decode())))
        comparison(group, plan, cell, m["runs"][name], rows)
    return m


def shapes(path, programs):
    """The record of `tests/kernels/llama_batch.py grid`: the timed programs, all files, no changed word."""
    record = json.loads(path.read_text())
    require(
        all(programs[arm] == h for arm, h in record["programs"].items()),
        "the grid has other programs",
    )
    require(
        set(record["models"]) == {name for name, _ in FILES.values()},
        "the grid has other models",
    )
    equal = changed = total = 0
    for name, want in FILES.values():
        entry = record["models"][name]
        require(
            entry["sha256"] == want and {"stock", NEW} <= set(entry["arms"]),
            f"{name}: another file or no arm",
        )
        ours, stock = (entry["arms"][arm] for arm in (NEW, "stock"))
        names = [[r["shape"] for r in arm["shapes"]] for arm in (ours, stock)]
        require(names[0] == names[1] and len(set(names[0])) >= 10, f"{name}: shapes")
        require(
            all(r["differ"] == 0 and r["words"] > 0 for r in ours["shapes"]),
            f"{name}: words differ",
        )
        require(
            any(r["differ"] for r in stock["shapes"]),
            f"{name}: the grid finds nothing in stock",
        )
        equal += len(ours["shapes"])
        changed += sum(r["differ"] > 0 for r in stock["shapes"])
        total += len(stock["shapes"])
    print(
        f"grid: {equal} shapes of {len(FILES)} files give equal words. Stock changes words in {changed} of {total}."
    )


def archive(group, session):
    return ROOT / f"llama-batch-{group}-{session}.tar.gz"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true", help="print every comparison")
    p.add_argument(
        "sessions",
        nargs="*",
        type=Path,
        help="two directories of groups instead of the archives",
    )
    p.add_argument(
        "--save",
        action="store_true",
        help="archive the two directories if every check passes",
    )
    p.add_argument("--grid", type=Path, default=GRID, help="another record of the grid")
    a = p.parse_args()
    if len(a.sessions) not in (0, 2) or (a.save and not a.sessions):
        p.error("give two directories")
    found, words, builds, accepted = {}, {}, [], {}
    for s in SESSIONS:
        for group in GROUPS:
            path = a.sessions[s - 1] / group if a.sessions else archive(group, s)
            if group in SECONDARY and not path.exists():
                continue
            accepted.setdefault(group, []).append(s)
            m = read(path, group)
            builds.append(
                {Path(k).parent.name: v["sha256"] for k, v in m["libraries"].items()}
            )
            for key, h in m["words"].items():
                arm, cell = key.split()
                # Clean arms: one set of words for all numbers of threads. The others: per number of threads.
                where = group.rsplit("-", 1)[0] if ARMS[arm][2] else group
                require(
                    words.setdefault((where, arm, cell), h) == h,
                    f"{group} {key}: other words",
                )
            for plan in GROUPS[group]:
                for cell in plan[1]:
                    found[group, cell, plan[0], s] = m["runs"][
                        f"{group}-{cell}-{plan[0]}-vs-{NEW}"
                    ]
    require(
        all(b == builds[0] for b in builds), "the sessions differ in their programs"
    )
    shapes(a.grid, builds[0])
    for group in SECONDARY:
        n = len(accepted.get(group, []))
        if n < len(SESSIONS):
            print(
                f"{group}: "
                + ("one session, no claim" if n else "not measured officially")
            )
    # The requests that stock answered with several numbers of threads, and how many got several answers
    stock = {}
    for (group, arm, cell), h in words.items():
        if arm == "stock":
            stock.setdefault((group.rsplit("-", 1)[0], cell), []).append(h)
    several = [set(v) for v in stock.values() if len(v) > 1]
    print(f"{len(found)} comparisons. Stock changes words with the number of threads in "
          f"{sum(len(v) > 1 for v in several)} of {len(several)} requests, the clean arms in none.")  # fmt: skip
    if a.show:
        for (group, cell, base, s), r in found.items():
            low, high = r["bootstrap_95"]
            print(f"{s} {group:8} {cell:7} {base:8} {r['baseline_ns'] / 1e6:10.1f} {r['candidate_ns'] / 1e6:10.1f} ms  "
                  f"{r['median_speedup']:.3f} [{low:.3f}, {high:.3f}]")  # fmt: skip
    primary = [(*k, s) for k in PRIMARY for s in SESSIONS]
    low = min(primary, key=lambda k: found[k]["bootstrap_95"][0])
    print(f"primary: lowest bound {found[low]['bootstrap_95'][0]:.3f} at {low}")
    long = min(
        (k for k in primary if k[1] in LONG), key=lambda k: found[k]["bootstrap_95"][0]
    )
    print(f"long prompts: lowest bound {found[long]['bootstrap_95'][0]:.3f} at {long}")
    losses = {k[:3] for k, r in found.items() if r["median_speedup"] < 0.95}
    for k in sorted(losses):
        print(f"slower: {k}{'' if k in EXPECTED else ', not expected'}")
    lost = {k for k in losses if k[0].rsplit("-", 1)[0] in LARGE and k[2] == "stock"}
    require(not lost, f"slower than stock: {sorted(lost)}")
    require(found[low]["bootstrap_95"][0] > 0.95, "the primary claim fails")
    require(found[long]["bootstrap_95"][0] > 1.15, "the claim about long prompts fails")
    if a.save and a.grid != GRID:
        GRID.write_bytes(a.grid.read_bytes())
    for s in SESSIONS if a.save else ():
        for group, where in accepted.items():
            if s in where:
                files = load(a.sessions[s - 1] / group)
                archive(group, s).write_bytes(encode(files))


if __name__ == "__main__":
    main()
