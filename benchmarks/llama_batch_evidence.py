"""Replay the whole-model sessions, the grid of batch shapes and the decisions of llama-batch-plan.md.

A group is one session of its own, or complete in rounds that are sessions of their own. In both
cases every median and interval is computed here, from the raw rows in the order of the plan.
"""

import argparse
import csv
import gzip
import io
import json
import re
import statistics
import tarfile
from collections import Counter
from datetime import datetime, timedelta, timezone
from itertools import pairwise
from pathlib import Path

from llama_batch_time import (
    FILES,
    GROUPS,
    HOST,
    NEW,
    PARTS,
    PLACES,
    WAIT,
    agree,
    orders,
    rejected,
    schedule,
    timed,
)
from pages import says
from pairs import bootstrap
from record import check_build, duration, encode, load, name_ok, require
from trial import digest, team_activity, wait_ok

ROOT = Path(__file__).with_name("evidence")
PAGE = "docs/llama-batch.md"
GRID = ROOT / "llama-batch-grid.json"
REJECTED = ROOT / "llama-batch-rejected.json"
SESSIONS = (1, 2)
# The host keeps Pacific Standard Time. A manifest holds UTC and does not name the zone.
ZONE = timezone(timedelta(hours=-8))
# Groups of the first plan, each accepted as a whole. All others consist of rounds.
WHOLE = {(1, g) for g in ("8b-8", "1.5b-1", "q8_0-8", "q4_0-8", "bf16-8", "f16-8")}
# The revision of each form. The second is set when the sessions are recorded.
REVISIONS = {"whole": "0e335e8e", "rounds": "89349e6e"}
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


def comparison(group, plan, cell, rows):
    """The blocks and the order of the arms are those of the plan. Returns the statistics of the rows."""
    base, cells, turns, blocks = plan
    names = [f"{t}.{b}" for t in range(turns) for b in range(blocks)]
    require([r["block"] for r in rows] == names, f"{group} {base} {cell}: blocks")
    for r in rows:
        first = next(
            new
            for unit, new in orders(f"{group}-{base}", r["block"], cells)
            if cell in unit
        )
        require(
            r["first"] == (NEW if first else base),
            f"{group} {base} {cell}: order of the arms",
        )
    before, after = (
        [int(r[f"{s}_ns"]) for r in rows] for s in ("baseline", "candidate")
    )
    require(min(before + after) > 0, "an impossible time")
    return bootstrap([b / a for b, a in zip(before, after, strict=True)]) | {
        "baseline_ns": statistics.median(before),
        "candidate_ns": statistics.median(after),
    }


def waited(rows):
    """No worker waited too long, in a long request or in all requests of an arm. Returns their time."""
    spent = 0
    for side in ("baseline", "candidate"):
        times, waits = ([int(r[f"{side}_{k}"]) for r in rows] for k in ("ns", "wait"))
        require(
            all(w <= WAIT * t for t, w in zip(times, waits) if t >= 500_000_000)
            and sum(waits) <= WAIT * sum(times),
            "a worker waited",
        )
        spent += sum(times)
    return spent


def collect(path):
    """The files of each round. A group that is one session has the empty name."""
    if path.is_dir():
        if (path / "manifest.json").exists():
            return {"": load(path)}
        return {d.name: load(d) for d in sorted(path.iterdir()) if d.name != "rejected"}
    found = {}
    if not path.exists():
        return found
    with tarfile.open(path, mode="r:gz") as source:
        for item in source:
            name, _, file = item.name.rpartition("/")
            require(
                item.isfile() and name_ok(file) and file not in found.get(name, {}),
                f"{path}: unexpected {item.name}",
            )
            data = source.extractfile(item)
            require(data is not None, f"{path}: cannot read {item.name}")
            assert data is not None
            found.setdefault(name, {})[file] = data.read()
    return found


def pack(rounds):
    """One archive with a directory for each round"""
    if set(rounds) == {""}:
        return encode(rounds[""])
    buf = io.BytesIO()
    with tarfile.open(mode="w", fileobj=buf, format=tarfile.USTAR_FORMAT) as tar:
        for name, files in sorted(rounds.items()):
            for file, data in sorted(files.items()):
                item = tarfile.TarInfo(f"{name}/{file}")
                item.size = len(data)
                tar.addfile(item, io.BytesIO(data))
    return gzip.compress(buf.getvalue(), compresslevel=9, mtime=0)


def read(rounds, group, session):
    """The manifests and the statistics of a group, or nothing if a secondary group lacks a round."""
    form = "whole" if set(rounds) == {""} else "rounds"
    require(
        (form == "whole") == ((session, group) in WHOLE), f"{group}: not in its form"
    )
    plans = [(plan, cell) for plan in GROUPS[group] for cell in plan[1]]
    wanted = {r.name: r for r in schedule(group)} if form == "rounds" else {"": None}
    require(set(rounds) <= set(wanted), f"{group}: a round that is not in the plan")
    missing = [name for name in wanted if name not in rounds]
    if missing and group in SECONDARY:
        return None
    require(not missing, f"{group}: rounds are missing: {' '.join(missing)}")
    model, threads = group.rsplit("-", 1)
    manifests, joined = [], {(plan[0], cell): [] for plan, cell in plans}
    for name, item in wanted.items():
        files = rounds[name]
        where = f"{group} {name}".rstrip()
        m = json.loads(files["manifest.json"])
        check_build(m)
        host(m, int(threads))
        require(
            m["group"] == group and m["model_sha256"] == FILES[model][1],
            f"{where}: another model",
        )
        require(
            m["plan"] == digest(repr(GROUPS[group]).encode()), f"{where}: another plan"
        )
        want = REVISIONS[form]
        require(want and m["revision"].startswith(want), f"{where}: another revision")
        here = plans
        if item:
            require(
                m["round"] == name and m["blocks"] == list(item.blocks),
                f"{where}: another round",
            )
            here = [(plan, cell) for plan, cell in plans if plan[0] == item.base]
        runs = {f"{group}-{c}-{plan[0]}-vs-{NEW}": (plan[0], c) for plan, c in here}
        require(
            set(m["runs"]) == set(runs)
            and set(files) == {"manifest.json", *(f"{n}.csv" for n in runs)},
            f"{where}: comparisons",
        )
        arms = {(arm, c) for base, c in runs.values() for arm in (base, NEW)}
        require(set(m["words"]) >= {f"{arm} {c}" for arm, c in arms}, f"{where}: words")
        spent = {}
        for run, key in runs.items():
            rows = list(csv.DictReader(io.StringIO(files[f"{run}.csv"].decode())))
            if item:
                require(
                    [r["block"] for r in rows] == list(item.blocks), f"{where}: blocks"
                )
            spent.setdefault(key[0], []).extend(rows)
            joined[key] += rows
        # A whole group checked the waits once for each baseline, and so does a round.
        total = sum(waited(rows) for rows in spent.values())
        require(total <= duration(m), f"{where}: more time than the session had")
        manifests.append(m)
    for m, after in pairwise(manifests):
        require(m["utc_start"] < after["utc_start"], f"{group}: order of the rounds")
    found = {
        (plan[0], cell): comparison(group, plan, cell, joined[plan[0], cell])
        for plan, cell in plans
    }
    if form == "whole":
        for (base, cell), stats in found.items():
            require(
                manifests[0]["runs"][f"{group}-{cell}-{base}-vs-{NEW}"] == stats,
                f"{group} {base} {cell}: summary",
            )
    return manifests, found


def separate(group, first, second):
    """The sessions lie on different local days. No manifest records a start of the host, so none shows a restart."""
    ended, started = (
        datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%S%z").astimezone(ZONE).date()
        for stamp in (
            max(m["utc_end"] for m in first),
            min(m["utc_start"] for m in second),
        )
    )
    require(
        ended < started,
        f"{group}: session 1 ended on {ended} and session 2 began on {started}",
    )


def tries(found):
    """Only a limit of the host, or the end of a hold, may lead to another try."""
    old = re.compile(r"[\w. -]+: (a worker|workers) waited \d+ of \d+ ns")
    count = Counter()
    for r in found:
        why = r["reason"]
        require(
            r["group"] in GROUPS
            and (why == "cut off" or why.startswith(HOST) or old.fullmatch(why)),
            f"a try was repeated for another reason: {r}",
        )
        count[r["session"], r["group"], "rounds" if r["round"] else "whole"] += 1
    print(f"rejected: {sum(count.values())} tries")
    for (s, group, form), n in sorted(count.items()):
        kind = "of rounds" if form == "rounds" else "of the whole group"
        print(f"  session {s} {group}: {n} {kind}")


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
    equal = changed = total = tokens = positions = 0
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
        tokens += sum(r["choices"] for r in stock["shapes"])
        positions += stock["positions"] * len(stock["shapes"])
    print(
        f"grid: {equal} shapes of {len(FILES)} files give equal words. Stock changes words in {changed} of {total}."
    )
    found = f"the most likely token changed at {tokens} of {positions:,} positions in our grid"
    print(f"In stock {found}.")
    return found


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
    found, words, manifests, accepted, archives = {}, {}, [], {}, {}
    for s in SESSIONS:
        for group in GROUPS:
            path = a.sessions[s - 1] / group if a.sessions else archive(group, s)
            if group in SECONDARY and not path.exists():
                continue
            files = collect(path)
            if (result := read(files, group, s)) is None:
                continue
            accepted.setdefault(group, {})[s] = result[0]
            archives[group, s] = files
            manifests += result[0]
            for m in result[0]:
                for key, h in m["words"].items():
                    agree(words, group, key, h)
            for (base, cell), stats in result[1].items():
                found[group, cell, base, s] = stats
    for group, runs in accepted.items():
        if len(runs) == len(SESSIONS):
            separate(group, *(runs[s] for s in SESSIONS))
    builds = [timed(m) for m in manifests]
    require(
        all(b == builds[0] for b in builds), "the sessions differ in their programs"
    )
    # A copy of a round under another name would have run at the same time.
    manifests.sort(key=lambda m: m["utc_start"])
    for m, after in pairwise(manifests):
        require(m["utc_end"] <= after["utc_start"], "two sessions at the same time")
    if a.sessions:
        repeated = [
            {"session": s} | r for s in SESSIONS for r in rejected(a.sessions[s - 1])
        ]
    else:
        repeated = json.loads(REJECTED.read_text())
    tries(repeated)
    changed = shapes(a.grid, builds[0])
    if a.grid == GRID:
        says(PAGE, [changed])
    for group in SECONDARY:
        n = len(accepted.get(group, []))
        if n < len(SESSIONS):
            tried = sum(r["group"] == group for r in repeated)
            print(
                f"{group}: not completed, {n} of 2 sessions, {tried} tries without a result"
            )
    # The requests that stock answered with several numbers of threads, and how many got several answers
    stock = {}
    for (group, key), h in words.items():
        arm, cell = key.split()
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
    if a.save:
        if a.grid != GRID:
            GRID.write_bytes(a.grid.read_bytes())
        REJECTED.write_text(json.dumps(repeated, indent=1) + "\n")
        for (group, s), files in archives.items():
            archive(group, s).write_bytes(pack(files))


if __name__ == "__main__":
    main()
