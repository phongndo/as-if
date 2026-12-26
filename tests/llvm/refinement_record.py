"""Validate Alive2 records before merging solvers or counting outcomes."""

import argparse
import json
import math
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from pathlib import Path


def unique_fields(pairs):
    row = {}
    for name, value in pairs:
        if name in row:
            raise ValueError(f"duplicate field {name!r}")
        row[name] = value
    return row


def check_time(row):
    seconds = row.get("seconds")
    if type(seconds) not in (int, float) or not math.isfinite(seconds) or seconds < 0:
        raise ValueError(f"invalid time for refinement query: {seconds!r}")


def read_rows(path):
    rows = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        try:
            row = json.loads(line, object_pairs_hook=unique_fields)
            if not isinstance(row, dict):
                raise TypeError("expected a JSON object")
            check_time(row)
        except (TypeError, ValueError) as error:
            raise ValueError(f"{path}:{number}: {error}") from error
        rows.append(row)
    if not rows:
        raise ValueError(f"{path}: no refinement queries")
    return rows


def loop_verdict(queries, rows):
    """Require one outcome for each planned loop and a refutation for each defect."""
    if not queries or len(rows) != len(queries):
        raise ValueError("record does not match the query list")
    seen = set()
    counts = dict.fromkeys(("proved", "refuted", "unknown"), 0)
    for q, row in zip(queries, rows, strict=True):
        key = tuple(sorted(q.items()))
        if key in seen:
            raise ValueError(f"duplicate planned query: {q}")
        seen.add(key)
        if row.keys() != q.keys() | {"answer", "why", "seconds"} or any(
            type(row[k]) is not type(v) or row[k] != v for k, v in q.items()
        ):
            raise ValueError(f"expected query {q}, got {row}")
        check_time(row)
        answer = row["answer"]
        reasons = ("time", "memory") if answer == "unknown" else ("",)
        if answer not in counts or row["why"] not in reasons:
            raise ValueError(f"inconsistent answer and reason: {row}")
        if (answer == "refuted") != bool(q["defect"]):
            raise ValueError(f"unexpected refinement result: {row}")
        counts[answer] += 1
    print(", ".join(f"{v} {k}" for k, v in counts.items()))


def run_loops(queries, pair, ask):
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=600)
    parser.add_argument("--jobs", type=int, default=6)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--write", type=Path)
    action.add_argument("--read", type=Path)
    action.add_argument("--list", action="store_true")
    args = parser.parse_args()
    plan = list(queries())
    if args.list:
        for q in plan:
            pair(q)
            print(json.dumps(q))
        return
    if args.read:
        rows = read_rows(args.read)
    else:
        rows = []
        with (
            ThreadPoolExecutor(args.jobs) as pool,
            args.write.open("w") if args.write else nullcontext() as out,
        ):
            for row in pool.map(lambda q: ask(q, args.seconds), plan):
                line = json.dumps(row)
                print(line, flush=True)
                if out:
                    print(line, file=out, flush=True)
                rows.append(row)
    loop_verdict(plan, rows)
