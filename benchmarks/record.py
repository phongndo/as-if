"""Validate and retain a completed trial as a reproducible tar.gz.

The archive contains the original manifest and one uncompressed CSV per
comparison. Check it in place without extracting files. A replay checks
the recorded observations and arithmetic; it cannot authenticate the CPU.
"""

import argparse
import csv
import gzip
import io
import json
import math
import random
import re
import statistics
import tarfile
from datetime import datetime
from pathlib import Path

from pairs import summarize
from trial import activity, digest, team_activity, wait_ok


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique_fields(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate manifest key")
    return fields


def sha256_ok(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def check_build(m):
    """Check the recording format. Each study knows its expected paths and hashes."""
    require(isinstance(m, dict), "invalid manifest")
    libraries = m.get("libraries")
    require(isinstance(libraries, dict) and libraries, "missing library records")
    for path, entry in libraries.items():
        # trial.image can retain an empty symbol listing after filtering.
        require(
            path.strip()
            and isinstance(entry, dict)
            and isinstance(entry.get("text"), str)
            and sha256_ok(entry.get("sha256")),
            f"invalid library record for {path!r}",
        )
    if "artifacts" in m:
        artifacts = m["artifacts"]
        require(isinstance(artifacts, dict) and artifacts, "missing artifact records")
        for path, sha in artifacts.items():
            require(path.strip() and sha256_ok(sha), f"invalid artifact for {path!r}")


def name_ok(name):
    return name == "manifest.json" or re.fullmatch(r"[\w.-]+\.csv", name, re.ASCII)


def load(path):
    if path.is_dir():
        files = {"manifest.json": (path / "manifest.json").read_bytes()}
        for csvfile in path.glob("*.csv.gz"):
            files[csvfile.stem] = gzip.decompress(csvfile.read_bytes())
        return files
    files = {}
    with tarfile.open(path, mode="r:gz") as source:
        for item in source:
            require(
                item.isfile() and name_ok(item.name) and item.name not in files,
                f"unexpected entry {item.name!r}",
            )
            member = source.extractfile(item)
            require(member is not None, f"unreadable entry {item.name!r}")
            assert member is not None
            files[item.name] = member.read()
    return files


def encode(files):
    buf = io.BytesIO()
    with tarfile.open(mode="w", fileobj=buf) as dest:
        for name, data in sorted(files.items()):
            require(name_ok(name), name)
            info = tarfile.TarInfo(name)
            info.size = len(data)
            dest.addfile(info, io.BytesIO(data))
    return gzip.compress(buf.getvalue(), compresslevel=9, mtime=0)


def host(m):
    require(
        m["status"] == "complete" and m["exploratory"] is False and not m["changes"],
        "requires completed confirmation on a clean revision",
    )
    require(re.fullmatch("[0-9a-f]{40}", m["revision"]), "revision")
    require(m["windows"], "missing activity observations")
    if "schedstat" in m:
        require(
            m["schedstat"] == "thread-self"
            and all(wait_ok(a) for a in [*m["windows"], m["activity"]]),
            "rejected target CPU contention",
        )
    for load in m["windows"]:
        require(
            load["ticks"] > 0
            and 0 <= load["peak"] <= 0.7
            and 0 <= load["sibling"] <= 0.1
            and 0 <= load["foreign"] <= 1.25,
            f"rejected activity window: {load}",
        )
    cpu = m["cpu"]
    siblings = list(map(int, m["topology/thread_siblings_list"].split(",")))
    require(cpu in siblings and len(siblings) <= 2, "CPU topology")
    sibling = next((s for s in siblings if s != cpu), None)
    counts = m["cpu_ticks_total_busy"]
    require(
        f"cpu{cpu}" in counts and (sibling is None or f"cpu{sibling}" in counts),
        "missing CPU observations",
    )
    # Archives through 447e680f sampled again just after the final load
    # check. Require both samples to pass their limits.
    if "team_cpus" in m:
        cores, others = m["team_cpus"], m["team_siblings"]
        require(
            cores
            and others
            and cores[0] == cpu
            and others[0] == sibling
            and m["controller_cpu"] not in cores + others
            and m.get("schedstat") == "thread-self",
            "pool or controller topology",
        )
        for sample in [*m["windows"], m["activity"]]:
            ticks = sample["ticks_by_cpu"]
            require(ticks.keys() == counts.keys(), "incomplete team tick record")
            actual = team_activity(ticks, cores, others)
            require(
                all(sample[k] == v for k, v in actual.items()), "team activity mismatch"
            )
        overall = team_activity(counts, cores, others)
    else:
        overall = activity(counts, cpu, sibling)
    for load in (m["activity"], overall):
        require(
            load["ticks"] > 0
            and 0 <= load["foreign"] <= 0.5
            and 0 <= load["sibling"] <= 0.05,
            f"rejected overall activity: {load}",
        )


def comparison(name, stats, rows):
    require(
        len(rows) == 30 and [int(r["block"]) for r in rows] == list(range(30)), name
    )
    require(
        all(sha256_ok(stats[k + "_sha256"]) for k in ("input", "output")),
        f"{name}: SHA-256",
    )
    seed = stats["seed"]
    require(
        type(seed) is int and seed in (11, 29, 47) and name.endswith(f"-s{seed}"),
        f"{name}: seed",
    )
    base, other = name.rsplit("-s", 1)[0].rsplit("-vs-", 1)
    arms = [base.rsplit("-", 1)[1], other]
    require(arms[0] and arms[1] and arms[0] != arms[1], f"{name}: arm names")
    rng = random.Random(f"{seed}:{name}")
    units, reps = stats["units"], stats["repetitions"]
    require(
        all(type(v) is int and v > 0 for v in (units, reps)),
        f"{name}: units or repetitions",
    )
    for r in rows:
        order = [0, 1]
        rng.shuffle(order)
        require(r["first"] == arms[order[0]], f"{name}: randomized order")
        require(int(r["repetitions"]) == reps, f"{name}: repetition count")
        require(r["baseline_hash"] == stats["output_sha256"], f"{name}: reference hash")
    for side in ("baseline", "candidate"):
        ns = statistics.median(int(r[f"{side}_ns"]) for r in rows) / reps / units
        require(
            math.isfinite(ns) and ns > 0 and ns == stats[f"{side}_ns_per_unit"],
            f"{name}: {side} time",
        )
        logical = f"{side}_logical_GB_s"
        if logical in stats:
            require(stats[logical] == 6 / ns, f"{name}: logical bytes")
    for k, v in summarize(rows).items():
        require(v == stats[k], f"{name}: {k}")


HEADER = (
    "block",
    "baseline_ns",
    "candidate_ns",
    "baseline_hash",
    "candidate_hash",
    "first",
    "repetitions",
)


def measurements(raw, name):
    # DictReader silently overwrites a repeated field and permits extra cells.
    source = csv.reader(io.StringIO(raw.decode("ascii"), newline=""), strict=True)
    require(next(source, None) == list(HEADER), f"{name}: CSV header")
    rows = []
    for i, fields in enumerate(source):
        require(
            len(fields) == len(HEADER)
            and fields[0] == str(i)
            and all(re.fullmatch("[1-9][0-9]{0,19}", fields[k]) for k in (1, 2, 6)),
            f"{name}: malformed block {i}",
        )
        rows.append(dict(zip(HEADER, fields, strict=True)))
    require(len(rows) == 30, f"{name}: block count")
    return rows


def duration(m):
    """Upper bound on the sum of sequential paired clocks in this session."""
    counts = m["cpu_ticks_total_busy"]
    # Historical sessions all used the full 32-logical-CPU host. New
    # recordings retain the initial inventory, including nonconsecutive IDs.
    expected = m.get("observed_cpus")
    if expected is None:
        require(
            m["hardware"]["model name"] == "AMD Ryzen 9 9950X 16-Core Processor",
            "missing CPU inventory",
        )
        expected = [f"cpu{i}" for i in range(32)]
    require(
        isinstance(expected, list)
        and len(expected) == len(counts)
        and all(
            isinstance(k, str) and re.fullmatch(r"cpu(0|[1-9][0-9]*)", k)
            for k in expected
        )
        and set(expected) == counts.keys()
        and all(
            type(t) is int and type(b) is int and 0 <= b <= t and t > 0
            for t, b in counts.values()
        ),
        "incomplete CPU inventory or invalid ticks",
    )
    total, windows = m["activity"], m["windows"]
    for sample in [total, *windows]:
        require(
            type(sample["ticks"]) is int
            and all(
                type(sample[k]) is float and math.isfinite(sample[k])
                for k in ("sibling", "peak", "foreign")
            )
            and 0 <= sample["sibling"] <= sample["peak"] <= sample["foreign"],
            "invalid activity ratios",
        )
    start, end = (
        datetime.strptime(m[k], "%Y-%m-%dT%H:%M:%SZ") for k in ("utc_start", "utc_end")
    )
    # UTC is truncated to whole seconds. Even an archive that predates
    # schedstat must fit within this bound.
    budget = (int((end - start).total_seconds()) + 1) * 10**9
    require(budget > 0, "reversed session")
    if "schedstat" in m:
        require(
            all(
                type(s[k]) is int
                for s in [total, *windows]
                for k in ("elapsed_ns", "wait_ns")
            ),
            "nonintegral scheduler counters",
        )
        gap, wait = (
            total[k] - sum(w[k] for w in windows) for k in ("elapsed_ns", "wait_ns")
        )
        require(
            0 <= wait <= gap < 500_000_000 and total["elapsed_ns"] < budget,
            "incomplete scheduler windows or duration",
        )
        return total["elapsed_ns"]
    # Earlier Linux trials recorded only USER_HZ=100. Windows are
    # disjoint. finish() leaves at most half a second plus tick rounding
    # from eight separately truncated CPU counters.
    remainder = total["ticks"] - sum(w["ticks"] for w in windows)
    require(
        0 <= remainder <= 58
        and abs(total["ticks"] * 10**7 - (budget - 10**9)) < 2 * 10**9,
        "incomplete activity windows or duration",
    )
    return budget


def validate(files):
    m = json.loads(files["manifest.json"], object_pairs_hook=unique_fields)
    check_build(m)
    host(m)
    budget = duration(m)
    names = set(m["runs"])
    require(
        names and {name + ".csv" for name in names} | {"manifest.json"} == set(files),
        "recorded configurations do not match CSV files",
    )
    groups = {}
    elapsed = 0
    for name, stats in m["runs"].items():
        rows = measurements(files[name + ".csv"], name)
        elapsed += sum(int(r["baseline_ns"]) + int(r["candidate_ns"]) for r in rows)
        require(elapsed < budget, "paired timings exceed session duration")
        comparison(name, stats, rows)
        groups.setdefault(name.rsplit("-s", 1)[0], set()).add(stats["seed"])
    require(all(s == {11, 29, 47} for s in groups.values()), "missing seed")
    return m


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "session", type=Path, help="local session directory or retained tar.gz"
    )
    p.add_argument("--save", type=Path, help="write a new archive after validation")
    p.add_argument("--show", action="store_true", help="print per-comparison results")
    args = p.parse_args()
    files = load(args.session)
    m = validate(files)
    if args.save:
        data = encode(files)
        args.save.parent.mkdir(exist_ok=True, parents=True)
        with args.save.open("xb") as out:
            out.write(data)
        require(files == load(args.save), "archive round trip")
        print(f"{args.save} {digest(data)}")
    print(f"{m['revision']} CPU {m['cpu']} {len(m['runs'])} comparisons x 30 blocks")
    if args.show:
        print("comparison\tbaseline ns/unit\tcandidate ns/unit\tspeedup\tlow\thigh")
        for name, s in m["runs"].items():
            print(
                name,
                s["baseline_ns_per_unit"],
                s["candidate_ns_per_unit"],
                s["median_speedup"],
                *s["bootstrap_95"],
                sep="\t",
            )


if __name__ == "__main__":
    main()
