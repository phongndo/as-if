"""Replay the two records of audit-losses-plan.md. See docs/pandas-corr.md and docs/accumulate.md."""

import argparse
import json
from collections import defaultdict
from pathlib import Path

import accumulate_evidence
import pandas_corr_evidence
from accumulate import ARMS
from audit_losses import PARTS, plan, programs
from pandas_corr_cells import SEEDS, modules
from parts import load_parts
from record import require, unique_fields
from trial import digest, wait_ok

HERE = Path(__file__).parent
CPUS = 11, 14
REVISION = "eebae68f86fe02f062edd5ed2e5c73d8e7350c1f"  # of both records, filled in after the sessions
CELLS = 2 * len(SEEDS)  # runs of a comparison in one session: two places, three seeds
STUDY = {"corr": "pandas-corr-11.tar.gz", "accumulate": "accumulate-calls-11.tar.gz"}
# The modules that corr's study built are gone. These files are the same, and algos-again and
# corr-pass were built again from them.
SAME = {
    "build.sh",
    "requirements.txt",
    "shared_corr.pyx",
    "compiler",
    "algos-stock.so",
}


def stamp(suite, m):
    """The hash of each file of the build, and the versions of the programs."""
    if suite == "accumulate":
        return m["build"], m["python"]
    return {Path(p).name: sha for p, sha in m["artifacts"].items()}, m["packages"]


def functions(listing):
    """The code symbols in a listing of nm: address, size and name."""
    lines = map(str.split, listing.splitlines())
    return sorted(x for x in lines if x[-2] in ("t", "T"))


def listed(root, name):
    """Both the reference study and the repeat sessions must match the inventory."""
    path = root / name
    known = (root.parent / "archives.sha256").read_text().splitlines()
    line = f"{digest(path.read_bytes())}  {name}"
    require(line in known, f"{name} is not the file of the inventory")
    return path


def studied(suite, root):
    """The build that the study timed, and the code symbols of its new module at both places."""

    def manifest(files):
        # Only the repeat sessions supply measurements for this audit.
        require("manifest.json" in files, "missing study manifest")
        return json.loads(files["manifest.json"], object_pairs_hook=unique_fields)

    parts, _ = load_parts(listed(root, STUDY[suite]), check=manifest)
    build, code = stamp(suite, parts[0]), {}
    for m in parts:
        require(stamp(suite, m) == build, "study parts differ in build")
        for path, entry in m["libraries"].items():
            name = Path(path).stem.rpartition("-s")[0]
            if name.startswith("corr-pass"):
                symbols = functions(entry["text"])
                require(
                    code.setdefault(name, symbols) == symbols,
                    f"{name} differs in study",
                )
    return build, code


def sessions(suite, root):
    """The parts of both sessions, and how many the host voided. Only the files of the inventory count."""
    for cpu in CPUS:
        path = listed(root, f"audit-losses-{suite}-{cpu}.tar.gz")
        parts, excluded = load_parts(path)
        yield cpu, parts, len(excluded)


def schedule(suite, part):
    """The runs of a part in the driver's order: name, table or call, baseline, seed."""
    todo = plan(suite, part)
    if suite == "corr":
        for key, (name, base, _), seed in pandas_corr_evidence.schedule(todo):
            yield key, name, base, seed
    else:
        for label, name, (base, new), seed in accumulate_evidence.schedule(todo):
            yield f"{label}-{name}-{base}-vs-{new}-s{seed}", name, base, seed


def libraries(suite, part):
    ((arm, _),) = plan(suite, part)
    names = modules(arm) if suite == "corr" else [f"numpy-{a}{arm}" for a in ARMS]
    return sorted((name, seed) for name in names for seed in SEEDS)


def read(suite, found, revision, study):
    """The runs of each comparison, those on CPU 11 first."""
    (old, versions), code = study
    builds, outputs, rows = [], {}, defaultdict(list)
    for cpu, parts, _ in found:
        require(len(parts) == PARTS[suite], "parts")
        for part, m in enumerate(parts):
            require(m["cpu"] == cpu and m["exploratory"] is False, "wrong session")
            require(m["revision"] == revision, "wrong revision")
            require(m["schedstat"] == "thread-self", "scheduler counters")
            require(m["programs"] == programs(suite), "other programs were timed")
            build, now = stamp(suite, m)
            builds.append(build)
            require(now == versions, "other versions than in the study")
            used = []
            for path, entry in m["libraries"].items():
                name, _, seed = Path(path).stem.rpartition("-s")
                used.append((name, int(seed)))
                require(
                    entry["sha256"] == build.get(f"{name}.so"),
                    f"{path} is not that of the build",
                )
                if name.startswith("corr-pass"):
                    require(
                        code.get(name) and functions(entry["text"]) == code[name],
                        f"{path} has other code symbols than in the study",
                    )
            require(sorted(used) == libraries(suite, part), "libraries of the part")
            if suite == "corr":
                require(m["controls"] == [], "a table never reached the new functions")
            else:
                require(wait_ok(m["workers"]), "the workers waited for the CPU")
                accumulate_evidence.memory(m, defaults=False)
            want = list(schedule(suite, part))
            require(list(m["runs"]) == [key for key, *_ in want], "runs or order")
            for key, name, base, seed in want:
                run = m["runs"][key]
                words = run["input_sha256"], run["output_sha256"]
                require(
                    outputs.setdefault((name, seed), words) == words, f"{key}: outputs"
                )
                rows[name, base].append(run)
    require(all(b == builds[0] for b in builds), "the parts differ in build")
    same = SAME if suite == "corr" else old.keys()
    require(
        builds[0].keys() == old.keys() and all(builds[0][f] == old[f] for f in same),
        "not the build of the study",
    )
    require(all(len(r) == CELLS * len(CPUS) for r in rows.values()), "runs")
    return rows


def judge(rows):
    """The plan's word for a comparison. A session loses if two of its six runs are below 0.95."""
    lost = [r["median_speedup"] < 0.95 for r in rows]
    count = [sum(lost[i : i + CELLS]) for i in range(0, len(lost), CELLS)]
    if min(count) >= 2:
        return "LOSES"
    if max(count) >= 2:
        return "loses in one session"
    return "single run below 0.95" if any(lost) else ""


def span(values, digits):
    low, high = min(values), max(values)
    return f"{low:.{digits}f} to {high:.{digits}f}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=HERE / "evidence")
    a = p.parse_args()
    for suite in PARTS:
        found = list(sessions(suite, a.root))
        rows = read(suite, found, REVISION, studied(suite, a.root))
        print(f"{suite}: microseconds a call, old and new, and times as fast")
        for (name, base), runs in rows.items():
            old, new = (
                [r[f"{arm}_ns_per_unit"] * r["units"] / 1000 for r in runs]
                for arm in ("baseline", "candidate")
            )
            gains = [r["median_speedup"] for r in runs]
            print(
                f"{name:26} {base:8} {span(old, 2):>20} {span(new, 2):>20}  "
                f"{span(gains, 2)}  {judge(runs)}".rstrip()
            )
        words = [judge(runs) for runs in rows.values()]
        print(
            f"{suite} at {REVISION[:8]}: {sum(map(len, rows.values()))} runs of 30 paired blocks, "
            f"{words.count('LOSES')} of {len(words)} comparisons lose in both sessions, "
            f"{words.count('loses in one session')} in one, "
            f"{sum(n for *_, n in found)} parts repeated"
        )


if __name__ == "__main__":
    main()
