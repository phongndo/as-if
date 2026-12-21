"""Replay frozen SmolLM2 timings. No inference, weights or VNNI required."""

import argparse
import json
from dataclasses import dataclass
from pathlib import Path

import paired_evidence
import record
from record import digest, load, require

ROOT = Path(__file__).with_name("evidence")
PINS = ROOT.parent / "columns-reference.json"
WEIGHTS = "dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307"
PROJECTIONS = {"raw": 84_049_920, "packed": 84_049_920}


@dataclass(frozen=True)
class Trial:
    link: str
    layout: str
    archive: str
    libraries: str
    revision: str = "3e281acd690704e46a3a1a8c5c63aa9d09bd4ae9"
    artifacts: str = "1234fa1cc7022ec33659272a97421503bb1c70d3db70b157fbfdf21ae19651df"

    @property
    def layouts(self):
        return (self.layout,)

    @property
    def options(self):
        return f"--cpu 14 --link {self.link} --out .local/lead/q4-z-3-{self.link}"

    @property
    def path(self):
        return ROOT / f"columns-{self.link}.tar.gz"


TRIALS = (
    Trial(
        "main",
        "bench-columns",
        "7223e165ba7decb7ef9f895153a3f80a5024fd47491db76c689974cae6b6e06e",
        "c6fee0721c66a6a3f327dcb7c3b50017302e332b4401583983107fbdd4ae2c3c",
    ),
    Trial(
        "reverse",
        "bench-columns-alt",
        "6d794e56f06ce47b9ba837ac494b0db016f21ef250cafb15e3f2f7923fdfd79e",
        "3aadd9431f2982e3274df905aa3bc5a54bcd7f0425f096c30c36118490886e24",
    ),
)


def schedule(plan):
    for seed in (11, 29, 47):
        for case, n in (("prefill", 41), ("decode", 8)):
            for pair in ("rows-vs-guarded", "rows-vs-separate", "separate-vs-guarded"):
                yield f"{plan.layout}-{case}-{pair}-s{seed}", (case, n, seed)


def replay(plan, files):
    raw = PINS.read_bytes()
    require(
        digest(raw)
        == "7d245dec72e10bfcf2b5abcfc38777fc3b5dac47dabbf71ec6c03a87ec3b7545",
        "reference file",
    )
    refs = json.loads(raw, object_pairs_hook=record.unique_fields)
    require(len(refs) == 6, "fixture count")
    runs, counts = paired_evidence.study(
        plan,
        files,
        "benchmarks/columns.py",
        schedule,
        lambda n, seed, case: refs[f"{case}-{seed}"],
        model=WEIGHTS,
        projection_bytes=PROJECTIONS,
    )
    require(
        len(runs) == 18 and all(row["repetitions"] == 1 for row in runs.values()),
        "one forward call per timed arm",
    )
    m = record.validate(files)
    require(
        all(type(x) is int for x in m["projection_bytes"].values()),
        "weight byte counts",
    )
    return runs, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    require(
        set(ROOT.glob("columns-*.tar.gz")) == {t.path for t in TRIALS},
        "column archive set",
    )
    for trial in TRIALS:
        require(
            digest(trial.path.read_bytes()) == trial.archive, f"{trial.link} archive"
        )
        runs, counts = replay(trial, load(trial.path))
        if args.show:
            print(
                "comparison\tbaseline ns/token\tcandidate ns/token\tratio\tlow\thigh\tlosses\tties"
            )
            for name, v in runs.items():
                print(
                    name,
                    v["baseline_ns_per_unit"],
                    v["candidate_ns_per_unit"],
                    v["median_speedup"],
                    *v["bootstrap_95"],
                    *counts[name],
                    sep="\t",
                )
        print(
            f"Verified {trial.link} Q4 record at {trial.revision[:12]} with {len(runs) * 30} paired blocks"
        )


if __name__ == "__main__":
    main()
