"""Check matched-order comparison coverage, exclusions, streams and statistics.

Historical evidence remains bound to the recorded source. --current checks
the local source files, --full regenerates the input and oracle digests
using the private physical probe packets. Neither re-times the workload.
"""

import argparse
import hashlib
import json
from dataclasses import dataclass
from pathlib import Path

import paired_evidence
import record
from record import digest, require

ROOT = Path(__file__).with_name("evidence")
PINS = Path(__file__).with_name("nv-q8-reference.json")
PIN_SHA = "5e7c465183ee6cac1cec02cceb762927616d0572d3f38064e8e7deb551789c7b"
REJECTED = "821e1a16ed4d62f7ffaed01ed1394f958e1a18cc490c51ca4247c8e9a7d648b6"
DRIVER = "benchmarks/nv_q8.py"


@dataclass(frozen=True)
class Plan:
    name: str
    archive: str
    libraries: str
    revision = "12c0c4c9a291c8b052140c7b2ee7903a00fef866"
    artifacts = "4ee711af1f55b87416871293d4790085fc535323487b8b8b45e45ac6be11195d"

    @property
    def options(self):
        return f"--cpu 14 --layout {self.name} --out .local/lead/nv/{self.name}"

    @property
    def layouts(self):
        return (self.name,)


PLANS = (
    Plan(
        "nvq",
        "ea5981be008958e51706af7a58db19897d9146bf7884734f8aeb297a9048ff35",
        "98979d0d31d9d83cf58ddb66488ef4e553d3dca0419eb0b17fef75765bf7ad98",
    ),
    Plan(
        "nvq-alt",
        "d90808490b442d9c4ac3ba5aff54001aa54c6077469166223b4592b5820de64c",
        "cfb6c5e3765622e91a4b508c945a09049457ed3e816bd450b0de778d43ab7ff5",
    ),
)


def schedule(plan):
    for seed in (11, 29, 47):
        for projection in ("up", "down"):
            for case, pair, copies in (
                ("hot", "ggml-vs-x86", 1),
                ("pack", "ggml-vs-pack", 1),
                ("hot4", "half-vs-lift", 1),
                ("stream", "ggml-vs-x86", 64),
                ("stream4", "half-vs-lift", 64),
            ):
                contract = "apple" if case.endswith("4") else "amd"
                yield (
                    f"{plan.name}-{projection}-{case}-{pair}-s{seed}",
                    ((projection, contract), copies, seed),
                )


def regenerate(folder):
    from nv_q8 import fixtures

    result = {}
    for (seed, proj), (w, q, answers) in fixtures(folder).items():
        for n in (1, 64):
            h = hashlib.sha256()
            for _ in range(n):
                h.update(w)
            h.update(q)
            result[f"{seed}-{proj}-{n}"] = [
                h.hexdigest(),
                *(digest(a * n) for a in answers),
            ]
    return result


def pins():
    raw = PINS.read_bytes()
    require(digest(raw) == PIN_SHA, "reference digest")
    return json.loads(raw, object_pairs_hook=record.unique_fields)


def study(plan, files):
    ids = pins()

    def hashes(n, seed, case):
        projection, contract = case
        s, a, b = ids[f"{seed}-{projection}-{n}"]
        return s, a if contract == "apple" else b

    results = paired_evidence.study(
        plan,
        files,
        DRIVER,
        schedule,
        hashes,
        observed_cpus=[f"cpu{i}" for i in range(32)],
    )
    record.validate(files)
    return results


def current(files):
    source = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)[
        "artifacts"
    ]
    for path, sha in source.items():
        if path.startswith(("kernels/", "tests/", "benchmarks/")):
            require(
                digest(Path(path).read_bytes()) == sha,
                f"historical source differs: {path}",
            )


def exclusion():
    p = ROOT / "nvq.rejected1.tar.gz"
    require(digest(p.read_bytes()) == REJECTED, "rejected archive")
    m = json.loads(
        record.load(p)["manifest.json"], object_pairs_hook=record.unique_fields
    )
    require(
        m["status"] == "excluded"
        and m["reason"] == "invalid activity counters"
        and m["windows"][4]["elapsed_ns"] == 499966986,
        "exclusion",
    )
    try:
        paired_evidence.counters(m)
    except ValueError as e:
        require(str(e) == m["reason"], "different rejection")
        return
    raise ValueError("failed window accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--current", action="store_true")
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--full", type=Path, metavar="FIXTURE_DIRECTORY")
    a = parser.parse_args()
    exclusion()
    if a.full:
        require(regenerate(a.full) == pins(), "regenerated inputs, orders and streams")
    for plan in PLANS:
        path = ROOT / f"{plan.name}.tar.gz"
        require(digest(path.read_bytes()) == plan.archive, "timing archive digest")
        files = record.load(path)
        runs, losses = study(plan, files)
        if a.current:
            current(files)
        if a.show:
            for name, v in runs.items():
                print(
                    name,
                    v["baseline_ns_per_unit"],
                    v["candidate_ns_per_unit"],
                    v["median_speedup"],
                    *v["bootstrap_95"],
                    *losses[name],
                )
    print(
        "NVFP4 paired timings verified for both CPU orders, reuse, first use and streaming"
    )


if __name__ == "__main__":
    main()
