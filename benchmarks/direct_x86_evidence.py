"""Rebuild the paired x86 study without loading the benchmark binaries.

Ordinary checks replay the integer fixtures and pin the large streams.
--full regenerates the streams as well. The archive alone cannot
establish how the binaries or times were obtained.
"""

import argparse
import hashlib
import struct
from dataclasses import dataclass
from functools import cache
from itertools import islice
from pathlib import Path

import paired_evidence
import record
from direct_x86_reference import words
from record import digest, require

ROOT = Path(__file__).with_name("evidence")


@dataclass(frozen=True)
class Plan:
    name: str
    archive: str
    libraries: str
    artifacts: str
    revision = "c8c93b076f2adb85b7d8682ad5ca36c3e922edf6"

    @property
    def layouts(self):
        return (self.name,)

    @property
    def options(self):
        return (
            f"--core --cpu 14 --layout {self.name} --out .local/lead/fast/{self.name}"
        )


class LiftPlan(Plan):
    revision = "0017692cd01f30f88e14ab35954dec508b8ecdad"

    @property
    def options(self):
        return (
            f"--lifts --cpu 14 --layout {self.name} --out .local/lead/fast/{self.name}"
        )


TRIALS = {
    "dx-lifts": LiftPlan(
        "dx-lifts",
        "b1ff33f06ea867a26c375f6d325ca6129f6740b6c4e7892c37847c496d93fce0",
        "75c1111cd4adfc5cea82f7c4d0ec87e337613e896e4641b21ca5625ee11cd2a1",
        "783e4fcf70c6e3b5661e8fcc6edfd3edcd6e6265f6689407cfd1555b9e14df3c",
    ),
    "dx-lifts-alt": LiftPlan(
        "dx-lifts-alt",
        "068fe57d68e8d9bdf314642bffe92154f2fff12dc39c4a40851c3f78c8908ff5",
        "d908d9cb60cac3440a50f79497e65245180014eedfc4a2613ad096c68cf17f6a",
        "783e4fcf70c6e3b5661e8fcc6edfd3edcd6e6265f6689407cfd1555b9e14df3c",
    ),
    "dx16-core": Plan(
        "dx16-core",
        "593f31805cd7711bf218490f92f377c3f10f9012cee359bbfda4f5fd54dc49e6",
        "0dda3c461d047f133188cfc07799691738d7070982a0f0cabe68007f3df52b24",
        "35dcbb41142f23c8401e9a2962b39c4b0541e3b634d4b6e51d155b7cab461b48",
    ),
    "dx16-core-alt": Plan(
        "dx16-core-alt",
        "d6e6e2684d1d49d52b9f07ed45dd5ace54a25ee383c3e3144e6ca81a4c609126",
        "e9b54fe697a448f51fbcb4c6f319f67f37793e10fe2b88c6a8320414d74089db",
        "35dcbb41142f23c8401e9a2962b39c4b0541e3b634d4b6e51d155b7cab461b48",
    ),
    "dx8-core": Plan(
        "dx8-core",
        "c0ab9e55cb29bd6125b5511f9d26762bf95c413f235c73516a1af2debf1355ab",
        "869262694d8f91a2881a670373fbcb1a297679b27651ca11d1802d3be7f62e9b",
        "eb22493b3c1897b97fc1e87bd0d5fe40ff2d5ca7bc6b90dbf020ba4d3f88dfed",
    ),
    "dx8-core-alt": Plan(
        "dx8-core-alt",
        "42b7b6d223c4824ed5599131b3b32cde4ee90d282340e527eea7e2a83609543c",
        "8b8a3ebcb31a8d436a670fadd272fb76991c96bdfe99e0e877b201f6feef39c6",
        "eb22493b3c1897b97fc1e87bd0d5fe40ff2d5ca7bc6b90dbf020ba4d3f88dfed",
    ),
}

STREAMS = {
    11: (
        "ecd2ab1b50207ea6524cde1f9ffc7d94468de956ae6261230c778199c50429fd",
        "23233302b94cf53cd4bbee547859016e25ac76f365de1fa4a1ee7313a39d7cdb",
    ),
    29: (
        "c687312dc798c79316aa72dabe8b8e0265b7734293b765310227fc6e4739f6f0",
        "deb5b273f5058eee2974649fb883385c6444060af324f30f4b31cd19a6580119",
    ),
    47: (
        "7d8910e44cac4ec82575538fc66f89be69bceee4da70b2015084a86185a36773",
        "632d18d61477e22be8d6ca49529f9dbb019f7b4bd3865541a60cd08c1b7d809c",
    ),
}

# Freeze the design independently of the current driver.
ORDINARY = ("serial-vs-unscaled", "parallel-vs-unscaled", "reduced-vs-unscaled")
SOURCE = (*ORDINARY, "source-vs-unscaled")
MIXED = ("serial-vs-wrapped", "older-vs-wrapped")
DESIGN = {
    "hot": (4096, "map", (*SOURCE, "unscaled-vs-wrapped", "older-vs-wrapped")),
    "wide": (4096, "map", SOURCE),
    "stream": (16777216, "map", ORDINARY[:1]),
    "rare": (4096, "map", MIXED),
    "tiny": (4096, "map", MIXED),
    "chain16": (4096, "depend", ORDINARY),
    "normalization": (4096, "normalize", SOURCE),
    "particles": (1024, "force", ORDINARY),
}


def lift_schedule(layout):
    for seed in (11, 29, 47):
        for case in ("hot", "rare", "eighth", "tiny"):
            pairs = [
                "wrapped-vs-converted",
                "wrapped-vs-subtracted",
                "converted-vs-subtracted",
                "serial-vs-wrapped",
                "serial-vs-converted",
                "serial-vs-subtracted",
            ]
            if case == "hot":
                pairs[3:] = [
                    "serial-vs-wrapped",
                    "unscaled-vs-wrapped",
                    "serial-vs-converted",
                    "unscaled-vs-converted",
                    "serial-vs-subtracted",
                    "unscaled-vs-subtracted",
                ]
            for pair in pairs:
                yield f"{layout}-{case}-{pair}-s{seed}", (case, 4096, seed)


def schedule(plan):
    if isinstance(plan, LiftPlan):
        yield from lift_schedule(plan.name)
        return
    for layout in plan.layouts:
        for seed in (11, 29, 47):
            for case, (n, _, pairs) in DESIGN.items():
                if case == "hot":
                    if layout.startswith("dx16"):
                        pairs += ("legacy-vs-wrapped",)
                    pairs += ("core-vs-serial",)
                if case in ("rare", "tiny") and layout.startswith("dx16"):
                    pairs += ("wrapped-vs-unscaled",)
                for pair in pairs:
                    yield f"{layout}-{case}-{pair}-s{seed}", (case, n, seed)


def inputs(case, n, seed):
    s = 0xA0761D6478BD642F ^ seed
    mask = (1 << 64) - 1
    count = n * {"particles": 4, "normalization": 3}.get(case, 1)
    for i in range(count):
        s ^= (s << 13) & mask
        s ^= s >> 7
        s ^= (s << 17) & mask
        e = 25 + s % 230 if case == "wide" else 125 + s % 4
        w = s >> 41
        if (
            case == "tiny"
            or (case == "rare" and s >> 8 & 1023 == 0)
            or (case == "eighth" and not i % 8)
        ):
            yield max(w, 1)
            continue
        signed = case == "normalization" or (case == "particles" and i < 3 * n)
        sign = (s >> 7) & 1 if signed else 0
        yield (sign << 31) | (e << 23) | w


def regenerate(n, seed, case):
    source, result = hashlib.sha256(), hashlib.sha256()
    size, op, _ = DESIGN["tiny" if case == "eighth" else case]
    require(n == size, "workload size")
    stream = inputs(case, n, seed)
    # Only the long map is chunked. Never restart a dependent workload.
    while batch := list(islice(stream, 65536)):
        data = struct.pack(f"<{len(batch)}I", *batch)
        source.update(data)
        result.update(words(struct.unpack(f"<{len(batch)}f", data), n, op))
    return source.hexdigest(), result.hexdigest()


@cache
def digests(n, seed, case):
    if case == "stream":
        require(n == 16777216, "stream length")
        return STREAMS[seed]
    return regenerate(n, seed, case)


def study(plan, files):
    return paired_evidence.study(
        plan,
        files,
        "benchmarks/direct_x86.py",
        schedule,
        digests,
        observed_cpus=[f"cpu{i}" for i in range(32)],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    runs, counts = {}, {}
    for name, plan in TRIALS.items():
        path = ROOT / f"{name}.tar.gz"
        require(digest(path.read_bytes()) == plan.archive, f"archive digest {name}")
        files = record.load(path)
        subset, losses = study(plan, files)
        record.validate(files)
        require(not runs.keys() & subset.keys(), "duplicate layout")
        runs.update(subset)
        counts.update(losses)
    if args.full:
        for seed, hashes in STREAMS.items():
            require(regenerate(16777216, seed, "stream") == hashes, "stream replay")
        print("Regenerated all streaming inputs and rounded output words")
    if args.show:
        print("comparison\tbaseline_ns\tcandidate_ns\tratio\tlow\thigh\tlosses\tties")
        for key, s in runs.items():
            print(
                key,
                s["baseline_ns_per_unit"],
                s["candidate_ns_per_unit"],
                s["median_speedup"],
                *s["bootstrap_95"],
                *counts[key],
                sep="\t",
            )
    print(
        f"Verified {len(runs) * 30} paired blocks in {len(runs)} direct x86 comparisons"
    )


if __name__ == "__main__":
    main()
