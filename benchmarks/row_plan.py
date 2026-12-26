"""Frozen design shared by the BF16 batch driver and portable reader."""

import json
from functools import cache
from itertools import batched
from pathlib import Path
from typing import NamedTuple

import activity_check
import paired_evidence as paired
from record import digest, require, unique_fields
from row_dispatch import CONTROLS, EXACT, MASKED, ROW, check_evidence
from row_inputs import CASES, SEEDS

DRIVER = "benchmarks/row_study.py"
GGML = "ggml_cpu_fp32_to_bf16"
BASE = Path("build/llama/bin/libggml-base.so")
CPU = BASE.with_name("libggml-cpu.so")
LLAMA = "9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567"
FLAGS = "-O3 -DNDEBUG -march=native -fno-fast-math -ffp-contract=off -fno-lto"
LAYOUTS = ("main", "alt")
LIBS = {k: Path(f"build/row-study/{k}.so") for k in LAYOUTS}
CPUS = activity_check.CPUS
FIXTURE = Path(__file__).with_name("evidence") / "row-dispatch.json"
FIXTURE_SHA = "748292e0a2aebb9e35dda95558702ed6f1180f71e87c9bb8aba75f78ee9f9001"
# Full DSO digests and symbol listings as reported by trial.image.
LIBRARIES = "36693c3e80c979e9f2771f9b79af742a485e110c0ea85c2e28826a2ddede2889"
BASE_SHA = "941f9ff0f8419991201b70901c653265a215a020ad7def9443f944cc77adb547"
CPU_SHA = "94591677eff390ff46db2117e04e34dd0f7ef2da1b01630ef6d5267e8ba06667"
CONTROL = (*CONTROLS, "foreign-copy", "flushed-subnormal")
PAIRS = (
    *((b, MASKED) for b in (ROW, GGML, *EXACT)),
    *((b, ROW) for b in (GGML, "packed_lift", "probe64", "probe128")),
)


class Cell(NamedTuple):
    case: str
    layout: str
    seed: int
    baseline: str
    candidate: str

    @property
    def key(self):
        return f"{self.layout}-{self.case}-{self.baseline}-vs-{self.candidate}-s{self.seed}"

    @property
    def fixture(self):
        return f"{self.case}-s{self.seed}"

    @property
    def link(self):
        return f"{self.layout}-s{self.seed}"


@cache
def schedule(cpu: int) -> tuple[tuple[Cell, ...], ...]:
    """Reverse the entire schedule on the second core, retaining whole parts."""
    require(cpu in CPUS, "study CPU")
    parts = []
    for case in CASES:
        # Keep streaming parts short. Every comparison still has all seeds.
        width = 1 if case == "stream" else 4
        for pairs in batched(PAIRS, width):
            for layouts in (("main",), ("alt",)) if width == 1 else (LAYOUTS,):
                parts.append(
                    tuple(
                        Cell(case, layout, seed, b, c)
                        for seed in SEEDS
                        for layout in layouts
                        for b, c in pairs
                    )
                )
    if cpu == CPUS[-1]:
        return tuple(part[::-1] for part in reversed(parts))
    return tuple(parts)


def output(cpu):
    return Path(f".local/row-study-{cpu}")


@cache
def images():
    raw = FIXTURE.read_bytes()
    require(digest(raw) == FIXTURE_SHA, "linked image inventory")
    layouts = json.loads(raw, object_pairs_hook=unique_fields)
    require(layouts.keys() == set(LAYOUTS), "row layouts")
    for evidence in layouts.values():
        check_evidence(evidence, evidence["image"]["sha256"], {GGML: CPU_SHA})
    return layouts


def verify_libraries(libraries):
    paths = [*LIBS.values(), CPU, BASE]
    require(list(libraries) == [str(p) for p in paths], "row library paths")
    require(
        paired.checksum({p.name: libraries[str(p)] for p in paths}) == LIBRARIES,
        "row binaries or symbol lists",
    )
    for layout, path in LIBS.items():
        require(
            libraries[str(path)]["sha256"] == images()[layout]["image"]["sha256"],
            "row library identity",
        )
    require(
        libraries[str(CPU)]["sha256"] == CPU_SHA
        and libraries[str(BASE)]["sha256"] == BASE_SHA,
        "ggml libraries",
    )
