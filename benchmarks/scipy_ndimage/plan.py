"""Frozen test matrix for scipy.ndimage and the SSIM caller. No SciPy imports."""

import json
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
from typing import NamedTuple

import activity_check
import batch_stats
import paired_evidence as paired
import record
from record import require

from scipy_ndimage import helper_image
from scipy_ndimage.linked_build import (
    FLAGS,
    LAYOUTS,
    ORDER,
    SDIST,
    VARIANTS,
    WHEEL,
    module_paths,
)
from scipy_ndimage.scenes import SCENES, SEEDS
from scipy_ndimage.visits import counts, predict

CPUS = activity_check.CPUS
DRIVER = "benchmarks/ndimage_linked.py"
FIXTURE = Path(__file__).resolve().parents[1] / "evidence/ndimage-linked-inputs.json"
FIXTURE_SHA = "2563cecbdb875a88977295031e203f6e29c37c3d5f942ddd028d33bc30be9bd5"
STANDARD = (("wheel", "checked"), ("clang", "checked"), ("gcc", "checked"))
ADDITIONAL = (
    ("clang", "grouped"),
    ("gcc", "gccgroup"),
    ("grouped", "checked"),
    ("gccgroup", "checked"),
    ("previous", "grouped"),
    ("gccprevious", "gccgroup"),
    ("previous", "checked"),
    ("gccprevious", "checked"),
)
FULL = ("chart", "spots", "label", "ssimcamera", "ssimcoins")
PLACEBO = ("clang", "repeat")
CONTROLS = (
    "foreign-binding",
    "wrong-position",
    "skipped-trace",
    "short-group",
    "fortran",
    "overlap",
    "double-mapping",
    "positive-overflow",
    "negative-overflow",
)
PACKAGES = {
    "ImageIO": "2.39.0",
    "lazy-loader": "0.6",
    "networkx": "3.7",
    "numpy": "2.5.5",
    "packaging": "26.4",
    "pillow": "13.0.0",
    "scikit-image": "0.26.0",
    "scipy": "1.18.1",
    "tifffile": "2026.12.12",
}
ENTRIES = ("PyInit__nd_image", "Py_UniformFilter1D", "Py_MinOrMaxFilter1D")


def pairs(case):
    yield from STANDARD
    if case in FULL:
        yield from ADDITIONAL
    if case == "spots":
        yield PLACEBO


def targets():
    return [(case, a, b) for case in SCENES for a, b in pairs(case)]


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

    def image(self, name):
        return "wheel" if name == "wheel" else f"{name}-{self.layout}"

    def link(self, name):
        return f"{self.image(name)}-s{self.seed}"


@cache
def schedule(cpu: int) -> tuple[tuple[Cell, ...], ...]:
    """Short parts limit the amount of work invalidated by a host exclusion."""
    require(cpu in CPUS, "study CPU")
    parts = []
    for case in SCENES:
        if case == "ssimcoins":
            # Keep the small SSIM caller above the half-second host
            # sampling window by collecting all pairs for one layout.
            for layout in LAYOUTS:
                parts.append(
                    tuple(
                        Cell(case, layout, s, a, b)
                        for a, b in pairs(case)
                        for s in SEEDS
                    )
                )
        elif case in FULL:
            for layout in LAYOUTS:
                for a, b in pairs(case):
                    parts.append(tuple(Cell(case, layout, s, a, b) for s in SEEDS))
        else:
            parts.append(
                tuple(
                    Cell(case, layout, s, a, b)
                    for s in SEEDS
                    for layout in LAYOUTS
                    for a, b in pairs(case)
                )
            )
    if cpu == CPUS[-1]:
        return tuple(part[::-1] for part in reversed(parts))
    return tuple(parts)


def analyze(rows):
    return batch_stats.analyze(rows, targets(), tuple(product(CPUS, LAYOUTS, SEEDS)))


def output(cpu):
    return Path(f".local/ndimage-linked-{cpu}")


def original(name):
    return name.replace("repeat-", "clang-")


def images(cells):
    return sorted({c.image(name) for c in cells for name in (c.baseline, c.candidate)})


def copy_keys(cells):
    return {c.link(name) for c in cells for name in (c.baseline, c.candidate)}


def controls(cells):
    return {
        c.link("checked"): list(CONTROLS) for c in cells if c.candidate == "checked"
    }


def input_record(case, seed, source, output, detail, nbytes):
    scene = SCENES[case]
    visits = predict(scene)
    expected = {"label": scene.units * 4 + 8, "ssim": 8}.get(
        scene.kind, scene.units * 4
    )
    require(type(nbytes) is int and nbytes == expected, "output byte count")
    require(
        seed in SEEDS and all(record.sha256_ok(h) for h in (source, output, detail)),
        "scene digests",
    )
    require((output != detail) == (scene.kind == "ssim"), "unexpected SSIM map digest")
    return {
        "case": case,
        "seed": seed,
        "input_sha256": source,
        "output_sha256": output,
        "reference_sha256": detail,
        "nbytes": nbytes,
        "visits_sha256": paired.checksum(visits),
        "counts": list(counts(visits)),
    }


def verify_build(build):
    keys = module_paths().keys()
    require(
        build["images"].keys() == keys
        and build["images"]["wheel"] == WHEEL
        and len(set(build["images"].values())) == len(keys)
        and all(map(record.sha256_ok, build["images"].values()))
        and build["sdist"] == SDIST
        and build["wheel"] == WHEEL
        and build["flags"] == list(FLAGS)
        and build["symbols"].keys() == keys - {"wheel"}
        and build["objects"].keys()
        == {f"{name}/{unit}" for name in VARIANTS for unit in ORDER},
        "ndimage build inventory",
    )
    for name, (family, kind) in VARIANTS.items():
        callers = []
        for layout in LAYOUTS:
            symbols = build["symbols"][f"{name}-{layout}"]
            require(
                set(ENTRIES).issubset(symbols)
                and ("_uniform_filter_groups" in symbols) == (kind != "original"),
                "extension symbols",
            )
            callers.append(symbols["NI_UniformFilter1D"][0])
        require(
            len({pc % (64 if family == "clang" else 4096) for pc in callers}) == 2,
            "caller placement",
        )


def validate(f):
    build = f["build"]
    verify_build(build)
    require(
        {k: v["effect"] for k, v in f["mutants"].items()}
        == {
            "short": "missing short helper call",
            "alias": "changed overlap iteration order",
            "reflect": "21 changed elements",
            "slice": "80 changed elements",
        }
        and all(record.sha256_ok(v["source"]) for v in f["mutants"].values()),
        "caller changes",
    )
    edge = f["boundaries"]
    totals = edge["totals"]
    require(
        edge["arms"] == sorted(build["images"])
        and edge["seed"] == SEEDS[0]
        and edge["cases"]["lanes"] == 3 * 10 * 15 * 2
        and edge["cases"]["capacity"] == 3 * 16 * 3 * 2
        and edge["cases"]["slice"] == 3 * 18 * 5
        and edge["cases"]["overlap"] == 4 * 5 * 2
        and sum(edge["cases"].values()) == totals["grouped"] + totals["scalar"] == 1977
        and totals["invalid"] == 0
        and totals["visits"] >= totals["calls"] >= 2 * totals["grouped"] > 0
        and totals["groups"] > 0
        and totals["tails"] > 0
        and record.sha256_ok(edge["output_sha256"]),
        "boundary suite",
    )
    require(
        f["python"]["packages"] == PACKAGES and f["python"]["version"] == "3.14.6",
        "Python environment",
    )
    require(f["entries"].keys() == build["images"].keys(), "entrypoint inventory")
    for name, entries in f["entries"].items():
        require(entries.keys() == set(ENTRIES), "extension entry inventory")
        for symbol, (va, offset, size, digest) in entries.items():
            require(
                all(type(x) is int and x > 0 for x in (va, offset, size))
                and record.sha256_ok(digest),
                "extension entry shape",
            )
            if name != "wheel":
                require(
                    [va, size] == build["symbols"][name][symbol],
                    "extension symbol placement",
                )
    require(
        f["helpers"].keys() == {f"checked-{layout}" for layout in LAYOUTS},
        "checked builds",
    )
    for name, h in f["helpers"].items():
        helper_image.check_helper(h)
        require(h["sha256"] == build["images"][name], "wrong helper library")
        init = h["ranges"][helper_image.INIT]
        require(
            f["entries"][name][helper_image.INIT]
            == [init[k] for k in ("vaddr", "offset", "size", "sha256")],
            "mismatched Python initializer",
        )
        for symbol, s in h["ranges"].items():
            size = helper_image.BODY if symbol == helper_image.HELPER else s["size"]
            require(
                [s["vaddr"], size] == build["symbols"][name][symbol],
                "wrong helper placement",
            )
    require(
        f["inputs"].keys() == {f"{c}-s{s}" for c in SCENES for s in SEEDS},
        "fixture inventory",
    )
    for case, seed in product(SCENES, SEEDS):
        entry = f["inputs"][f"{case}-s{seed}"]
        expect = input_record(
            case,
            seed,
            entry["input_sha256"],
            entry["output_sha256"],
            entry["reference_sha256"],
            entry["nbytes"],
        )
        require(paired.checksum(entry) == paired.checksum(expect), "scene receipt")
    for case in SCENES:
        distinct = {f["inputs"][f"{case}-s{s}"]["input_sha256"] for s in SEEDS}
        require(
            len(distinct) == (1 if case in ("camera", "coins") else len(SEEDS)),
            "input diversity",
        )
    for seed in SEEDS:
        require(
            f["inputs"][f"spots-s{seed}"]["input_sha256"]
            == f["inputs"][f"label-s{seed}"]["input_sha256"],
            "label input",
        )


@cache
def fixture():
    raw = FIXTURE.read_bytes()
    require(sha256(raw).hexdigest() == FIXTURE_SHA, "linked ndimage fixture")
    data = json.loads(raw, object_pairs_hook=record.unique_fields)
    validate(data)
    return data


def libraries(data):
    return {
        str(p): {
            "sha256": data["build"]["images"][name],
            "text": json.dumps(data["entries"][name], sort_keys=True),
        }
        for name, p in module_paths().items()
    }


def verify_libraries(measured):
    require(measured == libraries(fixture()), "linked ndimage libraries")
