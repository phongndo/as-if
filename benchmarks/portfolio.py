"""Replay the quantitative comparisons in docs/optimization-portfolio.md offline.

Rows below declare the workload, denominator, candidate, units per invocation
and display precision. No timing is inferred from a neighbouring comparison.
Read only the named archives, check their identity and complete paired panels,
then derive the printed times, ratios and losses with rational arithmetic.
Check the related repeat, calibration, setup and ranking figures as well.

This is an independent check on the published summary. The individual study
readers own the build, output, activity and interval checks. Neither this
reader nor a file digest authenticates a host, proves a theorem or validates
editorial judgments. Unlisted studies and new sections are outside its scope.
"""

from __future__ import annotations

import csv
import hashlib
import io
import json
import math
import re
import tarfile
import zlib
from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "docs/optimization-portfolio.md"
SEEDS = (11, 29, 47)
COMPARE = "Comparisons of a square root or a quotient"
FMA = "Correct BF16 fused multiply-add"
MEAN = "RMSNorm with the serial result"
STAGED = "Reciprocal of a rounded square root"
DIRECT = "Reciprocal square root rounded once"
DOT = "NVFP4 expert dots"
COLUMNS = "Q4 weights interleaved for 16 dot products"
NMS = "Non-maximum suppression"
EXP = "Vector exponential with correct rounding"
HEAD = "Selective recomputation in a greedy output layer"
LOG = "tests/colab/evidence/t4-projection.txt"

# Links in reading order. Commit the sorted (repository path, file digest)
# pairs per section. This binds the full manifests and CSVs before parsing.
SOURCES = {
    COMPARE: (
        (
            "root-literal root-size root-stream root-dynamic quotient-power quotient-size "
            "quotient-stream quotient-decimal retime-root-literal retime-root-stream"
        ),
        "b0a71fa5d8d0dfe183d9c9eb77477543204bcf197ddd8ca45ef085772489919b",
    ),
    FMA: (
        "bfone-hot bfone-stream bfone-size retime-bfone-hot retime-bfone-stream",
        "3abd523fca94a7f97a154e0cc92af2d6cd95dd3a40be729baeac528a4d6f31ce",
    ),
    MEAN: (
        "ordered ordered-alt mean mean-alt",
        "7d46762e0c4d82df68d3b4eb08ae0f240a9b9f900bd023eb8163f43e9bd97e05",
    ),
    STAGED: (
        "staged-inverse staged-late retime-staged-late cubic/asif-cubic-times.00",
        "494df9c30abbeeca4986caf060a882baa9d8d30762c47aac3ca9ef2f5a38b363",
    ),
    DIRECT: (
        (
            "dx16-core dx16-core-alt dx8-core dx8-core-alt dx-lifts dx-lifts-alt "
            "force/asif-force-times.00 direct/asif-direct-times.00"
        ),
        "c9464172ff5a32a9993367f06e70b95b7e88cb76033710d342e6c2bd2455580e",
    ),
    DOT: (
        "nvq nvq-alt nvqd nvqd-alt nvqs nvqs-alt nvb nvb-alt",
        "f274c304d60e40cb8055682097dd278fb21f543237b284c76e8726de26a5af13",
    ),
    COLUMNS: (
        "columns-main columns-reverse",
        "3e6efdeb855e0ca074355d80863f5e46b7a31a49391b6811062c817142ed8057",
    ),
    NMS: (
        "nms-real nms-causes nms-stress detector-main detector-alt",
        "ebc914bf002680a547e6b8e408d1fbef95ff957d1a3c611cc75b8ff10c0c3898",
    ),
    EXP: (
        "xp-clang xp-clang-alt xp-gcc xp-gcc-alt",
        "4e03a5f578c436ec60fb5fbd60263bf1d3f89853f63fb40ed943e5662a5e717a",
    ),
    HEAD: (
        "projection/t4.csv " + LOG,
        "b5aaa5e45fc36794e56b3c65fc5b90d495fcd4420f8b9f8ba07c1a100d9d8f09",
    ),
}

# Each line names an exact run, number of units per invocation, decimal
# places for times, and the corresponding table label in reading order.
# The streaming NVFP4 panel changes "hot" to "stream" and 1 matrix to 64.
NS = "Case | Baseline → candidate, ns per element | Ratio | Losses"
MIXED = "Case | Baseline → candidate | Ratio | Losses"
TABLES = {
    COMPARE: [
        (
            NS,
            """
root-literal/f32-2048-clt-stock-vs-opt            2048 4  `sqrt(x) < c`, 2,048
root-size/f32-17-clt-stock-vs-opt                   17 3  Same, 17
root-stream/f32-8388608-clt-stock-vs-opt       8388608 4  Same, stream of 8,388,608
root-dynamic/f32-2048-lt-stock-vs-opt             2048 4  `sqrt(x) < y`, 2,048
root-size/f32-17-lt-stock-vs-opt                    17 3  Same, 17
root-stream/f32-8388608-lt-stock-vs-opt        8388608 3  Same, stream of 8,388,608
quotient-power/f32-2048-one-stock-vs-wide         2048 4  `x/y > 1`, 2,048
quotient-power/f32-2048-half-stock-vs-wide        2048 4  `x/y > 0.5`, 2,048
quotient-size/f32-257-half-stock-vs-wide           257 4  Same, 257, offset
quotient-size/f32-7-half-stock-vs-wide               7 3  Same, 7, offset
quotient-stream/f32-8388608-half-stock-vs-wide  8388608 3  Same, stream of 8,388,608
quotient-decimal/f32-2048-decimal3-stock-vs-wide     2048 4  `x/y > 0.3f` via binary64, 2,048
""",
        ),
    ],
    FMA: [
        (
            NS,
            """
bfone-hot/4096-zen_dual-vs-zen_clean              4096 4  Handwritten `zen_dual` → packed pass
bfone-hot/4096-odd-vs-zen_clean                   4096 4  Earlier pass → packed `as-if-bfpack`
bfone-hot/4096-odd-vs-bfone                       4096 4  Earlier pass → unpacked `as-if-bfone`
bfone-stream/16777216-odd-vs-zen_clean        16777216 4  Earlier pass → packed, stream of 16,777,216
bfone-size/17-odd-vs-zen_clean                      17 3  Same passes, 17, two-byte offset
bfone-size/3-odd-vs-zen_clean                        3 3  Same, 3, two-byte offset
bfone-size/17-zen_pack-vs-zen_clean                 17 3  Handwritten `zen_pack` → packed pass, 17, two-byte offset
bfone-size/3-pair-vs-zen_clean                       3 3  Earlier `pair` → packed pass, 3, two-byte offset
""",
        ),
    ],
    MEAN: [
        (
            "400 calls from one Inkling 2 Mini decode step | Baseline → candidate, µs | Ratio | Losses",
            """
ordered/d0-guarded-vs-optimized                1081344 1  Pass against handwritten guarded code
ordered/d0-tile8-vs-optimized                  1081344 1  Pass against 8-row tiles
ordered/d0-stock-vs-optimized                  1081344 1  Pass against stock Clang
mean/d0-ggml-vs-guarded                        1081344 1  Handwritten against ggml
""",
        ),
        (
            "Pass on other shapes | Baseline → candidate, µs | Ratio | Losses",
            """
ordered/wide-tile8-vs-optimized                 294912 1  128 rows of 2,304, against 8-row tiles
ordered/mixed-tile8-vs-optimized                294912 2  Same shape, 16 rows replayed, against tiles
ordered/short-tile8-vs-optimized                  4096 3  128 rows of 32, against tiles
ordered/cliff-stock-vs-optimized                 36864 2  All 16 rows of 2,304 replayed, against Clang
ordered/cliff-tile8-vs-optimized                 36864 2  Same, against tiles
ordered/stream-stock-vs-optimized             10485760 0  40 MiB of input, against Clang
""",
        ),
    ],
    STAGED: [
        (
            NS,
            """
staged-inverse/hot-native-vs-fixup                4096 4  Native → kernel, 4,096 hot
staged-inverse/chain-native-vs-fixup              4096 4  Same, dependent chain
staged-late/hot-stock-vs-late                     4096 4  Clang → pass, 4,096 hot
staged-late/offset-stock-vs-late                  4096 4  Same, one-float offset
staged-late/hot-gcc-vs-late                       4096 4  GCC → pass, 4,096 hot
staged-late/short-stock-vs-late                     16 3  Clang → pass, 16
staged-late/short-gcc-vs-late                       16 4  GCC → pass, 16
staged-late/stream-stock-vs-late              16777216 3  Clang → pass, stream of 16,777,216
staged-late/force-stock-vs-late                   4096 3  Clang → pass, softened force
staged-late/subnormals-stock-vs-late              4096 4  Clang → pass, 4,096 positive subnormals
""",
        ),
    ],
    DIRECT: [
        (
            MIXED,
            """
dx16-core/hot-reduced-vs-unscaled                 4096 4  16 lanes, hot, reduced → unscaled
dx16-core/hot-serial-vs-unscaled                  4096 4  16 lanes, hot, widening → unscaled
dx16-core/stream-serial-vs-unscaled           16777216 2  16 lanes, stream, widening → unscaled
dx8-core/hot-reduced-vs-unscaled                  4096 3  8 lanes, hot, reduced → unscaled
dx8-core/tiny-serial-vs-wrapped                   4096 3  8 lanes, all subnormal, widening → multiply wrapper
dx-lifts/tiny-serial-vs-converted                 4096 4  8 lanes, all subnormal, widening → conversion wrapper
force/40960x128                                      1 3  T4 force, 40,960 particles, CUDA intrinsic → normal-only
force/20480x128                                      1 3  T4 force, 20,480 particles, CUDA intrinsic → normal-only
""",
        ),
    ],
    DOT: [
        (
            "Gate/up matrix, one thread | Reused, µs | Ratio | Losses | Streamed, µs | Ratio | Losses",
            """
nvqd/up-hot-raw-vs-x86                               1 1  First raw → packed, 16 rows
nvq/up-hot-ggml-vs-x86                               1 1  ggml → packed, 16 rows
nvqs/up-hot-ggml-vs-g_grouped                        1 1  ggml → raw, grouped, GCC
nvqs/up-hot-ggml-vs-g_interleave                     1 1  ggml → raw, one row, GCC
nvq/up-pack-ggml-vs-pack                             1 1  ggml → pack on every call
""",
        ),
    ],
    COLUMNS: [
        (
            "Comparison | Baseline → candidate, ms | Ratio | Losses",
            """
columns/prefill-rows-vs-guarded                     41 2  Prefill, packed rows → guarded columns
columns/prefill-rows-vs-separate                    41 2  Prefill, packed rows → columns without fusion
columns/prefill-separate-vs-guarded                 41 2  Prefill, columns without fusion → guarded
columns/decode-rows-vs-guarded                       8 2  Eight decode steps, packed rows → guarded columns
columns/decode-separate-vs-guarded                   8 2  Same, columns without fusion → guarded
""",
        ),
    ],
    NMS: [
        (
            MIXED,
            """
nms-real/image-stock-vs-sorted_forward_fma           1 0  Six calls per image, rebuilt scalar torchvision → planned forward
nms-causes/image-stock-vs-forward_stock              1 0  Layout and vector scan, original arithmetic and sort
nms-causes/image-sorted_forward_stock-vs-sorted_forward_fma        1 1  Original → floored threshold and guarded FMA, sort shortcut in both
nms-causes/image-forward_floor-vs-forward_fma        1 1  Floored threshold with division → guarded FMA, library sort in both
nms-real/image-sorted_reverse_fma-vs-sorted_forward_fma        1 1  Reverse → planned forward, same guards and sort shortcut
nms-stress/fallback-stock-vs-sorted_forward_fma        1 1  Guard fails on last of 257 boxes, scalar → forward
detector/wheel-vs-sorted_forward_fma                 1 0  Whole Faster R-CNN, installed wheel → forward
""",
        ),
    ],
    EXP: [
        (
            "Case | Baseline → candidate, ns per value | Ratio | Losses",
            """
xp/compact-wide8-vs-rn8x8                         4096 3  4,096, narrowed glibc → `rn8x8`
xp/offset-wide8-vs-rn8x8                          4112 3  Same, 4,112, one-float offset
xp/stream-wide8-vs-rn8x8                      10485760 3  Same, stream of 10,485,760
xp/compact-rn8x16-vs-rn8x8                        4096 3  4,096, alternative table `rn8x16` → `rn8x8`
xp/compact-wide4-vs-rn4x2                         4096 3  4,096, narrowed glibc → `rn4x2`
""",
        ),
    ],
}


def table_rows(records: str) -> Iterable[tuple[str, str, int, int]]:
    for line in records.strip().splitlines():
        query, units, places, label = line.split(maxsplit=3)
        yield label, query, int(units), int(places)


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def path(name: str) -> str:
    if name == LOG:
        return LOG
    return "benchmarks/evidence/" + (name if "/" in name else name + ".tar.gz")


def sources(root: Path) -> dict[str, bytes]:
    return {
        name: (root / path(name)).read_bytes()
        for names, _ in SOURCES.values()
        for name in names.split()
    }


def check_sources(files: dict[str, bytes]) -> None:
    expected_files = {name for names, _ in SOURCES.values() for name in names.split()}
    require(files.keys() == expected_files, "portfolio source inventory")
    for section, (names, expected) in SOURCES.items():
        digest = hashlib.sha256()
        for name in sorted(names.split(), key=path):
            data = files[name]
            digest.update(f"{path(name)} {hashlib.sha256(data).hexdigest()}\n".encode())
        require(digest.hexdigest() == expected, f"{section} source digest")


@dataclass(frozen=True)
class Cell:
    baseline: Fraction
    candidate: Fraction
    ratios: tuple[Fraction, ...]
    short_blocks: int = 0
    short_arms: int = 0

    @property
    def ratio(self) -> Fraction:
        return median(self.ratios)


Panel = tuple[Cell, ...]


def paired(pairs: list[tuple[Fraction, Fraction]]) -> Cell:
    return Cell(
        median(a for a, _ in pairs),
        median(b for _, b in pairs),
        tuple(a / b for a, b in pairs),
    )


def span(values: Iterable[Fraction], digits: int = 3) -> str:
    xs = list(values)
    lo, hi = (format(x, f",.{digits}f") for x in (min(xs), max(xs)))
    return lo if lo == hi else f"{lo}–{hi}"


def ratio(panel: Panel) -> str:
    return span(c.ratio for c in panel)


def blocks(panel: Panel) -> int:
    return sum(len(c.ratios) for c in panel)


def losses(panel: Panel) -> int:
    return sum(r < 1 for c in panel for r in c.ratios)


def archive(raw: bytes) -> tuple[dict, dict[str, bytes]]:
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as source:
        for item in source:
            if not item.isfile() or item.name in files:
                raise ValueError(f"invalid archive member {item.name}")
            member = source.extractfile(item)
            if member is None:
                raise ValueError(f"missing member {item.name}")
            files[item.name] = member.read()
    meta = json.loads(files.pop("manifest.json"))
    require(
        meta["status"] == "complete"
        and not meta["changes"]
        and not meta["exploratory"]
        and meta["hardware"]["model name"] == "AMD Ryzen 9 9950X 16-Core Processor",
        "CPU host or completion status",
    )
    require(set(files) == {k + ".csv" for k in meta["runs"]}, "CSV inventory")
    return meta, files


def layouts(suite: str) -> Iterable[tuple[str, str]]:
    """Return the exact archive and CSV prefix for each build and link order."""
    base = suite.removeprefix("retime-")
    family, _, task = base.partition("-")
    for alt in (False, True):
        layout = "alt" if alt else "main"
        suffix = "-alt" if alt else ""
        if family == "root":
            yield suite, f"bench-root{suffix}-{task}-"
        elif family in ("quotient", "bfone"):
            yield suite, f"{layout}-{task}-"
        elif family == "staged":
            yield suite, f"bench-{task}{suffix}-"
        elif family == "nms":
            yield suite, f"{layout}-"
        elif family == "detector":
            yield f"detector-{layout}", f"{layout}-detector-"
        elif family == "columns":
            yield (
                "columns-reverse" if alt else "columns-main",
                f"bench-columns{suffix}-",
            )
        elif family == "xp":
            for compiler in ("clang", "gcc"):
                name = f"xp-{compiler}{suffix}"
                yield name, name + "-"
        else:
            yield suite + suffix, suite + suffix + "-"


def time_divisor(query: str, units: int) -> int:
    # A duration covers a complete capture, forward pass, matrix or element,
    # depending on the table. The CSV nanoseconds include repeated calls.
    if query.startswith(("ordered/", "mean/")):
        return 1000
    if query.startswith(("columns/", "dx16-core/stream-", "detector/")):
        return 1_000_000
    if query.startswith(("nms-", "nv")):
        return 1000 * units
    return units


CPU_FIELDS = [
    "block",
    "baseline_ns",
    "candidate_ns",
    "baseline_hash",
    "candidate_hash",
    "first",
    "repetitions",
]


def cpu_cell(query: str, units: int, seed: int, meta: dict, raw: bytes) -> Cell:
    require(
        meta["seed"] == seed
        and meta["blocks"] == 30
        and meta["units"] == units
        and type(meta["repetitions"]) is int
        and meta["repetitions"] > 0,
        f"{query} seed, units or repetitions",
    )
    rows = csv.reader(io.StringIO(raw.decode("ascii")), strict=True)
    require(next(rows, None) == CPU_FIELDS, f"{query} header")
    before, after = query.rsplit("-vs-", 1)
    before = before.split("/")[-1].rsplit("-", 1)[-1]
    reps = meta["repetitions"]
    first = set()
    pairs = []
    for block, row in enumerate(rows):
        require(
            len(row) == 7
            and row[0] == str(block)
            and row[6] == str(reps)
            and row[3] == row[4] == meta["output_sha256"]
            and all(re.fullmatch("[1-9][0-9]*", field) for field in row[1:3]),
            f"{query} block {block}",
        )
        first.add(row[5])
        pairs.append((int(row[1]), int(row[2])))
    require(
        len(pairs) == 30 and first == {before, after}, f"{query} incomplete pairing"
    )
    divisor = time_divisor(query, units)
    result = paired(
        [(Fraction(a, reps * divisor), Fraction(b, reps * divisor)) for a, b in pairs]
    )
    # Compare to, but never calculate a displayed figure from, saved floats.
    for name, value in (
        ("baseline_ns_per_unit", result.baseline * divisor / units),
        ("candidate_ns_per_unit", result.candidate * divisor / units),
        ("median_speedup", result.ratio),
    ):
        require(
            math.isclose(meta[name], float(value), rel_tol=1e-15), f"{query} {name}"
        )
    return Cell(
        result.baseline,
        result.candidate,
        result.ratios,
        sum(min(a, b) < 500_000 for a, b in pairs),
        sum(t < 500_000 for pair in pairs for t in pair),
    )


def cpu_panel(
    archives: dict[str, tuple[dict, dict[str, bytes]]], query: str, units: int
) -> Panel:
    suite, case = query.split("/")
    cells = []
    identities = {}
    origins = set()
    revisions = set()
    crosses_one = 0
    for name, prefix in layouts(suite):
        meta, files = archives[name]
        revisions.add(meta["revision"])
        for seed in SEEDS:
            key = f"{prefix}{case}-s{seed}"
            if key not in meta["runs"] or key in origins:
                raise ValueError(f"{name} missing or repeated layout {key}")
            origins.add(key)
            run = meta["runs"][key]
            if suite == "detector":
                lo, hi = run["bootstrap_95"]
                crosses_one += lo <= 1 <= hi
            hashes = run["input_sha256"], run["output_sha256"]
            require(
                identities.setdefault(seed, hashes) == hashes,
                f"{query} fixture mismatch",
            )
            cells.append(cpu_cell(query, units, seed, run, files[key + ".csv"]))
    require(len(cells) == (12 if suite == "xp" else 6), f"{query} layout count")
    require(len(revisions) == 1, f"{query} mixed revisions")
    if suite == "detector":
        require(crosses_one == 5, "Faster R-CNN retained intervals")
    if case.startswith("d0-"):
        require(len(set(identities.values())) == 1, f"{query} capture varies by seed")
    if case.startswith(("image-", "wheel-", "prefill-", "decode-", "up-hot-")):
        require(
            len({source for source, _ in identities.values()}) == 3,
            f"{query} repeated input",
        )
    return tuple(cells)


# Task order, warmups, and device work counts from the four separate pilots.
MAPS = {
    "four": 1 << 26,
    "one": 1 << 26,
    "map": 1 << 24,
    "mixed": 1 << 24,
    "unit": 1 << 21,
}
TASKS = {
    "cubic": {**MAPS, "inv": 1 << 26},
    "direct": MAPS,
    "force": {
        "4096x128": 4096**2,
        "20480x128": 20480**2,
        "40960x128": 40960**2,
        "20480x256": 20480**2,
    },
    "projection": {"1": 1, "16": 16},
}
GPU_FIELDS = ["task", "seed", "block", "slot", "arm", "items", "ms"]
HEAD_FIELDS = [
    "queries",
    "seed",
    "block",
    "order",
    "method",
    "device_ms",
    "submit_ms",
    "sync_ms",
    "read_verify_ms",
]
HEAD_SEEDS = (4173, 28144, 63019)


def arms(pilot: str, task: str) -> set[str]:
    if pilot == "force":
        return {"native", "normal", "late", "linear", "nearest", "raw", "wide"}
    if pilot == "cubic":
        if task == "inv":
            return {"cubic", "divide", "reciprocal"}
        return {"explicit", "final", "guarded", "short", "source"}
    if pilot == "direct":
        return {"late", "linear", "native", "wide"} | (
            set() if task == "mixed" else {"normal"}
        )
    return {"dense", "dp4a", "integer", "sgemm"}


def device_trials(
    pilot: str, raw: bytes
) -> dict[str, dict[int, list[dict[str, Fraction]]]]:
    projection = pilot == "projection"
    rows = csv.reader(io.StringIO(raw.decode("ascii")), strict=True)
    header = HEAD_FIELDS if projection else GPU_FIELDS
    require(next(rows, None) == header, f"{pilot} device header")
    tasks = TASKS[pilot]
    order = (
        [(task, s) for task in tasks for s in HEAD_SEEDS]
        if projection
        else [(task, s) for s in SEEDS for task in tasks]
    )
    data: dict[str, dict[int, list[dict[str, Fraction]]]] = {t: {} for t in tasks}
    for task, seed in order:
        names = arms(pilot, task)
        samples = []
        for block in range(-2 if projection else -5, 30):
            sample = {}
            for slot in range(len(names)):
                fields = next(rows, [])
                require(
                    len(fields) == len(header)
                    and fields[:4] == [task, str(seed), str(block), str(slot)],
                    f"{pilot} device schedule",
                )
                arm = fields[4]
                require(arm in names and arm not in sample, f"{pilot} device arm")
                require(
                    projection or fields[5] == str(tasks[task]), f"{pilot} work count"
                )
                clocks = [Fraction(s) for s in fields[5 if projection else 6 :]]
                require(min(clocks) > 0, f"{pilot} device clock")
                sample[arm] = clocks[0]
            if block >= 0:
                samples.append(sample)
        data[task][seed] = samples
    require(next(rows, None) is None, f"{pilot} extra device rows")
    return data


def device_panels(files: dict[str, bytes]) -> dict[str, Panel]:
    panels = {}
    for pilot in TASKS:
        raw = (
            files["projection/t4.csv"]
            if pilot == "projection"
            else zlib.decompress(files[f"{pilot}/asif-{pilot}-times.00"])
        )
        data = device_trials(pilot, raw)
        for task, by_seed in data.items():
            if task == "inv":
                continue
            # The projection plan reports DP4A / GemmEx. Device durations
            # and the direction of the loss in the text respect that order.
            before, alternatives = {
                "projection": ("dp4a", ("integer",)),
                "force": ("native", ("normal",)),
                "direct": ("native", ("late",)),
                "cubic": ("source", ("final", "guarded")),
            }[pilot]
            for after in alternatives:
                pairs = [
                    [(r[before], r[after]) for r in samples]
                    for samples in by_seed.values()
                ]
                # Force and direct root pool 90 blocks. Cubic and projection
                # first take one median per seed over 30 paired blocks.
                key = f"{pilot}/{task}"
                if pilot in ("force", "direct"):
                    panels[key] = (paired([p for group in pairs for p in group]),)
                else:
                    if pilot == "cubic":
                        key += "/" + after
                    panels[key] = tuple(paired(group) for group in pairs)
    return panels


def columns(query: str, panel: Panel, digits: int) -> list[str]:
    unit = ""
    if query.startswith(("force/", "detector/", "dx16-core/stream-")):
        unit = " ms"
    elif query.startswith("dx"):
        unit = " ns"
    elif query.startswith("nms-"):
        unit = " µs"
    base = span((c.baseline for c in panel), digits)
    candidate = span((c.candidate for c in panel), digits)
    ratios = span((c.ratio for c in panel), 5 if query.startswith("detector/") else 3)
    return [f"{base} → {candidate}{unit}", ratios, f"{losses(panel)}/{blocks(panel)}"]


EXTRA = {
    "retime-root-literal/f32-2048-clt-stock-vs-opt": 2048,
    "retime-root-stream/f32-8388608-clt-stock-vs-opt": 8388608,
    "quotient-decimal/f32-2048-decimal3-stock-vs-split": 2048,
    "retime-bfone-hot/4096-zen_dual-vs-zen_clean": 4096,
    "retime-bfone-stream/16777216-odd-vs-zen_clean": 16777216,
    "retime-staged-late/hot-stock-vs-late": 4096,
    "retime-staged-late/force-stock-vs-late": 4096,
    "nvqs/up-hot-g_raw-vs-g_grouped": 1,
    "nvqs/up-hot-c_raw-vs-c_grouped": 1,
    "nvb/up-hot-c_stock8-vs-c_auto8": 1,
    "nvb/up-stream-c_stock8-vs-c_auto8": 64,
    "nvb/up-hot-c_manual8-vs-c_auto8": 1,
    "xp/compact-mvec8-vs-mvec16": 4096,
}


def replay(files: dict[str, bytes]) -> dict[str, Panel]:
    check_sources(files)
    archives = {name: archive(data) for name, data in files.items() if "/" not in name}
    cases = EXTRA.copy()
    for tables in TABLES.values():
        for _, rows in tables:
            for _, query, units, _ in table_rows(rows):
                if not query.startswith("force/"):
                    cases[query] = units
                if query.startswith("nv") and "-hot-" in query:
                    cases[query.replace("-hot-", "-stream-")] = 64
    result = {
        query: cpu_panel(archives, query, units) for query, units in cases.items()
    }
    result.update(device_panels(files))
    return result


def sections(document: str) -> dict[str, str]:
    result = {}
    for part in document.split("\n## ")[1:]:
        title, _, text = part.partition("\n")
        require(title not in result, f"duplicate heading {title}")
        result[title] = text
    for heading in ("Ranked candidates", "How to read the numbers"):
        require(heading in result, f"missing section {heading}")
    for section, (names, _) in SOURCES.items():
        require(section in result, f"missing section {section}")
        linked = re.findall(
            r"\[([^\]]+)\]\(\.\./((?:benchmarks|tests/colab)/evidence/[^)]+)\)",
            result[section],
        )
        require(
            [target for _, target in linked] == [path(n) for n in names.split()],
            f"{section} evidence links",
        )
        for label, target in linked:
            if label in {"main", "alt", "alternate", "reverse"}:
                alternate = target.endswith(("-alt.tar.gz", "-reverse.tar.gz"))
                require(alternate == (label != "main"), f"{section} layout label")
    return result


def plain(text: str) -> str:
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
    return " ".join(text.replace("**", "").replace("`", "").split())


def check_tables(doc: dict[str, str], panels: dict[str, Panel]) -> tuple[int, int]:
    seen = set()
    for title, tables in TABLES.items():
        records = iter(
            s.strip() for s in doc[title].splitlines() if s.strip().startswith("|")
        )
        for header, rows in tables:
            require(next(records, None) == f"| {header} |", f"{title} header")
            require(
                next(records, None) == "|---|" + "---:|" * header.count("|"),
                f"{title} divider",
            )
            for label, query, _, digits in table_rows(rows):
                fields = next(records, "").split("|")
                context = f"{title} {query}"
                require(
                    len(fields) >= 2 and fields[0] == fields[-1] == "",
                    f"{context} missing row",
                )
                name = fields[1].strip()
                suite = query.split("/")[0]
                linked = f"[{label}](../{path(suite)})"
                require(name in (label, linked), f"{context} row or source")
                expected = []
                queries = [query]
                if title == DOT and "-hot-" in query:
                    queries.append(query.replace("-hot-", "-stream-"))
                for q in queries:
                    expected.extend(columns(q, panels[q], digits))
                    if not q.startswith("force/"):
                        require(q not in seen, f"{q} repeated comparison")
                        seen.add(q)
                if title == DOT and len(queries) == 1:
                    expected.extend(["unmeasured", "—", "—"])
                actual = [field.strip() for field in fields[2:-1]]
                require(
                    actual == expected,
                    f"{context} expected {' | '.join(expected)}, got {' | '.join(actual)}",
                )
        require(next(records, None) is None, f"{title} extra row")
    return len(seen), sum(blocks(panels[q]) for q in seen)


def projection_setup(log: str, csv_bytes: bytes) -> tuple[Fraction, Fraction, Fraction]:
    # Three smaller correctness runs precede the measured input in this log.
    stamp = f"file times {len(csv_bytes)} {hashlib.sha256(csv_bytes).hexdigest()}"
    require(log.splitlines().count(stamp) == 1, "projection timing commitment")
    matches = re.findall(
        r"^input 151936 4096 16 ms=[\d.]+\npack_w ms=([\d.]+)\npack_x ms=([\d.]+)\n"
        r"device Tesla T4 .*\ncublas \d+ allocated \d+ upload_ms ([\d.]+)$",
        log,
        re.MULTILINE,
    )
    require(len(matches) == 1, "projection measured packing run")
    w, x, upload = matches[0]
    return Fraction(w) / 1000, Fraction(x), Fraction(upload)


def check_device(
    doc: dict[str, str], p: dict[str, Panel], files: dict[str, bytes]
) -> None:
    staged = plain(doc[STAGED])
    guarded = p["cubic/four/guarded"]
    final = p["cubic/four/final"]
    require(
        f"three seed medians gave {span((c.baseline for c in guarded), 4)} ms for ordinary source and "
        f"{span((c.candidate for c in guarded), 4)} ms for the planned three-guard version ({ratio(guarded)}×). "
        f"Keeping only the final word took {span((c.candidate for c in final), 4)} ms ({ratio(final)}×)."
        in staged,
        "T4 four-chain seed medians",
    )
    force = p["force/40960x128"][0]
    require(
        "pool 90 shuffled blocks each at tile 128, unroll four" in plain(doc[DIRECT])
        and f"dividing the two median times gives {force.baseline / force.candidate:.3f}."
        in plain(doc[DIRECT]),
        "T4 force pooling or ratio of medians",
    )
    for key, panel in p.items():
        if key.startswith(("direct/", "cubic/")) and key.split("/")[1] in (
            "map",
            "mixed",
            "unit",
        ):
            require(span((c.ratio for c in panel), 2) == "1.00", f"{key} map parity")
    head = plain(doc[HEAD])
    many, one = p["projection/16"], p["projection/1"]
    require(
        all(r > 1 for c in many for r in c.ratios)
        and all(r < 1 for c in one for r in c.ratios),
        "T4 DP4A loss direction",
    )
    require(
        "151,936 × 4,096 Qwen3-8B matrix" in head
        and f"primary batch of 16 saved queries, DP4A took {span((c.baseline for c in many), 2)} ms "
        f"against {span((c.candidate for c in many), 2)} ms for integer cuBLAS GemmEx. DP4A lost every block."
        in head
        and f"first query alone reversed the outcome, {span((c.baseline for c in one), 2)} against "
        f"{span((c.candidate for c in one), 2)} ms."
        in head,
        "T4 projection batches",
    )
    w, x, upload = projection_setup(files[LOG].decode(), files["projection/t4.csv"])
    require(
        f"one recorded {w:.3f} s weight pack, {x:.3f} ms to pack all 16 queries and {upload:.2f} ms upload"
        in head,
        "T4 packing or upload",
    )


def check_highlights(doc: dict[str, str], p: dict[str, Panel]) -> None:
    # Check textual claims that use other contrasts or a different aggregation.
    def claim(section: str, *parts: str) -> None:
        for text in parts:
            found = re.search(
                r"(?<!\w)" + re.escape(text) + r"(?!\w)", plain(doc[section])
            )
            require(found is not None, f"{section} missing {text!r}")

    claim(
        "How to read the numbers",
        "divides baseline by candidate time within each block",
        "six medians on one core of a Ryzen 9 9950X",
        "three seeds in two link orders with 30 paired blocks each",
    )
    claim(
        NMS,
        "three images across main and alternate",
        "Five of the six paired detector intervals include one",
    )
    q = p["quotient-power/f32-2048-one-stock-vs-wide"]
    claim(
        COMPARE,
        "offset each input by one float and the output by three bytes",
        f"{sum(c.short_blocks for c in q)} of {blocks(q)} blocks an arm fell below the planned 0.5 ms",
        f"literal root gave {ratio(p['retime-root-literal/f32-2048-clt-stock-vs-opt'])}× and "
        f"its stream {ratio(p['retime-root-stream/f32-8388608-clt-stock-vs-opt'])}×",
    )
    split = p["quotient-decimal/f32-2048-decimal3-stock-vs-split"]
    require(
        all(median(c.ratios[:10]) < 1 < median(c.ratios[-10:]) for c in split),
        "quotient drift",
    )
    dual = p["retime-bfone-hot/4096-zen_dual-vs-zen_clean"]
    for session in (dual, p["bfone-hot/4096-zen_dual-vs-zen_clean"]):
        require(losses(session) == blocks(session), "BF16 hot losses")
    claim(
        FMA,
        f"lost every hot block to zen_dual ({ratio(dual)}×)",
        f"stream ratio against the earlier pass fell to {ratio(p['retime-bfone-stream/16777216-odd-vs-zen_clean'])}×",
    )
    for title, query in (
        (MEAN, "ordered/d0-stock-vs-optimized"),
        (STAGED, "staged-late/force-stock-vs-late"),
    ):
        claim(
            title,
            f"{sum(c.short_blocks for c in p[query])} blocks had an arm below 0.5 ms",
        )
    claim(STAGED, f"{ratio(p['retime-staged-late/hot-stock-vs-late'])}× against Clang")
    require(
        all(c.ratio < 1 for c in p["retime-staged-late/force-stock-vs-late"]),
        "repeat force losses",
    )
    shuffle = p["nvb/up-hot-c_stock8-vs-c_auto8"]
    claim(
        DOT,
        f"{ratio(p['nvqs/up-hot-g_raw-vs-g_grouped'])}× under GCC and "
        f"{ratio(p['nvqs/up-hot-c_raw-vs-c_grouped'])}× under Clang",
        f"{ratio(shuffle)}× against Clang ({span((c.baseline for c in shuffle), 1)} → "
        f"{span((c.candidate for c in shuffle), 1)} µs), {ratio(p['nvb/up-stream-c_stock8-vs-c_auto8'])}× "
        f"on streams and {ratio(p['nvb/up-hot-c_manual8-vs-c_auto8'])}× against handwritten intrinsics",
        f"{sum(c.short_arms for c in shuffle)} of {2 * blocks(shuffle)} arm times fell below 0.5 ms",
        f"last ten blocks gave {span(median(c.ratios[-10:]) for c in shuffle)}×",
    )
    claim(
        EXP,
        "12 configurations across Clang",
        f"16-lane binary32 expf took {span((c.candidate for c in p['xp/compact-mvec8-vs-mvec16']), 3)} ns per value",
    )


def check_ranking(doc: dict[str, str], p: dict[str, Panel]) -> None:
    # Bind each ratio to its stated denominator, regardless of rank.
    def both(key: str) -> str:
        return ratio(p[key] + p["retime-" + key])

    require(
        span((c.ratio for c in p["projection/16"]), 0) == "9",
        "batch-16 factor",
    )
    # The two linked studies have their own interval decisions and table
    # readers in study_tables.py. Keep those outcomes distinct from the
    # comparisons whose numeric ranges we reconstruct here.
    captions = {
        "ndimage-linked.md": "Beat stock and lost to the earlier patch on every main scene",
        "bf16-masked.md": "Beat every exact alternative only on the raw-word workload",
        COMPARE: (
            f"Against LLVM at 2,048 elements, literal {both('root-literal/f32-2048-clt-stock-vs-opt')}× "
            f"over two sessions and quotient {ratio(p['quotient-power/f32-2048-one-stock-vs-wide'])}×"
        ),
        FMA: "Packed pass loses to handwritten two-FMA code in both sessions",
        MEAN: f"{ratio(p['ordered/d0-tile8-vs-optimized'])}× over tiles on captured calls, parity with handwritten guard",
        DOT: f"{ratio(p['nvqd/up-hot-raw-vs-x86'])}× over first raw VNNI kernel on reused weights",
        STAGED: f"Hot pass {both('staged-late/hot-stock-vs-late')}× against Clang over two sessions",
        COLUMNS: f"Prefill {ratio(p['columns/prefill-rows-vs-guarded'])}× over own rows, decode near parity",
        DIRECT: (
            f"{ratio(p['dx16-core/hot-reduced-vs-unscaled'])}× at 16 lanes and "
            f"{ratio(p['dx8-core/hot-reduced-vs-unscaled'])}× at eight against reduced kernel"
        ),
        EXP: f"{ratio(p['xp/compact-wide8-vs-rn8x8'])}× over narrowed glibc, parity with alternative table",
        NMS: f"{ratio(p['nms-causes/image-sorted_forward_stock-vs-sorted_forward_fma'])}× for floor and guarded FMA with the same scan and sort shortcut",
        "byte-lookup.md": f"{ratio(p['nvb/up-hot-c_stock8-vs-c_auto8'])}× over Clang, parity with intrinsics",
        HEAD: "DP4A faster for one query, takes about nine times as long as integer cuBLAS for 16",
    }
    # A result on captured calls cannot be promoted to a model speedup.
    # Check the application column separately, with the correct pair of
    # implementations for each number. The index study has its own reader.
    impact = {
        "ndimage-linked.md": "Complete SSIM on both images and thresholding with labeling beat all stock builds",
        "bf16-masked.md": "Checked row dispatch, no model measured",
        COMPARE: f"Literal root falls to {ratio(p['retime-root-stream/f32-8388608-clt-stock-vs-opt'])}× on the repeated stream",
        MEAN: "Captured calls replayed outside the model",
        DOT: "Hot weights, no model invocation",
        COLUMNS: (
            "Loading and packing excluded. At fixed layout, fusion gives "
            f"{ratio(p['columns/prefill-separate-vs-guarded'])}× prefill and "
            f"{ratio(p['columns/decode-separate-vs-guarded'])}× decode"
        ),
        NMS: f"Detector ratio {span((c.ratio for c in p['detector/wheel-vs-sorted_forward_fma']), 5)}×",
        HEAD: (
            "Projection comparison only. A [different index study](index-search.md#what-the-saved-runs-tell-us) "
            "got 62/62 winners with 0/62 vectors enclosed"
        ),
    }
    table = [
        line.split("|")
        for line in doc["Ranked candidates"].splitlines()
        if line.startswith("|")
    ]
    require(
        len(table) == 2 + len(captions)
        and all(len(row) == 9 for row in table)
        and table[0][7].strip() == "Whole-call evidence"
        and [row[1].strip() for row in table[2:]]
        == [str(i + 1) for i in range(len(captions))],
        "candidate ranking table",
    )
    for section, expected in captions.items():
        link = (
            section
            if section.endswith(".md")
            else "#" + section.lower().replace(" ", "-")
        )
        rows = [row for row in table[2:] if f"]({link})" in row[2]]
        require(
            len(rows) == 1 and rows[0][5].strip() == expected,
            f"{section} ranking",
        )
        require(
            rows[0][7].strip() == impact.get(section, "No caller measured"),
            f"{section} whole-call evidence",
        )


def check(document: str, files: dict[str, bytes], panels: dict[str, Panel]) -> str:
    doc = sections(document)
    count, total = check_tables(doc, panels)
    check_device(doc, panels, files)
    check_highlights(doc, panels)
    check_ranking(doc, panels)
    return f"portfolio cpu_pairs={count} paired_blocks={total} archives={sum('/' not in n for n in files)} T4={len(TASKS)}"


if __name__ == "__main__":
    try:
        evidence = sources(ROOT)
        print(check(PAGE.read_text(), evidence, replay(evidence)))
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
