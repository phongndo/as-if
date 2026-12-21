"""Check matched-order comparison coverage, exclusions, streams and statistics.

Historical evidence remains bound to the recorded source. --current checks
the local source files of one study, --current-kernels compares the
kernel headers alone, and --full regenerates the input and oracle digests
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


@dataclass(frozen=True)
class Plan:
    name: str
    archive: str
    libraries: str
    driver = "benchmarks/nv_q8.py"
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


class Direct(Plan):
    driver = "benchmarks/nv_q8_direct.py"
    revision = "63c7449878f3d93bddc2d99e2298a84895a2a5fd"
    artifacts = "0573603620ebfa3d97b9f03607a44bf0d87bb2758ec07dec5435d208318513c5"


DIRECT = (
    Direct(
        "nvqd",
        "3b9aa09f9f117ea0c93801bb1bcd68895de7e5e4381d3c864de3c0ea41d5cbc8",
        "7607a77c40a5a517cada5df08a99cd53dad23d8e461db29b8519a33c75800e18",
    ),
    Direct(
        "nvqd-alt",
        "10ccb641aa7fc6d4dd96c64b19c572bbf30d5f8f4d25555e1cbedcbaa4181a8c",
        "f46def53ce9991e3d4b823faf5d5538214b6849488d5be1772e4d6aecbe77246",
    ),
)


class Merge(Plan):
    driver = "benchmarks/pin_merge.py"
    revision = "dbc8ba51832bb3f1b7fefff48502a95fbebd64e1"
    artifacts = "a3b069035010920a597ec93b9f3e951c1b980d61681296e42715f433f120eab3"


MERGE = (
    Merge(
        "nvpm",
        "b7a39fba22ed388ecb18e7feecde8215fc034269cce7ada0625b68243f497565",
        "b4a3695917be7ca63ad4377150153d6083d197c29bad3c21c417f6fb6062efc4",
    ),
    Merge(
        "nvpm-alt",
        "91b2e55f9f4f2e12e268eeb7854cc7a0ce9708f089fbe1150fba831c7099a3eb",
        "84b45d221b77897c67a43c1c12382eb2ff439938044034b26d1041e7563cc221",
    ),
)


class Edge(Plan):
    driver = "benchmarks/pin_edges.py"
    revision = "0def5bfa00786bc7cbe0f06a2189c47d6de56c0e"
    artifacts = "98222db1713d782aeb9e19ffc3d4f5b146467abc529bdb66ce554971e4049acb"


EDGES = (
    Edge(
        "nvpe",
        "ea7303212d0e5cce4ebc0bb2627e0ff6ff8040a300df4601eead03f216d8acbb",
        "29796878d955c7039dedd02a77ffdfe7623ad94dce64307d1c983e22cba994f9",
    ),
    Edge(
        "nvpe-alt",
        "f4d648219ff4303b005acad77bdb82034e6c529ecee2ca4c94517e91afa42145",
        "554ff1f66a37efe24647f4a65477fa5f57c54f8de46ef37fe737947af0e60349",
    ),
)


class Scale(Plan):
    driver = "benchmarks/nv_q8_scale.py"
    revision = "881e7a3e3848ffaf9e85881a13dab46dcbf4c7fe"
    artifacts = "459ecac4ed02ad6f6a491bd7c39690ecf9825c77dcc256db461038778af32dce"


SCALE = (
    Scale(
        "nvqs",
        "01fe02a415d5eb2ce247c1a4574dfdff2c5a987935a440a5bae18bff18e1c402",
        "830712a2417f67e1cfc2c7ed654357a27b75a0d70a4d372fc16f6bd7ece72478",
    ),
    Scale(
        "nvqs-alt",
        "4bcf26c17d63fc7574992b6d0afd7a42ca557c23364368bdbcbe1c849ef3bbf7",
        "2767bc46d08ec6b9ba5ec282c453281e13c49b9cb78f7fe6177db9127e5629ad",
    ),
)


class Byte(Plan):
    driver = "benchmarks/nv_byte.py"
    revision = "0a7d70dcb055d3110d15388f691b9a9f0752be2c"
    artifacts = "e5b1c60ce2578400ffe090dda7b2d3ee604fab680d78804b3b2c184b58587cb2"


BYTE = (
    Byte(
        "nvb",
        "c9844cdfb875d2246dfdce33c6c78d775bc151809bd8fb1bad578c693da1a663",
        "04559bc8b740f81622d4dd23bbcebd3bb5ed69a4da693d4c314ba3908ebe8d73",
    ),
    Byte(
        "nvb-alt",
        "af0346c0e81b1af17e243e534383109f07775ec4919330b150ad3c5dec38192c",
        "10561c9b58135e3acaf33ecae8e2af8cfddba5fdf937470734eab86b58ac4d90",
    ),
)


def byte_schedule(layout):
    for seed in (11, 29, 47):
        for projection in ("up", "down"):
            for case, copies in (("hot", 1), ("stream", 64)):
                for width, order in ((8, "amd"), (4, "apple")):
                    pairs = ["c_stock#-vs-c_auto#", "g_stock#-vs-g_manual#"]
                    if copies == 1:
                        pairs += ["c_manual#-vs-c_auto#", "g_manual#-vs-c_auto#"]
                    for template in pairs:
                        pair = template.replace("#", str(width))
                        yield (
                            f"{layout}-{projection}-{case}-{pair}-s{seed}",
                            ((projection, order), copies, seed),
                        )


def hint_schedule(layout):
    pairs = (
        "g_grouped-vs-g_stream",
        "g_single-vs-g_stream",
        "g_interleave-vs-g_stream",
        "ggml-vs-g_stream",
        "g_nop-vs-g_stream",
        "g_here-vs-g_stream",
        "g_auto-vs-g_stream",
        "c_grouped-vs-c_stream",
        "g_stream-vs-g_three",
        "g_stream-vs-g_cover",
        "g_stream-vs-c_auto8",
    )
    sparse = ("g_first-vs-g_stream",) + tuple(
        f"g_d{d}-vs-g_stream" for d in (0, 16, 32, 48, 80, 96, 112, 127)
    )
    for seed in (11, 29, 47):
        for projection in ("up", "down"):
            for case, copies in (("hot", 1), ("stream", 64)):
                tests = pairs + sparse if (projection, copies) == ("up", 64) else pairs
                for pair in tests:
                    yield (
                        f"{layout}-{projection}-{case}-{pair}-s{seed}",
                        ((projection, "amd"), copies, seed),
                    )


def scale_schedule(plan):
    # Reconstruct the preregistered comparisons independently of the driver.
    pairs = (
        "g_raw-vs-g_grouped",
        "c_raw-vs-c_grouped",
        "ggml-vs-g_grouped",
        "g_plain-vs-g_interleave",
        "merge-vs-c_interleave",
        "ggml-vs-g_interleave",
    )
    hot = tuple(
        f"{cc}_{old}-vs-{cc}_{new}"
        for old, new in (
            ("scaled", "grouped"),
            ("split", "interleave"),
            ("split", "late"),
        )
        for cc in ("g", "c")
    )
    for seed in (11, 29, 47):
        for projection in ("up", "down"):
            for case, copies, tests in (("hot", 1, pairs + hot), ("stream", 64, pairs)):
                for pair in tests:
                    yield (
                        f"{plan.name}-{projection}-{case}-{pair}-s{seed}",
                        ((projection, "amd"), copies, seed),
                    )


def edge_schedule(plan):
    for seed in (11, 29, 47):
        for width in (64, 128, 256, 512, 1024, 2304):
            for arm in ("first2", "second2", "merge", "factor3", "zero13"):
                yield (
                    f"{plan.name}-{width}-hot-row-vs-{arm}-s{seed}",
                    (width, 1, seed),
                )


def direct_schedule(plan):
    pairs = (
        ("row-vs-merge", "ggml-vs-merge")
        if isinstance(plan, Merge)
        else ("ggml-vs-raw", "ggml-vs-row", "raw-vs-x86")
    )
    for seed in (11, 29, 47):
        for projection in ("up", "down"):
            for copies, case in ((1, "hot"), (64, "stream")):
                for pair in pairs:
                    yield (
                        f"{plan.name}-{projection}-{case}-{pair}-s{seed}",
                        ((projection, "amd"), copies, seed),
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


def regenerate(truth):
    result = {}
    for (seed, proj), (w, q, answers) in truth.items():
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


def edge_pins():
    raw = PINS.with_name("pin-edges-reference.json").read_bytes()
    require(
        digest(raw)
        == "d065fa4eb3ce86c9318143c7e9722bc8d47d6a970db0cc7145563c768dd63e1a",
        "prefix reference digest",
    )
    ids = json.loads(raw, object_pairs_hook=record.unique_fields)
    original = pins()
    for seed in (11, 29, 47):
        w, _, b = original[f"{seed}-up-1"]
        require(ids[f"{seed}-2304"] == [w, b], "full width binding")
    return ids


def study(plan, files):
    if isinstance(plan, Edge):
        cases, ids = edge_schedule, edge_pins()
    elif isinstance(plan, Byte):
        cases, ids = lambda p: byte_schedule(p.name), pins()
    elif isinstance(plan, Scale):
        cases, ids = scale_schedule, pins()
    elif isinstance(plan, (Direct, Merge)):
        cases, ids = direct_schedule, pins()
    else:
        cases, ids = schedule, pins()

    def hashes(n, seed, case):
        if isinstance(plan, Edge):
            require(n == 1, "one hot matrix")
            return ids[f"{seed}-{case}"]
        projection, contract = case
        s, a, b = ids[f"{seed}-{projection}-{n}"]
        return s, a if contract == "apple" else b

    results = paired_evidence.study(
        plan,
        files,
        plan.driver,
        cases,
        hashes,
        observed_cpus=[f"cpu{i}" for i in range(32)],
        **({"gcc": "gcc (GCC) 16.2.0"} if isinstance(plan, (Scale, Byte)) else {}),
    )
    record.validate(files)
    return results


def current(files, kernels_only=False):
    source = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)[
        "artifacts"
    ]
    for path, sha in source.items():
        sources = (
            path.startswith(("tests/", "benchmarks/", "llvm/")) or path == "Makefile"
        )
        if path.startswith("kernels/") or (sources and not kernels_only):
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


def scale_exclusion():
    path = ROOT / "nvqs.rejected1.tar.gz"
    require(
        digest(path.read_bytes())
        == "c28f9f388d122f589a193fa250ecc3867fbdaf7c87a5196e22233dca7493ff7f",
        "excluded scale run",
    )
    m = json.loads(
        record.load(path)["manifest.json"], object_pairs_hook=record.unique_fields
    )
    require(
        m["status"] == "excluded"
        and m["reason"] == "invalid CPU ticks"
        and m["cpu_ticks_total_busy"]["cpu4"][0] == 4767
        and m["activity"]["elapsed_ns"] == 47_752_885_616,
        "scale counter observation",
    )
    try:
        paired_evidence.counters(m)
    except ValueError as e:
        require(str(e) == m["reason"], "different scale rejection")
        return
    raise ValueError("invalid tick count accepted")


def rejected_window(m):
    # trial.Session._window aborts before utc_end is available.
    last = m["windows"][-1]
    require(
        m["status"] == "excluded"
        and m["reason"] == f"measuring thread contention in window: {last}"
        and last["wait_ns"] * 100 > last["elapsed_ns"],
        "missing window contention",
    )
    try:
        record.host({**m, "status": "complete"})
    except ValueError as e:
        require(str(e) == "rejected target CPU contention", "different CPU rejection")
        return
    raise ValueError("contended window accepted")


def rejected_ticks(m):
    require(
        m["status"] == "excluded" and m["reason"] == "invalid CPU ticks",
        "missing tick rejection",
    )
    try:
        paired_evidence.counters(m)
    except ValueError as e:
        require(str(e) == m["reason"], "different tick rejection")
        return
    raise ValueError("invalid tick count accepted")


def byte_exclusions():
    # No accepted stream session at this revision. Check the reason
    # and the original comparison list without using excluded estimates.
    attempts = (
        (
            "nvb-alt.rejected1",
            "b54a7973644b2f5318177e6238c3e3599101acc24e347910727220a9bfc73593",
            rejected_window,
        ),
        (
            "nvh.rejected1",
            "a061b0fca991c2404e8ef8b5bbb9fe00e1e450e3e52c9e0322243e09e9a64689",
            rejected_ticks,
        ),
        (
            "nvh.rejected2",
            "837e15a8c4bc7f94b506e3f5eab5620aaebf86ab305dd44004820a8fff41520e",
            rejected_ticks,
        ),
        (
            "nvh-alt.rejected1",
            "03ea6754ace56652d23d7f0a22f4f558cf3e9d6636c5b9b5c6407d53ef302ccb",
            rejected_ticks,
        ),
    )
    for name, expected, replay in attempts:
        path = ROOT / f"{name}.tar.gz"
        require(digest(path.read_bytes()) == expected, "excluded run archive")
        files = record.load(path)
        m = json.loads(files["manifest.json"], object_pairs_hook=record.unique_fields)
        layout = name.split(".")[0]
        cases = byte_schedule if layout.startswith("nvb") else hint_schedule
        require(
            m["revision"] == Byte.revision
            and list(m["runs"]) == [k for k, _ in cases(layout)]
            and set(files) == {"manifest.json", *(f"{key}.csv" for key in m["runs"])},
            "excluded comparison list",
        )
        replay(m)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--study", choices=("packed", "direct", "merge", "edges", "scale", "byte")
    )
    match = parser.add_mutually_exclusive_group()
    match.add_argument("--current", action="store_true")
    match.add_argument("--current-kernels", action="store_true")
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--full", type=Path, metavar="FIXTURE_DIRECTORY")
    a = parser.parse_args()
    if a.current and not a.study:
        parser.error("--current requires --study since the harnesses differ")
    if a.study in (None, "packed"):
        exclusion()
    if a.study in (None, "scale"):
        scale_exclusion()
    if a.study in (None, "byte"):
        byte_exclusions()
    if a.full:
        from nv_q8 import fixtures

        truth = fixtures(a.full)
        require(regenerate(truth) == pins(), "regenerated inputs, orders and streams")
        if a.study in (None, "edges"):
            import pin_edges

            require(
                pin_edges.hashes(pin_edges.prefixes(truth)) == edge_pins(),
                "regenerated prefixes",
            )
    plans = {
        "direct": DIRECT,
        "packed": PLANS,
        "merge": MERGE,
        "edges": EDGES,
        "scale": SCALE,
        "byte": BYTE,
        None: PLANS + DIRECT + MERGE + EDGES + SCALE + BYTE,
    }
    for plan in plans[a.study]:
        path = ROOT / f"{plan.name}.tar.gz"
        require(digest(path.read_bytes()) == plan.archive, "timing archive digest")
        files = record.load(path)
        runs, losses = study(plan, files)
        if a.current or a.current_kernels:
            current(files, a.current_kernels)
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
        "NVFP4 paired timings verified",
        a.study or "packed, direct, merge, edges, scale and byte",
    )


if __name__ == "__main__":
    main()
