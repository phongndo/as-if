"""BF16 FMA: early, late and interleaved lowering. See bfone-plan.md."""

import argparse
import ctypes as ct
import hashlib
import json
from pathlib import Path

from linked import mapped
from record import load, require
from trial import Buffer, Session, digest

LAYOUTS = ("main", "alt")
BUILDS = {layout: Path(f"build/bench-bfone-{layout}.so") for layout in LAYOUTS}
SEEDS = (11, 29, 47)
HOT = 4096
# Each suite: C generator mode and lengths. Reproduce the BF16 datasets
# of the first Odd experiment, then vary the fraction of midpoint blocks.
SUITES = {
    "hot": (0, (HOT,)),
    "v3": (0, (HOT,)),
    "legal": (0, (HOT,)),
    "mixed": (1, (HOT,)),
    "tiny": (2, (HOT,)),
    "spread": (3, (HOT,)),
    "ties": (4, (HOT,)),
    "none": (5, (HOT,)),
    "branch": (6, (65536,)),
    "size": (0, (3, 17, 33, 257, 65539)),
    "stream": (0, (16777216,)),
}


def against(opt, *bases):
    return tuple((base, opt) for base in bases)


PRIMARY = ("odd", "zen_clean")
ZEN = (
    *against(
        "zen_clean",
        "odd",
        "bfone",
        "zen_late",
        "zen_opt",
        "zen_two",
        "pair",
        "integer",
        "screen",
        "zen_dual",
        "zen_pack",
        "zen_test",
    ),
    ("zen_late", "zen_opt"),
    ("zen_pack", "zen_test"),
    ("pair", "zen_dual"),
    ("odd", "bfone"),
    ("zen_dual", "zen_pack"),
)
V3 = (
    *against("v3_clean", "v3_late", "v3_opt", "v3_vec", "v3_two", "v3_pack", "v3_test"),
    ("v3_late", "v3_opt"),
    ("v3_vec", "v3_opt"),
    ("v3_pack", "v3_test"),
    ("v3_two", "v3_opt"),
    ("v3_clean", "zen_clean"),
)
LEGAL = (
    ("v3_stock", "v3_opt"),
    ("v3_force", "v3_vec"),
    ("v3_words", "v3_clean"),
    ("zen_stock", "zen_opt"),
    ("zen_stock", "zen_clean"),
    ("zen_words", "zen_clean"),
    ("single", "zen_clean"),
    ("single", "zen_test"),
)
STRESS = (
    PRIMARY,
    ("pair", "zen_clean"),
    ("zen_dual", "zen_clean"),
    ("zen_opt", "zen_clean"),
    ("v3_opt", "v3_clean"),
    ("zen_pack", "zen_test"),
    ("v3_pack", "v3_test"),
    ("zen_clean", "zen_test"),
    ("v3_clean", "v3_test"),
    ("screen", "zen_test"),
)
SIZES = (
    PRIMARY,
    ("pair", "zen_clean"),
    ("zen_late", "zen_clean"),
    ("zen_pack", "zen_clean"),
    ("v3_late", "v3_opt"),
    ("v3_opt", "v3_clean"),
    ("v3_pack", "v3_clean"),
)
STREAM = (
    PRIMARY,
    ("pair", "zen_clean"),
    ("zen_test", "zen_clean"),
    ("v3_opt", "v3_clean"),
)
PAIRS = {
    "hot": ZEN,
    "v3": V3,
    "legal": LEGAL,
    "size": SIZES,
    "stream": STREAM,
    **{s: STRESS for s in ("mixed", "tiny", "spread", "ties", "none", "branch")},
}
DATA = "84b22d0e54efb855d80181d76a058bf6091d10e20f6681e6c2b9cf1116525dc8"
SCHEDULE = "8bd829135e7797771add2f7c3e6d88eed1283b2b981748a4d95485b2d5d2714f"


def symbol(arm):
    return ("opt" if arm == "odd" else arm) + "_bfloat_fma"


def bind():
    names = {symbol(arm) for pairs in PAIRS.values() for pair in pairs for arm in pair}
    require(len(names) == 25, "unexpected implementation count")
    names.update(("measure", "inputs", "bfone_inputs", "bfone_measure"))
    images, libs = {}, {}
    for label, path in BUILDS.items():
        lib = libs[label] = ct.CDLL(str(path.resolve()))
        lib.bfone_inputs.argtypes = [ct.c_void_p] * 4 + [
            ct.c_size_t,
            ct.c_uint,
            ct.c_uint,
            ct.POINTER(ct.c_uint64),
        ]
        lib.bfone_inputs.restype = None
        lib.bfone_measure.argtypes = [ct.c_void_p] * 5 + [ct.c_size_t] * 2
        lib.bfone_measure.restype = ct.c_uint64
        images[label] = mapped(path, lib, names, ("__truncsfbf2",))
    main, alt = (images[k]["symbols"] for k in LAYOUTS)
    require(
        all(main[k][1] == alt[k][1] and main[k][0] != alt[k][0] for k in names),
        "link order failed to move all symbols or changed their lengths",
    )
    return images, libs


def artifacts():
    files = [
        "AsIf.so",
        "odd-stock.ll",
        "odd-opt.ll",
        "odd-opt.o",
        "odd-controls.o",
        "bfone.o",
        "bfone-before.ll",
        "bfone-opt.ll",
        "bfone-clock.o",
        "bfone-samples.o",
    ]
    for target in ("v3", "zen"):
        stem = f"bfone-{target}-"
        files.extend(stem + s + ".ll" for s in ("front", "init", "pass"))
        files.extend(stem + s + ".o" for s in ("packed", "two"))
        rows = ["stock", "late", "opt", "words", "clean"]
        if target == "v3":
            rows.extend(("force", "vec"))
        files.extend(stem + s + "." + ext for s in rows for ext in ("ll", "o"))
    return {name: digest((Path("build") / name).read_bytes()) for name in files}


def checksum(data):
    return digest(json.dumps(data, sort_keys=True).encode())


def schedule():
    return checksum({s: (SUITES[s], PAIRS[s]) for s in SUITES})


def label(mode, n, seed):
    return f"mode{mode}-{n}-s{seed}"


def run(session, lib, layout, suite, seed, n, data):
    mode = SUITES[suite][0]
    a, b, c, expected, dst = (
        Buffer(n * 2, 2 if suite == "size" else 0) for _ in range(5)
    )
    counts = (ct.c_uint64 * 6)()
    lib.bfone_inputs(a.ptr, b.ptr, c.ptr, expected.ptr, n, seed, mode, counts)

    def identity():
        h = hashlib.sha256(a.view)
        h.update(b.view)
        h.update(c.view)
        return h.hexdigest()

    source = identity()
    key = label(mode, n, seed)
    entry = [source, digest(expected.view), list(counts)]
    require(
        data.setdefault(key, entry) == entry, f"inputs, oracle or counts changed: {key}"
    )
    if mode in (0, 5):
        require(counts[1] == counts[2] == 0, "inexact control data")
    if mode in (1, 3, 4, 6):
        require(counts[1] > 0, "missing double-rounding witness")
    if mode == 2:
        require(counts[2] > 0, "missing flush witness")
    pairs = PAIRS[suite]
    funcs = {k: getattr(lib, symbol(k)) for pair in pairs for k in pair}

    def measure(name, reps):
        return lib.bfone_measure(funcs[name], a.ptr, b.ptr, c.ptr, dst.ptr, n, reps)

    if session:
        for baseline, candidate in pairs:
            session.pair(
                layout,
                seed,
                f"{suite}-{n}",
                source,
                expected.view,
                dst,
                baseline,
                candidate,
                measure,
                units=n,
            )
    else:
        for arm in funcs:
            dst.clear(0xA5)
            measure(arm, 1)
            require(
                dst.view == expected.view, f"{layout} {suite} {arm} {key}: wrong output"
            )
    require(
        identity() == source and digest(expected.view) == entry[1],
        f"input changed: {key}",
    )


def historical(data):
    root = Path(__file__).with_name("evidence")
    matches = 0
    for suite in ("hot", "mixed", "tiny", "size", "stream"):
        m = json.loads(load(root / f"odd-{suite}.tar.gz")["manifest.json"])
        mode, lengths = SUITES[suite]
        for n in lengths:
            if n == 33:
                continue
            for seed in SEEDS:
                old = m["runs"][f"bench-odd-{suite}-bfloat-{n}-pair-vs-opt-s{seed}"]
                require(
                    [old["input_sha256"], old["output_sha256"]]
                    == data[label(mode, n, seed)][:2],
                    f"earlier Odd data changed: {suite} {n} {seed}",
                )
                matches += 1
    return matches


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--suite", choices=SUITES)
    group.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    args = p.parse_args()
    if args.suite and (args.cpu is None or args.out is None):
        p.error("use --out and --cpu")
    require(schedule() == SCHEDULE, "unexpected comparisons")
    images, libs = bind()
    objects = artifacts()
    data, session = {}, None
    if args.suite:
        session = Session(args.out, args.cpu, BUILDS.values(), False)
        session.metadata.update(
            suite=args.suite,
            clock="CLOCK_MONOTONIC_RAW",
            artifacts=objects,
            images=images,
            data=data,
            schedule=SCHEDULE,
        )
    for suite in SUITES if args.check else [args.suite]:
        for layout, lib in libs.items():
            for seed in SEEDS:
                for n in SUITES[suite][1]:
                    run(session, lib, layout, suite, seed, n, data)
        if args.check:
            print(
                f"bfone: {suite} passed on both layouts and all three seeds", flush=True
            )
    require(images == bind()[0] and artifacts() == objects, "binary changed")
    if session:
        session.finish()
    else:
        require(checksum(data) == DATA, "unexpected inputs or results")
        print(
            f"bfone: {historical(data)} earlier hash pairs matched, {len(data)} datasets"
        )
        print(
            "data",
            checksum(data),
            "images",
            checksum(images),
            "artifacts",
            checksum(objects),
        )


if __name__ == "__main__":
    main()
