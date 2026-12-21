"""Direct reciprocal root on x86, see direct-x86-plan.md."""

import argparse
import ctypes as ct
from pathlib import Path

from direct_x86_reference import words
from paired_evidence import counters
from staged import SEEDS, run
from trial import Buffer, Session, digest

CASES = (
    ("hot", 4096, 0, "map"),
    ("wide", 4096, 1, "map"),
    ("stream", 16777216, 0, "map"),
    ("rare", 4096, 7, "map"),
    ("tiny", 4096, 6, "map"),
    ("chain16", 4096, 0, "depend"),
    ("normalization", 4096, 4, "normalize"),
    ("particles", 1024, 5, "force"),
)
ARMS = ("source", "serial", "parallel", "reduced", "unscaled", "wrapped", "older")
LIFT_ARMS = ("source", "serial", "unscaled", "wrapped", "converted", "subtracted")
LIFT_CASES = (
    ("hot", 4096, 0, "map"),
    ("rare", 4096, 7, "map"),
    ("eighth", 4096, 10, "map"),
    ("tiny", 4096, 6, "map"),
)


def lifts(case):
    yield "wrapped", "converted"
    yield "wrapped", "subtracted"
    yield "converted", "subtracted"
    for arm in ("wrapped", "converted", "subtracted"):
        yield "serial", arm
        if case == "hot":
            yield "unscaled", arm


def schedule(width, core):
    def pairs(case):
        if case in ("rare", "tiny"):
            yield "serial", "wrapped"
            yield "older", "wrapped"
            if width == 16:
                yield "wrapped", "unscaled"
            return
        yield "serial", "unscaled"
        if case != "stream":
            yield "parallel", "unscaled"
            yield "reduced", "unscaled"
        if case in ("hot", "wide", "normalization"):
            yield "source", "unscaled"
        if case == "hot":
            yield "unscaled", "wrapped"
            yield "older", "wrapped"
            if width == 16:
                yield "legacy", "wrapped"
            if core:
                yield "core", "serial"

    return pairs


def libraries(core):
    return {
        Path(f"build/dx{width}{'-core' if core else ''}{suffix}.so"): width
        for width in (16, 8)
        for suffix in ("", "-alt")
    }


def objects(core, widths, arms):
    yield Path("build/dx-check.so")
    for width in sorted(widths):
        names = ["timer", *arms]
        if width == 16:
            names.append("legacy")
        if core:
            names.extend(("core", "external"))
        for name in names:
            yield Path(f"build/dx{width}-{name}.o")


def addresses(library, arms):
    return [ct.cast(getattr(library, f"{arm}_map"), ct.c_void_p).value for arm in arms]


def validate(lib, cases):
    """Qualify each source output once, before starting the timed session."""
    checker = ct.CDLL(str(Path("build/dx-check.so").resolve())).checked
    checker.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t]
    checker.restype = ct.c_size_t
    truth = {}
    for seed in SEEDS:
        for name, n, variant, op in cases:
            count = n * {"normalize": 3, "force": 4}.get(op, 1)
            size = {"depend": 16, "force": 3 * n}.get(op, count)
            x = Buffer(4 * count)
            y = Buffer(4 * size)
            lib.inputs.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint, ct.c_int]
            lib.inputs.restype = None
            lib.inputs(x.ptr, count, seed, variant)
            identity = digest(x.view)
            source = getattr(lib, f"source_{op}")
            source.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t]
            source.restype = None
            y.clear(0xAA)
            source(x.ptr, y.ptr, n)
            if identity != digest(x.view):
                raise ValueError("reference changed its input")
            truth[name, seed] = identity, digest(y.view)
            if name == "stream":
                if checker(x.ptr, y.ptr, n) != n:
                    raise ValueError("streaming reference")
                y.view[-4] ^= 1
                if checker(x.ptr, y.ptr, n) != n - 1:
                    raise ValueError("missed one-ulp corruption of final stream word")
            elif words(x.view.cast("f"), n, op) != y.view:
                raise ValueError(f"integer replay failed {name}/{seed}")
    print("Integer outputs checked for every workload and seed")
    return truth


def check_results(runs, paths, cases, pairs, truth):
    expected = {
        f"{path.stem}-{name}-{a}-vs-{b}-s{seed}": truth[name, seed]
        for path in paths
        for seed in SEEDS
        for name, *_ in cases
        for a, b in pairs[path](name)
    }
    actual = {k: (v["input_sha256"], v["output_sha256"]) for k, v in runs.items()}
    if actual != expected:
        raise ValueError("timed fixtures differ from integer replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--check", action="store_true")
    parser.add_argument("--cpu", type=int)
    study = parser.add_mutually_exclusive_group()
    study.add_argument("--core", action="store_true")
    study.add_argument("--lifts", action="store_true")
    parser.add_argument("--layout", help="library stem to time on the 32-thread host")
    args = parser.parse_args()
    if args.lifts:
        paths = {Path(f"build/dx-lifts{s}.so"): 8 for s in ("", "-alt")}
        arms, cases = LIFT_ARMS, LIFT_CASES
    else:
        paths = libraries(args.core)
        arms, cases = ARMS, CASES
    if args.out:
        if args.cpu != 14:
            parser.error("the retained host protocol requires --cpu 14")
        paths = {p: w for p, w in paths.items() if p.stem == args.layout}
        if len(paths) != 1:
            parser.error("supply one --layout matching a library stem")
    elif args.layout or args.cpu is not None:
        parser.error("--check exercises every layout without a CPU pin")
    loaded = {p: ct.CDLL(str(p.resolve())) for p in paths}
    for path, lib in loaded.items():
        order = addresses(lib, arms)
        if len(set(order)) != len(arms) or order != sorted(
            order, reverse=path.stem.endswith("-alt")
        ):
            raise ValueError(f"unexpected map symbol order in {path}")

    truth = validate(next(iter(loaded.values())), cases)
    pairs = {
        p: lifts if args.lifts else schedule(w, args.core) for p, w in paths.items()
    }
    session = Session(args.out, args.cpu, paths, False) if args.out else None
    if session:
        session.metadata["artifacts"] = {
            p.name: digest(p.read_bytes())
            for p in objects(args.core, set(paths.values()), arms)
        }
    for path, lib in loaded.items():
        for seed in SEEDS:
            for case in cases:
                run(session, lib, path.stem, seed, case, pairs[path], "source")
        if not session:
            print(f"{path} all results agree with scalar source")
    if session:
        check_results(session.metadata["runs"], paths, cases, pairs, truth)
        session.finish(verify=counters)


if __name__ == "__main__":
    main()
