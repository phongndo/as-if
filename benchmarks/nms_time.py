"""Time complete registered CPU NMS calls, including setup, order and result copy."""

import argparse
import hashlib
import itertools
import random
import struct
from pathlib import Path

from nms import (
    CAPTURE,
    IMAGES,
    LAYOUTS,
    ORIGINAL,
    STOCK,
    Batch,
    captured,
    captures,
    load,
    operator,
)
from nms_check import expected_order, expected_rule, request
from trial import Session, command, digest

TORCH = Path(".local/torch-2.16.0+cpu/torch/lib/libtorch_cpu.so")
VISION = Path(".local/torchvision-0.29.2+cpu/torchvision/_C_stable.so")
TORCH_HASH = "a5c589a3f16b1784c8b340f1a94b1568da1342c88cf0badf94a07356c1f016e0"
VISION_HASH = "a81e500043addc46ea7759a92bb42b9a0a78aec3fd28dc782ee9075290265c81"
BUILDS = [Path(f"build/nms-{layout}.so") for layout in LAYOUTS]
TRACE = Path("build/nms-trace.so")
OBJECTS = [
    Path(f"build/nms-{obj}.o")
    for obj in ("kernel", "scan", "operator-main", "operator-alt", "driver")
]
PRIMARY = "sorted_forward_fma"
REVERSE = "sorted_reverse_fma"


def variants(kind, *suffixes):
    return [(f"{kind}_{a}", f"{kind}_{b}") for a, b in itertools.pairwise(suffixes)]


REAL = (("stock", PRIMARY), ("stock", REVERSE), (REVERSE, PRIMARY))
CAUSES = (
    ("stock", "scalar_stock"),
    *variants("scalar", "stock", "floor", "fma"),
    ("stock", "forward_stock"),
    *variants("forward", "stock", "floor", "fma"),
    ("forward_fma", PRIMARY),
    ("sorted_forward_stock", PRIMARY),
    ("stock", "reverse_stock"),
    *variants("reverse", "stock", "floor", "fma"),
    ("reverse_fma", REVERSE),
    ("sorted_reverse_stock", REVERSE),
)
HEAD = (
    ("stock", "forward_fma"),
    ("stock", "reverse_fma"),
    *variants("scalar", "stock", "floor", "twice", "fma"),
    *variants("forward", "stock", "floor", "twice", "fma"),
    *variants("reverse", "stock", "floor", "twice", "fma"),
)
STRESS = (("stock", PRIMARY), ("stock", REVERSE))
SUITES = {
    "real": {"image": REAL},
    "causes": {"image": CAUSES},
    "proposals": {
        "rpn": (
            *variants("sorted_forward", "stock", "floor", "fma"),
            *variants("sorted_reverse", "stock", "floor", "fma"),
        )
    },
    "head": {"head": HEAD},
    "stress": {
        label: STRESS for label in ("identical", "apart", "short", "fallback", "stride")
    },
}


def runtime(detector=False):
    files = {TORCH: TORCH_HASH}
    if detector:
        files[VISION] = VISION_HASH
    for path, expected in files.items():
        with path.open("rb") as file:
            if hashlib.file_digest(file, "sha256").hexdigest() != expected:
                raise ValueError(f"runtime mismatch: {path}")
    return {str(k): v for k, v in files.items()}


def sizes():
    return {
        str(p): int(
            next(
                line.split()[1]
                for line in command("llvm-size", "-A", str(p)).splitlines()
                if line.startswith(".text ")
            )
        )
        for p in OBJECTS
    }


def inputs(label, seed):
    image = IMAGES[seed]
    if label in ("image", "stride", "rpn", "head"):
        calls, expected = captured(image, label == "stride")
        if [r.threshold for r in calls] != [0.7] * 5 + [0.5]:
            raise ValueError("capture changed")
        if label in ("image", "stride"):
            return calls, expected
        head_bytes = 8 * (1 + captures()[image]["calls"][-1][2])
        if label == "rpn":
            return calls[:-1], expected[:-head_bytes]
        return calls[-1:], expected[-head_bytes:]
    r = random.Random(seed)
    n = {"identical": 1000, "apart": 1000, "short": 17, "fallback": 257}[label]
    gap = 0 if label == "identical" else 2
    boxes = [(gap * j, 0, gap * j + 1, 1) for j in range(n)]
    scores = list(range(n))
    r.shuffle(scores)
    if label == "fallback":
        # The zero-area box is last in score order. All pairs have zero overlap.
        boxes[scores.index(0)] = (0, 0, 0, 1)
    req = request(boxes, 0.7, scores)
    ids = sorted(range(n), key=lambda i: -scores[i])
    if label == "identical":
        ids = ids[:1]
    return [req], struct.pack(f"<{1 + len(ids)}q", len(ids), *ids)


def verify_trace(trace, calls, expected, names):
    offset = 0
    result = []
    for r in calls:
        (length,) = struct.unpack_from("<q", expected, offset)
        end = offset + 8 * (length + 1)
        paths = {}
        with Batch(trace, [r]) as batch:
            for name in sorted(names - {"stock"}):
                batch.check(operator("trace", name), expected[offset:end])
                actual = [trace.nms_path(), trace.nms_order()]
                if actual != [expected_rule(r, name), expected_order(r, name)]:
                    raise ValueError(f"{name} dispatch: {actual}")
                paths[name] = actual
        result.append(
            {"n": len(r), "kept": length, "threshold": r.threshold, "paths": paths}
        )
        offset = end
    if offset != len(expected):
        raise ValueError("wrong reference length")
    return result


def run(session, suite, trace, libraries):
    for label, comparisons in SUITES[suite].items():
        methods = {x for pair in comparisons for x in pair}
        for seed in IMAGES:
            calls, expected = inputs(label, seed)
            src = digest(b"".join(r.serialize() for r in calls))
            trace_info = verify_trace(trace, calls, expected, methods)
            if session:
                session.metadata["dispatch"][f"{label}-s{seed}"] = trace_info
            for layout, lib in libraries.items():
                with Batch(lib, calls) as batch:
                    for name in sorted(methods | {"stock"}):
                        batch.check(operator(layout, name), expected)
                    if session:
                        padded = expected.ljust(batch.capacity * 8, b"\xff")

                        def measure(name, reps, layout=layout):
                            return batch.measure(operator(layout, name), reps)

                        for baseline, candidate in comparisons:
                            session.pair(
                                layout,
                                seed,
                                label,
                                src,
                                padded,
                                batch.dst,
                                baseline,
                                candidate,
                                measure,
                                units=1,
                            )
                    batch.check(STOCK, expected)
    if not session:
        print(f"nms: {suite}, both layouts, trace and all three seeds passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--suite", choices=SUITES)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    if args.suite and (args.cpu is None or not args.out):
        parser.error("timing requires --cpu and --out")
    runtimes, text = runtime(), sizes()
    original = load(ORIGINAL)
    trace = load(TRACE)
    libraries = {key: load(path) for key, path in zip(LAYOUTS, BUILDS)}
    session = None
    if args.suite:
        session = Session(
            args.out, args.cpu, [ORIGINAL, *BUILDS, TRACE, *OBJECTS], False
        )
        session.metadata.update(
            suite=args.suite,
            capture=CAPTURE,
            dispatch={},
            runtime=runtimes,
            text_bytes=text,
            clock="CLOCK_MONOTONIC_RAW",
        )
    for suite in SUITES if args.check else [args.suite]:
        run(session, suite, trace, libraries)
    if session:
        session.finish()
    del original


if __name__ == "__main__":
    main()
