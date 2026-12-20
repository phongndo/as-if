"""Paired end-to-end inference with separate row-order and stock-order baselines."""

import argparse
from pathlib import Path

from llama import BIN, MODEL, WEIGHTS, driver
from matrix import serial_logits
from trial import Buffer, Session, digest

MODES = {
    "stock": 0,
    "rows": 2,
    "tile": 5,
    "plain": 6,
    "direct": 7,
    "packed4": 8,
    "plain4": 9,
    "serial": "S",
}
# Retain the mode map and suites in the original study's manifests.
CHECK_MODES = {**MODES, "narrow": "A"}
# Baseline, candidate, prefill length, single-token steps.
SUITES = {
    "repro": ("rows", "tile", 64, 0),
    "direct": ("direct", "tile", 64, 0),
    "trees": ("plain", "tile", 64, 0),
    "odd": ("rows", "tile", 41, 0),
    "decode": ("rows", "tile", 16, 4),
    "stock": ("stock", "packed4", 64, 0),
    "batch": ("plain4", "packed4", 64, 0),
    "serial": ("serial", "tile", 64, 0),
}


def reference(prompt, steps, seed, full, batch):
    if full:
        with driver("smol-all", prompt, steps, seed, all_logits=True) as (tokens, run):
            return tokens, run("S")[1]
    with driver("smol-stock", prompt, steps, seed) as (tokens, run):
        if batch:
            return tokens, run(0)[1]
    return tokens, serial_logits(prompt, steps, seed, tokens)


def measure_case(session, image, suite, seed):
    baseline, candidate, prompt, steps = SUITES[suite]
    batch, full = candidate == "packed4", suite == "serial"
    tokens, expected = reference(prompt, steps, seed, full, batch)
    dst = Buffer(len(expected))
    with driver(image, prompt, steps, seed, all_logits=full) as (ids, run):
        if ids != tokens:
            raise ValueError("different token sequences")

        def measure(name, repetitions):
            total = 0
            for _ in range(repetitions):
                elapsed, got = run(CHECK_MODES[name])
                if elapsed <= 0 or got != expected:
                    reason = f"timed output or timer {image} {name} {seed}"
                    if session:
                        session.reject(reason)
                    raise ValueError(reason)
                total += elapsed
                dst.view[:] = got
            return total

        if session:
            session.pair(
                image,
                seed,
                f"prefill{prompt}-decode{steps}",
                digest(tokens),
                expected,
                dst,
                baseline,
                candidate,
                measure,
                units=1,
            )
        else:
            checks = [baseline, candidate]
            if candidate == "tile":
                checks.append("narrow")
            for name in checks:
                measure(name, 1)
            print(f"{image} {suite} seed={seed} logits={digest(expected)}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--suite", choices=SUITES)
    p.add_argument("--cpu", type=int)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if not args.check and (not args.out or args.cpu is None):
        p.error("timing requires --out and --cpu")
    if digest(MODEL.read_bytes()) != WEIGHTS:
        raise ValueError("weights")
    for suite in SUITES if args.check else [args.suite]:
        images = ["matrix-full"] if suite == "serial" else ["matrix-time", "matrix-alt"]
        session = None
        if not args.check:
            libs = sorted((BIN / "llama/bin").glob("*.so"))
            binaries = [
                BIN / name
                for name in [
                    *images,
                    "smol-stock",
                    "smol-all",
                    "dot-x86_64.o",
                    "dot-narrow.o",
                    "product.o",
                ]
            ]
            session = Session(args.out, args.cpu, [*binaries, *libs], False)
            session.metadata.update(weights_sha256=WEIGHTS, suite=suite, modes=MODES)
        for seed in [29] if args.check else [11, 29, 47]:
            for image in images:
                measure_case(session, image, suite, seed)
        if session:
            session.finish()


if __name__ == "__main__":
    main()
