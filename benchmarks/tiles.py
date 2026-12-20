"""Paired fixed-pitch and larger-tile inference, with per-command wait samples."""

import argparse
import functools
import json
import os
import subprocess
from pathlib import Path

from inference_wait import InferenceWait
from llama import BIN, MODEL, WEIGHTS, driver
from matrix_time import CHECK_MODES, reference
from trial import Buffer, Session, digest

MODES = {
    **CHECK_MODES,
    "fixed42": "B",
    "fixed43": "C",
    "fixed62": "D",
    "fixed81": "E",
    "fixed121": "F",
    "tree42": "G",
    "tree43": "H",
    "tree62": "I",
    "tree81": "J",
    "tree121": "K",
    "shortpanel": "L",
    "allrows": "M",
    "mix12": "N",
    "onecall": "O",
    "packed46": "P",
    "packed64": "Q",
    "plain46": "R",
    "plain64": "T",
    "mix8": "U",
    "mixtree": "V",
}
BATCH = {"stock", "packed4", "plain4", "packed46", "packed64", "plain46", "plain64"}
IMAGES = ("matrix-time", "matrix-alt")
FULL = ("matrix-full", "matrix-full-alt")
OBJECTS = ("dot-x86_64.o", "dot-narrow.o", "fixed.o", "product.o")
# Digest of 21 token hashes and 27 reference-logit hashes, computed in
# the noninterposed drivers before timing. See tiles-plan.md.
REFERENCES = "033e19bb4301d4bd3579072f02134aca09fd692a69f635f4ecf4aa63dbbb665c"
# Baseline, candidate, prompt, subsequent decode steps. Only serial
# requests every position, in both arms.
SUITES = {
    "repro": ("rows", "fixed43", 64, 0),
    "direct": ("direct", "fixed43", 64, 0),
    "prior": ("plain", "fixed43", 64, 0),
    "merge": ("tile", "narrow", 64, 0),
    "pitch": ("narrow", "fixed42", 64, 0),
    "shape": ("fixed42", "fixed43", 64, 0),
    "six": ("fixed42", "fixed62", 64, 0),
    "equal": ("fixed62", "fixed43", 64, 0),
    "trees42": ("tree42", "fixed42", 64, 0),
    "trees43": ("tree43", "fixed43", 64, 0),
    "trees62": ("tree62", "fixed62", 64, 0),
    "short": ("shortpanel", "fixed43", 64, 0),
    "tall": ("allrows", "fixed43", 64, 0),
    "aligned": ("fixed42", "fixed43", 63, 0),
    "overlap": ("fixed42", "fixed43", 65, 0),
    "odd": ("rows", "fixed43", 41, 0),
    "one": ("rows", "fixed121", 1, 0),
    "linked": ("onecall", "fixed121", 1, 0),
    "height": ("fixed81", "fixed121", 1, 0),
    "trees8": ("tree81", "fixed81", 1, 0),
    "trees12": ("tree121", "fixed121", 1, 0),
    "decode": ("rows", "fixed121", 1, 7),
    "decode8": ("fixed81", "fixed121", 1, 7),
    "combo": ("rows", "mix12", 16, 4),
    "mix8": ("mix8", "mix12", 16, 4),
    "mixtree": ("mixtree", "mix12", 16, 4),
    "mixed": ("rows", "mix12", 64, 0),
    "last": ("fixed43", "mix12", 64, 0),
    "serial": ("serial", "mix12", 64, 0),
    "stock46": ("stock", "packed46", 64, 0),
    "stock64": ("stock", "packed64", 64, 0),
    "batch46": ("packed4", "packed46", 64, 0),
    "batch64": ("packed4", "packed64", 64, 0),
    "pack44": ("plain4", "packed4", 64, 0),
    "pack46": ("plain46", "packed46", 64, 0),
    "pack64": ("plain64", "packed64", 64, 0),
}


def workload(prompt, steps):
    return f"prefill{prompt}-decode{steps}"


def images(suite):
    return FULL if suite == "serial" else IMAGES


def artifacts():
    libs = sorted((BIN / "llama/bin").glob("*.so"))
    return [
        *(BIN / name for name in (*IMAGES, *FULL, "smol-stock", "smol-all", *OBJECTS)),
        *libs,
    ]


@functools.cache
def expected(prompt, steps, seed, full, batch):
    return reference(prompt, steps, seed, full, batch)


def check_inputs():
    refs = {}
    for base, _, prompt, steps in SUITES.values():
        order = "batch" if base in BATCH else "serial" if base == "serial" else "row"
        for seed in (11, 29, 47):
            tokens, logits = expected(
                prompt, steps, seed, order == "serial", order == "batch"
            )
            for label, data in (("tokens", tokens), (order, logits)):
                key = f"{workload(prompt, steps)}-{label}-s{seed}"
                sha = digest(data)
                if refs.setdefault(key, sha) != sha:
                    raise ValueError(key)
    if digest(json.dumps(refs, sort_keys=True).encode()) != REFERENCES:
        raise ValueError("reference tokens or logits changed")
    print(f"tiles: {len(refs)} reference hashes reproduced", flush=True)


def check_monitor(cpu):
    # Detect argument or pin failures before even attempting model load.
    for image in (*IMAGES, *FULL):
        for arg, status in (("x", 2), ("-1", 2), ("65536", 2), (str(cpu ^ 1), 1)):
            cmd = [BIN / image, "/dev/null", "1", "0", "29", arg]
            result = subprocess.run(
                cmd, check=False, input=b"", capture_output=True, timeout=5
            )
            if (
                result.returncode != status
                or result.stdout
                or (status == 1 and b"inference CPU pin" not in result.stderr)
            ):
                raise ValueError(f"{image}: expected monitor rejection for {arg!r}")
    print(
        "tiles: invalid arguments and wrong CPU rejected in all four images", flush=True
    )


def case(session, cpu, suite, image, seed):
    base, cand, prompt, steps = SUITES[suite]
    full = image in FULL
    if (base in BATCH) != (cand in BATCH) or full != (base == "serial"):
        raise ValueError("incompatible matrix orders or output policies")
    if image not in images(suite) or base == cand or MODES[base] == MODES[cand]:
        raise ValueError("unexpected layout or duplicate arm")
    tokens, want = expected(prompt, steps, seed, full, base in BATCH)
    dst = Buffer(len(want))
    watch = InferenceWait(cpu, session.reject if session else lambda _: None)
    with driver(image, prompt, steps, seed, all_logits=full, watch=watch) as (ids, run):
        if tokens != ids:
            raise ValueError("token mismatch")

        def measure(name, reps):
            if reps != 1:
                raise ValueError("one command must exceed calibration minimum")
            elapsed, got = run(MODES[name])
            if elapsed <= 0 or got != want:
                raise ValueError(f"{image} {name} {seed}: wrong logits or timer")
            dst.view[:] = got
            return elapsed

        if session:
            stats = session.pair(
                image,
                seed,
                workload(prompt, steps),
                digest(tokens),
                want,
                dst,
                base,
                cand,
                measure,
                units=1,
            )
            stats["inference_ns"] = watch.finish()
            if len(stats["inference_ns"]) != 66:
                session.reject("unexpected inference command count")
            session.save()
        else:
            measure(base, 1)
            measure(cand, 1)
            if len(watch.samples) != 2 or any(wait < 0 for _, wait in watch.samples):
                raise ValueError("missing inference wait samples")
            print(f"{image} {suite} seed={seed} logits={digest(want)}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    choice = p.add_mutually_exclusive_group(required=True)
    choice.add_argument("--check", action="store_true")
    choice.add_argument("--suite", choices=SUITES)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--controller", type=int, default=6)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if bool(args.out) != bool(args.suite):
        p.error("supply --out only and always for a timing suite")
    if digest(MODEL.read_bytes()) != WEIGHTS:
        raise ValueError("weights")
    os.sched_setaffinity(0, {args.cpu})
    session = None
    if args.suite:
        # All reference processes exit before the monitored session starts.
        base, _, prompt, steps = SUITES[args.suite]
        for seed in (11, 29, 47):
            expected(prompt, steps, seed, base == "serial", base in BATCH)
        session = Session(
            args.out, args.cpu, artifacts(), False, controller_cpu=args.controller
        )
        session.metadata.update(
            weights_sha256=WEIGHTS,
            suite=args.suite,
            modes=MODES,
            inference_wait="thread-self",
            clock="CLOCK_MONOTONIC_RAW",
        )
    else:
        check_monitor(args.cpu)
        check_inputs()
        os.sched_setaffinity(0, {args.controller})
    try:
        for suite in SUITES if args.check else [args.suite]:
            for seed in (11, 29, 47):
                for image in images(suite):
                    case(session, args.cpu, suite, image, seed)
    except Exception as error:
        if session and session.metadata["status"] == "incomplete":
            session.reject(f"inference failure: {error}")
        raise
    if session:
        session.finish()


if __name__ == "__main__":
    main()
