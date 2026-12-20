"""Width-one policy dispatch study on the pinned SmolLM2 BF16 pool.

Mode 'W' dispatches width-1 (n == 1) BF16 matrix products directly to ggml's
own row-streaming `ggml_vec_dot_bf16` (the exact row-order specification), while
using the Lean-verified fixed-pitch assembly tiles (`4x3`, `4x2`) for n > 1.
See benchmarks/dispatch-plan.md.
"""

import argparse
import os
from contextlib import ExitStack
from pathlib import Path

from greedy import PLAIN, driver, require, schedule, source
from greedy_check import checksum, key
from greedy_inputs import ARMS, LIMIT, SEEDS, prompt
from greedy_time import fixtures
from llama import BIN, MODEL, WEIGHTS
from team import Team, cpus, teacher
from team_time import TEACHERS, records, reference_set
from trial import Buffer, Session, digest

DISPATCH_IMAGES = ("dispatch", "dispatch-alt")
MODES = {"rows": "2", "plain": "U", "hybrid": "W"}
DISPATCH_ARMS = {
    **ARMS,
    "hybrid_plain": ("W", "-", 1),
    "hybrid_adjust": ("W", "A", 12),
}

# (workers, group, baseline, candidate)
SUITES = {
    "decode4": (4, "decode", "plain", "hybrid"),
    "decode4-rows": (4, "decode", "rows", "hybrid"),
    "decode8": (8, "decode", "plain", "hybrid"),
    "decode8-rows": (8, "decode", "rows", "hybrid"),
    "mixed4": (4, "mixed", "plain", "hybrid"),
    "mixed4-rows": (4, "mixed", "rows", "hybrid"),
    "repro4": (4, "prefill", "plain", "hybrid"),
    "eight": (8, "prefill", "plain", "hybrid"),
    "edit4": (4, "edit", "hybrid_plain", "hybrid_adjust"),
    "question4": (4, "question", "hybrid_plain", "hybrid_adjust"),
}


def artifacts():
    images = [
        PLAIN,
        "retained-plain",
        "smol-all",
        *DISPATCH_IMAGES,
        "fixed.o",
        "team.o",
        "ngram-map.o",
        "greedy-ngram.o",
    ]
    return [*(BIN / name for name in images), *sorted((BIN / "llama/bin").glob("*.so"))]


def binaries():
    return checksum({str(path): digest(path.read_bytes()) for path in artifacts()})


def case(session, cpu, image, suite, seed, ref):
    count, group, baseline, candidate = SUITES[suite]
    arms = [baseline, candidate]
    team = Team(cpu, count, session.reject if session else None)
    with ExitStack() as stack:
        extra = {}
        if group in TEACHERS:
            req, expected = ref
            src = req.source()
            run = stack.enter_context(teacher(image, team))

            def command(name):
                elapsed, got = run(MODES[name], req)
                require(got == expected, f"{name}: score or state mismatch")
                return elapsed, got
        else:
            p = prompt(group, seed)
            expected, src = ref.observation(), source(p, LIMIT)
            traces = {
                name: schedule(ref.prefix, ref.generated, DISPATCH_ARMS[name], LIMIT)
                for name in arms
            }
            phases = []
            extra.update(phases_ns=phases, proposals=traces)
            run = stack.enter_context(driver(image, cpu, team=team))

            def command(name):
                got = run(p, DISPATCH_ARMS[name], LIMIT, reference=ref)
                require(got.trace == traces[name], "changed proposal path")
                phases.append([name, got.prefill_ns, got.generation_ns])
                return got.request_ns, got.observation()

        dst = Buffer(len(expected))

        def measure(name, reps):
            require(reps == 1, "one command per arm")
            elapsed, data = command(name)
            dst.view[:] = data
            if session:
                session.monitor()
            return elapsed

        if not session:
            for name in arms:
                require(
                    measure(name, 1) >= 500000 and dst.view == expected, "preflight"
                )
            return
        stats = session.pair(
            image, seed, suite, digest(src), expected, dst, *arms, measure, units=1
        )
        pool = team.finish()
        if len(pool["samples"]) != 66 or (extra and len(phases) != 66):
            session.reject("unexpected command count")
        primary = [[elapsed, wait[0]] for elapsed, _, wait in pool["samples"]]
        stats.update(pool=pool, inference_ns=primary, **extra)
        session.save()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    cmd = p.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--check", action="store_true")
    cmd.add_argument("--suite", choices=SUITES)
    p.add_argument("--cpu", type=int, default=15)
    p.add_argument("--controller", type=int, default=6)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if bool(args.out) != bool(args.suite):
        p.error("--out must accompany a timing suite")
    require(digest(MODEL.read_bytes()) == WEIGHTS, "model digest")
    os.sched_setaffinity(0, {args.controller})
    images = binaries()
    suites = list(SUITES) if args.check else [args.suite]
    frozen = records()
    refs, hashes = reference_set([SUITES[s][1] for s in suites], args.cpu)
    require(
        all(h == frozen[k] for k, h in hashes.items()), "teacher references changed"
    )
    session = None
    if args.suite:
        require(args.cpu == 15 and args.controller == 6, "unexpected CPUs")
        session = Session(
            args.out,
            args.cpu,
            artifacts(),
            False,
            controller_cpu=args.controller,
            team_cpus=cpus(args.cpu, SUITES[args.suite][0]),
        )
        session.metadata.update(
            weights_sha256=WEIGHTS,
            suite=args.suite,
            binaries_sha256=images,
            clock="CLOCK_MONOTONIC_RAW",
            inference_wait="task/schedstat",
            greedy_sha256=checksum(fixtures()),
        )
        session.save()
    try:
        for suite in suites:
            for seed in SEEDS:
                ref = refs[key(SUITES[suite][1], seed)]
                for image in DISPATCH_IMAGES:
                    case(session, args.cpu, image, suite, seed, ref)
            if args.check:
                # Also verify sanitizer build on seed 11 for every suite
                san_ref = refs[key(SUITES[suite][1], SEEDS[0])]
                case(None, args.cpu, "dispatch-sanitize", suite, SEEDS[0], san_ref)
            print(f"checked {suite}", flush=True)
    except Exception as error:
        if session and session.metadata["status"] == "incomplete":
            session.reject(f"inference failure: {error}")
        raise
    if session:
        if binaries() != images:
            session.reject("build changed during timing")
        session.finish()


if __name__ == "__main__":
    main()
