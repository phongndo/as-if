"""Paired whole requests. The generation clock and scheduler samples use the same calls."""

import argparse
import json
import os
from pathlib import Path

from greedy import IMAGES, PLAIN, driver, require, schedule, source
from greedy_check import REFERENCES, checksum, corpus, key, reference
from greedy_inputs import ARMS, LIMIT, PROMPTS, SEEDS, SUITES, prompt
from inference_wait import InferenceWait
from llama import BIN, MODEL, WEIGHTS
from trial import Buffer, Session, digest

PLAN = "8bc9debfe5ad9afc53ce4bc94ed68afc0ddeef51a7fded765f7017124b92efef"
BINARIES = "0974a66f79a5cb4cce064a824e858b21ac5d7e5a6de51918b43f91a9e05751cf"
FIXTURES = Path(__file__).with_name("greedy-reference.jsonl")


def fixtures():
    rows = [json.loads(line) for line in FIXTURES.read_text().splitlines()]
    refs = dict(rows)
    require(
        [k for k, _ in rows] == [key(*case) for case in corpus()]
        and checksum(refs) == REFERENCES,
        "different reference IDs or hashes",
    )
    require(
        checksum([PROMPTS, SEEDS, LIMIT, ARMS, list(SUITES.items())]) == PLAN,
        "different workload or arm definition",
    )
    return refs


def artifacts():
    objects = (
        "dot-x86_64.o",
        "dot-narrow.o",
        "fixed.o",
        "product.o",
        "ngram-map.o",
        "greedy-ngram.o",
    )
    return [
        *(BIN / name for name in (PLAIN, *IMAGES, *objects)),
        *sorted((BIN / "llama/bin").glob("*.so")),
    ]


def binaries():
    return checksum({str(path): digest(path.read_bytes()) for path in artifacts()})


def case(session, cpu, image, suite, seed, ref):
    group, baseline, candidate = SUITES[suite]
    p = prompt(group, seed)
    expected = ref.observation()
    dst = Buffer(len(expected))
    trace = {
        name: schedule(ref.prefix, ref.generated, ARMS[name], LIMIT)
        for name in (baseline, candidate)
    }
    phases = []
    watch = InferenceWait(cpu, session.reject if session else lambda _: None)
    with driver(image, cpu) as run:

        def measure(name, reps):
            require(reps == 1, "one whole request per measurement")
            got = run(p, ARMS[name], LIMIT, reference=ref)
            require(got.trace == trace[name], "changed proposal path")
            dst.view[:] = got.observation()
            watch.sample(got.request_ns, got.wait_ns)
            phases.append([name, got.prefill_ns, got.generation_ns])
            if session:
                session.monitor()
            return got.request_ns

        if not session:
            for name in (baseline, candidate):
                require(
                    measure(name, 1) >= 500000 and dst.view == expected, "preflight"
                )
            return
        stats = session.pair(
            image,
            seed,
            suite,
            digest(source(p, LIMIT)),
            expected,
            dst,
            baseline,
            candidate,
            measure,
            units=1,
        )
        samples = watch.finish()
        if len(samples) != 66 or len(phases) != 66:
            session.reject("unexpected inference command count")
        stats.update(inference_ns=samples, phases_ns=phases, proposals=trace)
        session.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    command = parser.add_mutually_exclusive_group(required=True)
    command.add_argument("--suite", choices=SUITES)
    command.add_argument("--check", action="store_true")
    parser.add_argument("--cpu", type=int, default=11)
    parser.add_argument("--controller", type=int, default=6)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if bool(args.out) != bool(args.suite):
        parser.error("--out must accompany a timing suite")
    require(digest(MODEL.read_bytes()) == WEIGHTS, "model changed")
    refs = fixtures()
    suites = list(SUITES) if args.check else [args.suite]
    os.sched_setaffinity(0, {args.controller})
    cached = {}
    with driver(PLAIN, args.cpu) as base:
        for group, seed in corpus():
            if any(group == SUITES[s][0] for s in suites):
                ref = reference(base, group, seed)
                require(
                    checksum(ref.fingerprint()) == checksum(refs[key(group, seed)]),
                    "independent reference changed",
                )
                cached[group, seed] = ref
    images = binaries()
    print(f"references={REFERENCES} plan={PLAN} images={images}", flush=True)
    session = None
    if not args.check:
        require(images == BINARIES, "different build from preflight")
        session = Session(
            args.out, args.cpu, artifacts(), False, controller_cpu=args.controller
        )
        session.metadata.update(
            weights_sha256=WEIGHTS,
            suite=args.suite,
            plan=PLAN,
            reference_sha256=REFERENCES,
            inference_wait="thread-self",
            clock="CLOCK_MONOTONIC_RAW",
        )
    try:
        for suite in suites:
            for seed in SEEDS:
                for image in IMAGES:
                    case(
                        session,
                        args.cpu,
                        image,
                        suite,
                        seed,
                        cached[SUITES[suite][0], seed],
                    )
            if not session:
                print(f"preflight {suite}: three inputs, both link layouts", flush=True)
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
