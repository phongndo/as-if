"""Paired inference with fixed worker sets, serial score and state references."""

import argparse
import json
import os
from contextlib import ExitStack
from pathlib import Path

from greedy import PLAIN, STRIDE, driver, require, schedule, source
from greedy_check import checksum, key, reference
from greedy_inputs import ARMS, LIMIT, SEEDS, prompt
from greedy_time import fixtures
from llama import BIN, MODEL, WEIGHTS
from retained import process
from team import IMAGES, Team, cpus, teacher
from team_check import Serial
from trial import Buffer, Session, digest

TEACHERS = {
    "prefill": (64, 0, False),
    "mixed": (16, 4, False),
    "decode": (1, 7, False),
    "odd": (41, 0, False),
    "full": (64, 0, True),
}
MODES = {"rows": "2", "linked": "R", "separate": "V", "plain": "U", "serial": "S"}
# Number of workers, source, baseline and candidate. Use the same pool on
# both arms. The order of the suites is part of the protocol.
SUITES = {
    "repro": (4, "prefill", "rows", "plain"),
    "direct": (4, "prefill", "linked", "plain"),
    "compiler": (4, "prefill", "separate", "plain"),
    "one": (1, "prefill", "rows", "plain"),
    "two": (2, "prefill", "rows", "plain"),
    "eight": (8, "prefill", "rows", "plain"),
    "direct8": (8, "prefill", "linked", "plain"),
    "compiler8": (8, "prefill", "separate", "plain"),
    "odd": (4, "odd", "rows", "plain"),
    "mixed": (4, "mixed", "rows", "plain"),
    "decode": (4, "decode", "rows", "plain"),
    "decode8": (8, "decode", "rows", "plain"),
    "serial": (4, "full", "serial", "plain"),
    "edit": (4, "edit", "plain", "adjust"),
    "question": (4, "question", "plain", "adjust"),
    "code": (4, "code", "plain", "adjust"),
    "pattern": (4, "pattern", "plain", "adjust"),
    "short": (4, "edit", "short", "adjust"),
    "forced": (4, "edit", "forced", "adjust"),
    "trees": (4, "edit", "tree", "adjust"),
    "edit8": (8, "edit", "plain", "adjust"),
    "question8": (8, "question", "plain", "adjust"),
}
FIXTURES = Path(__file__).with_name("team-reference.json")
REFERENCES = "0459fccafe67ef9eb669bac533990010799e0a444b2af3b08ea794ceec379076"
PLAN = "f459d14b7c2e0ab73cc54edb496126e665c619bcf2b11bdc5fdf52599b797b0d"
BINARIES = "fa1eb0ae514a6c5ec01a28b1cca09142be19631d429a2855047746b793d53639"


def artifacts():
    images = [
        PLAIN,
        "retained-plain",
        "smol-all",
        *IMAGES,
        "fixed.o",
        "team.o",
        "ngram-map.o",
        "greedy-ngram.o",
    ]
    return [*(BIN / name for name in images), *sorted((BIN / "llama/bin").glob("*.so"))]


def binaries():
    return checksum({str(path): digest(path.read_bytes()) for path in artifacts()})


def plan():
    return checksum([TEACHERS, MODES, ARMS, LIMIT, SEEDS, list(SUITES.items())])


def records():
    refs = json.loads(FIXTURES.read_text())
    require(
        checksum(refs) == REFERENCES and plan() == PLAN, "changed references or plan"
    )
    require(set(refs) == {key(g, s) for g in TEACHERS for s in SEEDS}, "reference keys")
    return refs


def reference_set(groups, cpu):
    """Run both independent, unhooked programs outside the session.
    Store hashes for individual inputs, score tensors, KV and full outputs."""
    uses = set(groups)
    frozen = fixtures()
    refs, hashes = {}, {}
    with ExitStack() as stack:
        if uses.intersection(TEACHERS):
            retained = stack.enter_context(process("retained-plain", cpu))
        if uses.difference(TEACHERS):
            base = stack.enter_context(driver(PLAIN, cpu))
        for seed in SEEDS:
            if uses.intersection(TEACHERS):
                serial = Serial(retained, seed)
            for group in sorted(uses):
                label = key(group, seed)
                if group in TEACHERS:
                    req, want = serial.request(*TEACHERS[group])
                    size = STRIDE * req.rows
                    hashes[label] = {
                        "input": digest(req.source()),
                        "scores": digest(want[:size]),
                        "kv": digest(want[size:]),
                        "output": digest(want),
                    }
                    refs[label] = req, want
                else:
                    ref = reference(base, group, seed)
                    require(
                        checksum(ref.fingerprint()) == checksum(frozen[label]),
                        f"greedy reference changed for {label}",
                    )
                    refs[label] = ref
    return refs, hashes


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
                name: schedule(ref.prefix, ref.generated, ARMS[name], LIMIT)
                for name in arms
            }
            phases = []
            extra.update(phases_ns=phases, proposals=traces)
            run = stack.enter_context(driver(image, cpu, team=team))

            def command(name):
                got = run(p, ARMS[name], LIMIT, reference=ref)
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
    cmd.add_argument("--reference", type=Path)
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
    print(f"plan={plan()} images={images}", flush=True)
    if args.reference:
        _, hashes = reference_set(TEACHERS, args.cpu)
        with args.reference.open("x", encoding="utf-8") as out:
            print(json.dumps(hashes, indent=2, sort_keys=True), file=out)
        print(f"references={checksum(hashes)}", flush=True)
        return
    suites = list(SUITES) if args.check else [args.suite]
    frozen = records()
    refs, hashes = reference_set([SUITES[s][1] for s in suites], args.cpu)
    require(
        all(h == frozen[k] for k, h in hashes.items()), "teacher references changed"
    )
    session = None
    if args.suite:
        require(
            images == BINARIES and args.cpu == 15 and args.controller == 6,
            "different build or CPUs",
        )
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
            plan=PLAN,
            clock="CLOCK_MONOTONIC_RAW",
            inference_wait="task/schedstat",
            reference_sha256=REFERENCES,
            greedy_sha256=checksum(fixtures()),
        )
        session.save()
    try:
        for suite in suites:
            for seed in SEEDS:
                ref = refs[key(SUITES[suite][1], seed)]
                for image in IMAGES:
                    case(session, args.cpu, image, suite, seed, ref)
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
