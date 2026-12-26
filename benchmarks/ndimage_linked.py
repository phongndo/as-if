"""Measure public SciPy and scikit-image calls. See ndimage-linked-plan.md."""

import argparse
import os
import time
from importlib import import_module
from pathlib import Path

import activity_check
import paired_batches
import study_series
from record import require
from scipy_ndimage import bindings, plan, preflight, visit_controls
from scipy_ndimage.scenes import make
from scipy_ndimage.visits import Trace, predict
from trial import digest

SOURCES = (
    *study_series.SOURCES,
    plan.DRIVER,
    "benchmarks/ndimage_linked_evidence.py",
    "benchmarks/ndimage-linked-plan.md",
    "benchmarks/row_dispatch.py",
    "AsIf/X86/ImageNdimage.lean",
    *(
        f"benchmarks/scipy_ndimage/{k}"
        for k in (
            "__init__.py",
            "boundaries.py",
            "bindings.py",
            "visit_controls.py",
            "helper_image.py",
            "linked_build.py",
            "mutants.py",
            "plan.py",
            "preflight.py",
            "scenes.py",
            "uniform_patch.py",
            "visits.py",
            "lines.patch",
            "capacity.h",
            "contiguous.h",
            "uniform_trace.h",
            "uniform.ld",
            "pad.S",
        )
    ),
)


def artifacts():
    return {p: digest(Path(p).read_bytes()) for p in SOURCES}


def reference(cell, fixture):
    """Regenerate the pinned output with the installed release wheel."""
    w = make(cell.case, cell.seed)
    inputs = w.digest()
    bindings.filters()._nd_image = import_module("scipy.ndimage._nd_image")
    expected = w.encode(w.call())
    entry = plan.input_record(
        cell.case, cell.seed, inputs, digest(expected), w.verify(), len(expected)
    )
    require(
        entry == fixture and w.digest() == inputs,
        f"{cell.fixture} changed input or reference",
    )
    return w, expected, entry


def measure(session, cell, work, want, entry, links, copies):
    """Time all public calls. Read the last returned array outside the clock.

    Intermediate results are freed in the loop. All candidate visits, even
    those from iterations without a retained result, must match the plan.
    """
    key, call = cell.key, work.call
    arms = {name: links[cell.link(name)] for name in (cell.baseline, cell.candidate)}
    observed = {
        name: Trace(link.lib, predict(work.spec))
        for name, link in arms.items()
        if link.checked
    }
    batches = []
    last = b""

    def checked(name, count, phase):
        nonlocal last
        link = arms[name]
        require(
            link.checked == (name == "checked")
            and link.name == plan.original(cell.image(name)),
            "wrong study arm",
        )
        copy = link.copy_id()
        require(copy == copies[cell.link(name)], "wrong extension copy")
        link.select()
        trace = observed.get(name)
        if trace:
            trace.reset()
        start = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
        for _ in range(count - 1):
            call()
        result = call()
        elapsed = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW) - start
        require(elapsed > 0, f"{key} clock in {phase}")
        seen = list(trace.finish(count)) if trace else None
        link.check()
        require(copy == link.copy_id(), "extension changed during batch")
        last = work.encode(result)
        require(last == want, f"{key} {name} wrong bytes in {phase}")
        batches.append(
            {
                "ordinal": len(batches),
                "phase": phase,
                "name": name,
                "copy": copy,
                "elapsed_ns": elapsed,
                "repetitions": count,
                "native": seen,
            }
        )
        return elapsed

    def verify():
        require(
            work.digest() == entry["input_sha256"], "input changed during paired call"
        )

    paired_batches.measure(
        session,
        cell,
        work.spec.units,
        entry["input_sha256"],
        entry["output_sha256"],
        checked,
        lambda: digest(last),
        verify,
    )
    return {"batches": batches}


def acquire(args):
    os.sched_setaffinity(0, {args.cpu})
    hardware = activity_check.check_machine(args.cpu)
    data = plan.fixture()
    require(bindings.software() == data["python"], "changed Python environment")
    require(bindings.build_record() == data["build"], "changed image build")
    cells = plan.schedule(args.cpu)[args.part]
    with bindings.staged(plan.images(cells), data["build"]) as links:
        copies = bindings.verify(links, data)
        require(copies.keys() == plan.copy_keys(cells), "unexpected staged set")
        tested = visit_controls.exercise(links)
        require(tested == plan.controls(cells), "native controls")
        session, thread = study_series.start(
            args,
            hardware,
            libraries=plan.libraries(data),
            fixture=plan.FIXTURE_SHA,
            controls=tested,
            copies=copies,
            artifacts=artifacts(),
        )
        traces = {}
        try:
            for cell in cells:
                work, want, entry = reference(cell, data["inputs"][cell.fixture])
                session.metadata["inputs"][cell.fixture] = entry
                traces[cell.key] = measure(
                    session, cell, work, want, entry, links, copies
                )
        finally:
            session.metadata["traces"] = traces
            session.save()
        require(copies == bindings.verify(links, data), "image replaced during part")
        study_series.finish(session, thread, record_end_ns=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    which = parser.add_mutually_exclusive_group()
    which.add_argument(
        "--prepare", action="store_true", help="write a candidate fixture under build/"
    )
    which.add_argument(
        "--check",
        action="store_true",
        help="verify all bindings and outputs without timing",
    )
    which.add_argument("--series", action="store_true")
    parser.add_argument("--cpu", type=int, choices=plan.CPUS)
    parser.add_argument("--part", type=int)
    parser.add_argument("--out", type=Path)
    a = parser.parse_args()
    if a.prepare or a.check:
        if a.cpu is not None or a.part is not None or a.out:
            parser.error("preflight takes no other options")
        for cpu in plan.CPUS:
            activity_check.check_machine(cpu)
        if a.check:
            artifacts()
        preflight.check(prepare=a.prepare)
    elif a.series:
        if a.cpu is None or a.part is not None or a.out:
            parser.error("--series needs only --cpu")
        artifacts()
        study_series.run(plan, a.cpu)
    elif (
        a.cpu is None
        or a.part is None
        or not 0 <= a.part < len(plan.schedule(a.cpu))
        or a.out != plan.output(a.cpu) / str(a.part)
    ):
        parser.error("use --series or a complete part command")
    else:
        acquire(a)


if __name__ == "__main__":
    main()
