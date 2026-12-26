"""Measure the linked BF16 rows. See row-study-plan.md and row_evidence.py."""

import argparse
import ctypes as ct
import json
import os
import shlex
from pathlib import Path

import paired_batches
import row_plan as plan
import study_series
from activity_check import (
    check_machine,
)
from fresh import fresh_libraries
from record import require
from row_dispatch import EXACT, MASKED, ROW, Image, Timer
from row_inputs import (
    CASES,
    SEEDS,
    check_description,
    describe,
    size,
    source_tag,
    words,
)
from trial import Buffer, digest, image

SOURCES = (
    "Makefile",
    "tools/check_text.py",
    "AsIf/X86/BF16Code.lean",
    "AsIf/X86/BF16MaskedCode.lean",
    "AsIf/X86/BF16Row.lean",
    "AsIf/X86/BF16Masked.lean",
    "AsIf/X86/RowContract.lean",
    "benchmarks/llama.mk",
    "benchmarks/row_study.mk",
    "benchmarks/row-study-plan.md",
    "benchmarks/row_plan.py",
    "benchmarks/row_report.py",
    "benchmarks/row_study.py",
    "benchmarks/row_evidence.py",
    "benchmarks/row_inputs.py",
    "benchmarks/row_dispatch.py",
    *study_series.SOURCES,
    "benchmarks/row_dispatch.S",
    "benchmarks/row_dispatch.c",
    "benchmarks/clock.h",
    "benchmarks/bf16.c",
    "benchmarks/repeat.S",
    "tests/kernels/vectors.h",
    "kernels/x86_64/row.S",
    "kernels/x86_64/row_masked.S",
    "experiments/bf16/row.c",
    "experiments/bf16/packed.h",
    "experiments/bf16/packed.c",
    "experiments/bf16/schedule.S",
)
LIBRARIES = [*plan.LIBS.values(), plan.CPU, plan.BASE]


def artifacts():
    """Bind the sources, incl. the CPU type table and the effective build flags."""
    files = {p: digest(Path(p).read_bytes()) for p in SOURCES}
    for source in SOURCES:
        if source.endswith((".c", ".S")):
            obj = Path(f"build/row-study/{source}.o")
            files[str(obj)] = digest(obj.read_bytes())
    root = Path(f".local/llama.cpp-{plan.LLAMA}/ggml")
    for part in (
        "include/ggml.h",
        "include/ggml-cpu.h",
        "src/ggml-impl.h",
        "src/ggml-cpu/ggml-cpu.c",
    ):
        files[f"ggml/{part}"] = digest((root / part).read_bytes())
    commands = json.loads(Path("build/llama/compile_commands.json").read_bytes())
    source = (root / "src/ggml-cpu/ggml-cpu.c").resolve()
    [build] = [r for r in commands if Path(r["file"]).resolve() == source]
    command = shlex.split(build["command"])
    require(
        Path(command[0]).name == "clang"
        and f" {plan.FLAGS} " in build["command"]
        and "-DGGML_USE_CPU_REPACK" in command
        and "-fPIC" in command
        and "-ffast-math" not in command,
        "ggml CPU flags",
    )
    # Keep the complete compilation command digest without exporting host paths.
    files["ggml/command"] = digest(
        build["command"].replace(str(Path.cwd()), ".").encode()
    )
    return files


def check_trait(base: Image, cpu: Image):
    # ggml.h enum GGML_TYPE_BF16=30. ggml-cpu.h puts from_float first.
    get = cpu.lib.ggml_get_type_traits_cpu
    get.argtypes = [ct.c_int]
    get.restype = ct.POINTER(ct.c_void_p)
    trait = get(30)
    require(trait and trait[0] == cpu.address(plan.GGML), "ggml CPU BF16 trait")
    version = ct.cast(cpu.lib.ggml_version, ct.c_void_p).value
    require(version == base.address("ggml_version"), "ggml base dependency")


def controls(timer: Timer, peer: Timer):
    passed = timer.selftest(peer)
    src, dst = Buffer(256), Buffer(128)
    src.view[:4] = (0x00010000).to_bytes(4, "little")
    for name in (ROW, MASKED, plan.GGML, "packed_flush"):
        dst.clear(0xA5)
        timer.measure(
            name, src.ptr, dst.ptr, 64, 1, source_tag="00010000" + "00000000" * 2
        )
        expected = bytes([int(name != "packed_flush")]) + bytes(127)
        require(dst.view == expected, "subnormal negative control")
    passed.append("flushed-subnormal")
    require(tuple(passed) == plan.CONTROL, "live control coverage")
    return passed


class Links:
    """One independent mapped pair of local links and one CPU DSO per seed."""

    def __init__(self, fresh):
        self.base = Image(plan.BASE, plan.BASE_SHA, ("ggml_version",))
        self.cpu = {}
        self.timers = {}
        for seed in SEEDS:
            cpu = Image(fresh.path(plan.CPU, seed), plan.CPU_SHA, (plan.GGML,))
            self.cpu[seed] = cpu
            check_trait(self.base, cpu)
            for layout, source in plan.LIBS.items():
                expected = plan.images()[layout]
                timer = Timer(
                    fresh.path(source, seed),
                    expected["image"]["sha256"],
                    {plan.GGML: cpu},
                )
                require(timer.evidence() == expected, "unrecognized linked image")
                self.timers[layout, seed] = timer

    def verify(self):
        self.base.evidence()
        copies = {}
        for seed, cpu in self.cpu.items():
            check_trait(self.base, cpu)
            copies[f"ggml-s{seed}"] = cpu.copy_id()
            for layout in plan.LAYOUTS:
                timer = self.timers[layout, seed]
                require(
                    timer.evidence() == plan.images()[layout], "changed mapped image"
                )
                copies[f"{layout}-s{seed}"] = timer.image.copy_id()
        require(len(set(copies.values())) == len(copies), "reused row library copy")
        return copies

    def selftest(self):
        return {
            f"{layout}-s{seed}": controls(
                t, self.timers[layout, SEEDS[(SEEDS.index(seed) + 1) % len(SEEDS)]]
            )
            for (layout, seed), t in self.timers.items()
        }


class Input:
    def __init__(self, case, seed):
        self.n, off = size(case)
        self.src, self.dst = Buffer(4 * self.n, 4 * off), Buffer(2 * self.n, 2 * off)
        data, self.expected = words(case, seed)
        self.src.view[:] = data
        self.description = describe(case, seed)
        self.tag = source_tag(case, seed)
        self._storage = self.addresses()
        self.check()
        require(
            digest(self.expected) == self.description["output_sha256"], "oracle hash"
        )

    def addresses(self):
        """Bind the exact buffers being compared to the dispatch arguments."""

        def bound(buf, role, length):
            view = buf.view
            require(
                isinstance(view, memoryview)
                and view.ndim == 1
                and view.format == "B"
                and view.c_contiguous
                and not view.readonly
                and view.nbytes == length,
                f"invalid row {role} extent",
            )
            address = ct.addressof(ct.c_ubyte.from_buffer(view))
            require(
                isinstance(buf.ptr, ct.c_void_p) and buf.ptr.value == address,
                f"row {role} pointer differs from view",
            )
            return address

        require(
            type(self.n) is int and self.n == self.description["n"],
            "row length changed",
        )
        return bound(self.src, "source", 4 * self.n), bound(
            self.dst, "destination", 2 * self.n
        )

    def check(self):
        require(self.addresses() == self._storage, "row storage changed")
        require(
            digest(self.src.view) == self.description["input_sha256"],
            "row input changed",
        )

    def run(self, timer, arm, count):
        require(self.addresses() == self._storage, "row storage changed")
        result = timer.measure(arm, *self._storage, self.n, count, source_tag=self.tag)
        require(self.addresses() == self._storage, "row storage changed")
        return result


def check(links):
    """Replay the workload and controls, discarding clocks, without collecting pairs."""
    calls = 0
    for case in CASES:
        for seed in SEEDS:
            data = Input(case, seed)
            poison = data.expected.translate(bytes(reversed(range(256))))
            for layout in plan.LAYOUTS:
                for arm in (ROW, MASKED, plan.GGML, *EXACT):
                    data.dst.view[:] = poison
                    data.run(links.timers[layout, seed], arm, 1)
                    require(
                        bytes(data.dst.view) == data.expected, f"{layout} {case} {arm}"
                    )
                    calls += 1
            data.check()
    print(
        f"Checked {calls} BF16 calls with {len(plan.CONTROL)} controls per seed and layout"
    )


def measure(session, cell, data, timer, copies):
    """Run one comparison, retaining a receipt for each call to the clock.

    The protocol in trial.Session.pair has no settling phase or phase log.
    Keep it intact for the studies that pin it. The portable reader reconstructs
    this schedule including the first eligible transition to measured blocks.
    """
    key = cell.key
    check_description(cell.case, cell.seed, data.description)
    require(data.tag == source_tag(cell.case, cell.seed), "wrong row source tag")
    dst, expected = data.dst.view, data.expected
    require(expected and len(dst) == len(expected), f"{key} output extent")
    poison = expected.translate(bytes(reversed(range(256))))
    output = data.description["output_sha256"]
    trace = []
    selected = {}

    def checked(name, count, phase):
        pair = timer.copies(name)
        link = f"ggml-s{cell.seed}" if name == plan.GGML else cell.link
        require(pair == (copies[cell.link], copies[link]), "wrong staged row file")
        selected[name] = pair[1]
        dst[:] = poison
        elapsed, receipt = data.run(timer, name, count)
        require(type(elapsed) is int and elapsed > 0, f"{key} clock in {phase}")
        if bytes(dst) != expected:
            i = next(i for i, b in enumerate(dst) if b != expected[i])
            raise ValueError(f"{key} {name} wrong byte {i} in {phase}")
        trace.append(dict(receipt, phase=phase, ordinal=len(trace)))
        return elapsed

    paired_batches.measure(
        session,
        cell,
        data.n,
        data.description["input_sha256"],
        output,
        checked,
        lambda: digest(dst),
        data.check,
    )
    return {"timer": timer.image.copy_id(), "selected": selected, "batches": trace}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true", help="test all linked calls once")
    p.add_argument("--cpu", type=int, choices=plan.CPUS)
    p.add_argument(
        "--series", action="store_true", help="measure a complete CPU schedule"
    )
    p.add_argument("--part", type=int)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.series:
        if args.cpu is None or args.check or args.part is not None or args.out:
            p.error("--series needs only --cpu")
        study_series.run(plan, args.cpu)
        return
    if args.check:
        if any(v is not None for v in (args.cpu, args.part, args.out)):
            p.error("--check takes no other options")
    elif (
        args.cpu is None
        or args.part is None
        or not 0 <= args.part < len(plan.schedule(args.cpu))
        or args.out != plan.output(args.cpu) / str(args.part)
    ):
        p.error("use parts.py with the prescribed output path")
    cpu = plan.CPUS[0] if args.check else args.cpu
    if args.check:
        for other in plan.CPUS[1:]:
            check_machine(other)
    os.sched_setaffinity(0, {cpu})
    hardware = check_machine(cpu)
    libraries = {str(p): image(p) for p in LIBRARIES}
    plan.verify_libraries(libraries)
    sources = artifacts()
    with fresh_libraries([*plan.LIBS.values(), plan.CPU], SEEDS) as fresh:
        links = Links(fresh)
        copies = links.verify()
        tested = links.selftest()
        if args.check:
            check(links)
            require(copies == links.verify(), "row image changed")
            return

        session, thread = study_series.start(
            args,
            hardware,
            libraries=libraries,
            artifacts=sources,
            fixture=plan.FIXTURE_SHA,
            controls=tested,
            copies=copies,
            ggml_commit=plan.LLAMA,
            ggml_flags=plan.FLAGS,
        )
        m = session.metadata
        traces = {}
        try:
            for cell in plan.schedule(args.cpu)[args.part]:
                data = Input(cell.case, cell.seed)
                m["inputs"][cell.fixture] = data.description
                traces[cell.key] = measure(
                    session, cell, data, links.timers[cell.layout, cell.seed], copies
                )
        finally:
            # Write all receipts once. measure checkpoints the smaller run
            # metadata and CSVs as it goes. Partial sessions remain ineligible.
            m["traces"] = traces
            session.save()
        require(copies == links.verify(), "row image changed")
        study_series.finish(session, thread)


if __name__ == "__main__":
    main()
