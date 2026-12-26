"""Drive a complete BF16 part with an invented clock and verified fixture bytes."""

import ctypes as ct
import gzip
import json
import os
import random
import sys
import tempfile
import unittest
from copy import deepcopy
from functools import partial
from pathlib import Path
from unittest.mock import patch

import activity_check
import paired_batches
import paired_evidence as paired
import parts
import row_evidence as read
import row_plan as plan
import row_report as report
import row_study as driver
import study_fixture
import trial
from row_dispatch import EXACT, MASKED, ROW
from row_inputs import CASES, SEEDS, source_tag

LABELS = ("ggml", *plan.LAYOUTS)
COPIES = {
    f"{name}-s{seed}": trial.digest(f"{name}-{seed}".encode())
    for name in LABELS
    for seed in SEEDS
}


class Clock:
    """Exercise the real poison, phase order, CSV writer and replay checks."""

    def __init__(self, c, data):
        self.cell, self.data = c, data
        self.image = self
        self.calls = 0
        self.poison = data.expected.translate(bytes(reversed(range(256))))

    def copy_id(self):
        return COPIES[self.cell.link]

    def copies(self, arm):
        base = self.copy_id()
        return base, COPIES[f"ggml-s{self.cell.seed}"] if arm == plan.GGML else base

    def measure(self, arm, src, dst, n, reps, *, source_tag):
        if (src, dst) != (self.data.src.ptr.value, self.data.dst.ptr.value):
            raise ValueError("wrong call buffers")
        if self.data.dst.view != self.poison:
            raise ValueError("missing output poison")
        self.data.dst.view[:] = self.data.expected
        ev = plan.images()[self.cell.layout]
        lib = ev["external"].get(arm, ev["image"])
        ns = reps * (200_000 if arm == MASKED else 250_000)
        # The two halves of the initial warmup disagree. The first accepted
        # two windows must end at extra pair 8, keeping the original blocks.
        if 8 <= self.calls < 14:
            ns *= 2
        self.calls += 1
        return ns, {
            "name": arm,
            "image": lib["sha256"],
            "target": lib["symbols"][arm]["vaddr"],
            "n": n,
            "requested": reps,
            "completed": reps,
            "remaining": 0,
            "src_mod64": src % 64,
            "dst_mod64": dst % 64,
            "source_tag": source_tag,
            "slot_mod16": 8,
            "return_pc": ev["return_pc"],
            "mxcsr_before": 0x1F80,
            "mxcsr_after": 0x1F80,
            "elapsed_ns": ns,
        }


def fake_part(where, part=0):
    cpu = 11
    library = {}
    for path in driver.LIBRARIES:
        if path in plan.LIBS.values():
            sha = plan.images()[path.stem]["image"]["sha256"]
        else:
            sha = plan.CPU_SHA if path == plan.CPU else plan.BASE_SHA
        library[str(path)] = {"sha256": sha, "text": "example"}
    controls = {f"{k}-s{s}": list(plan.CONTROL) for k in plan.LAYOUTS for s in SEEDS}
    s, m, identity = study_fixture.session(
        where,
        part,
        plan,
        library,
        COPIES,
        controls,
        ggml_commit=plan.LLAMA,
        ggml_flags=plan.FLAGS,
    )
    for c in plan.schedule(cpu)[part]:
        data = driver.Input(c.case, c.seed)
        m["inputs"][c.fixture] = data.description
        m["traces"][c.key] = driver.measure(s, c, data, Clock(c, data), COPIES)
    files = {p.stem: gzip.decompress(p.read_bytes()) for p in where.glob("*.csv.gz")}
    return m, files, identity


class Study(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as folder:
            cls.sample, cls.files, cls.identity = fake_part(Path(folder))
        cls.key = plan.schedule(11)[0][1].key

    def replay(self, m, files=None, part=0):
        data = (files if files is not None else self.files) | {
            "manifest.json": json.dumps(m).encode()
        }
        libs = {Path(k).name: v for k, v in self.sample["libraries"].items()}
        with (
            patch.object(plan, "LIBRARIES", paired.checksum(libs)),
            patch.object(paired, "HARDWARE", paired.checksum({})),
        ):
            return read.replay(data, 11, part, self.identity)[0]

    def test_design(self):
        self.assertEqual(
            (len(CASES), len(SEEDS), len(EXACT), len(plan.PAIRS)), (14, 3, 14, 20)
        )
        self.assertEqual(plan.CPUS, (11, 14))
        parts = plan.schedule(11)
        self.assertEqual([len(p) for p in parts], 65 * [24] + 40 * [3])
        all_cells = [c for p in parts for c in p]
        self.assertEqual([c for p in plan.schedule(14) for c in p], all_cells[::-1])
        self.assertEqual(len({c.key for c in all_cells}), 1680)
        self.assertEqual(len({c.key for c in all_cells if c.candidate == MASKED}), 1344)
        self.assertTrue(all("packed_flush" not in c.key for c in all_cells))
        self.assertEqual(
            {c.baseline for c in all_cells if c.candidate == ROW},
            {plan.GGML, "packed_lift", "probe64", "probe128"},
        )
        self.assertEqual(paired_batches.GOAL, 500000)
        counts = set()
        for c in all_cells:
            rng = random.Random(f"{c.seed}:{c.key}")
            orders = [[0, 1] for _ in range(30)]
            for order in orders:
                rng.shuffle(order)
            counts.add(sum(order[0] for order in orders))
        self.assertEqual((min(counts), max(counts)), (4, 24))
        self.assertTrue(paired_batches.flat([(100, 200)] * 3 + [(105, 191)] * 3))
        self.assertFalse(paired_batches.flat([(100, 200)] * 3 + [(106, 200)] * 3))

    def test_checked_part(self):
        rows = self.replay(self.sample)
        self.assertEqual(len(rows), 24)
        for r in rows:
            self.assertEqual((r.ratio, r.low, r.high), (1.25,) * 3)
            self.assertEqual((r.warmup_pairs, r.batches, r.repetitions), (8, 84, 3))
            self.assertEqual((r.first_ten, r.last_ten), (1.25, 1.25))
            self.assertEqual((r.baseline_first, r.candidate_first), (1.25, 1.25))
            self.assertIn(r.candidate_first_count, range(4, 25))
            self.assertEqual((r.losses, r.ties), (0, 0))
            self.assertEqual(
                (r.baseline_ns_per_call, r.candidate_ns_per_call), (250000, 200000)
            )

    def test_challenge_batches(self):
        base = self.sample["traces"][self.key]
        source = base["batches"]
        self.assertEqual(source[0]["name"], plan.GGML)
        for label, altered in (
            ("name", [{**source[0], "name": ROW}, *source[1:]]),
            ("completed", [{**source[0], "completed": 0}, *source[1:]]),
            ("calibration", [*source[:4], *source[6:]]),
            ("warmup", [*source[:20], *source[22:]]),
            ("duplicate", [*source, *source[-2:]]),
            ("missing", source[:-1]),
            ("reordered", [*source[:-2], *source[-2:][::-1]]),
            ("elapsed", [*source[:-1], {**source[-1], "elapsed_ns": 580021}]),
            ("unaccounted", [{**source[0], "elapsed_ns": 10**10}, *source[1:]]),
        ):
            with self.subTest(label=label), self.assertRaises(ValueError):
                traces = self.sample["traces"] | {self.key: base | {"batches": altered}}
                self.replay(self.sample | {"traces": traces})

    def test_challenge_origins(self):
        for fault in (
            "layout",
            "selection",
            "copy",
            "reused",
            "control",
            "fixture",
            "hardware",
            "binary",
            "order",
            "statistics",
            "revision",
            "changed",
            "cpu",
            "duration",
            "busy",
            "utc",
            "thread",
            "overspent",
            "host",
        ):
            m = deepcopy(self.sample)
            t = m["traces"][self.key]
            if fault == "layout":
                t["timer"] = COPIES["alt-s11"]
            elif fault == "selection":
                t["selected"][plan.GGML] = t["timer"]
            elif fault == "copy":
                t["selected"][MASKED] = COPIES["main-s47"]
            elif fault == "reused":
                m["copies"]["alt-s29"] = COPIES["main-s11"]
            elif fault == "control":
                m["controls"]["main-s11"].pop()
            elif fault == "fixture":
                m["inputs"]["dense-s11"]["offset"] = False
            elif fault == "hardware":
                m["hardware"]["stepping"] = "1"
            elif fault == "binary":
                m["libraries"][str(plan.CPU)]["text"] = "different symbol"
            elif fault == "order":
                m["runs"] = dict(reversed(list(m["runs"].items())))
            elif fault == "statistics":
                m["runs"][self.key]["bootstrap_95"][1] += 0.01
            elif fault == "revision":
                m["revision"] = "b" * 40
            elif fault == "changed":
                m["changes"] = "M build recipe"
            elif fault == "cpu":
                m["cpu"] = 14
            elif fault == "duration":
                m["cpu_ticks_total_busy"]["cpu7"][0] = 900
            elif fault == "busy":
                m["cpu_ticks_total_busy"]["cpu11"][1] = 0
            elif fault == "utc":
                m["utc_start_ns"] -= 1
            elif fault == "thread":
                m["thread_cpu_ns"] = 1
            elif fault == "overspent":
                m["thread_cpu_ns"] = 12 * 10**9
            elif fault == "host":
                m["windows"][0]["wait_ns"] = 10**9
            with self.subTest(fault=fault), self.assertRaises(ValueError):
                self.replay(m)
        name = self.key + ".csv"
        with self.assertRaisesRegex(ValueError, "randomized order"):
            files = self.files.copy()
            row = files[name].splitlines()[1]
            original = row.split(b",")[-2]
            other = (
                plan.GGML.encode() if original == MASKED.encode() else MASKED.encode()
            )
            files[name] = files[name].replace(row, row.replace(original, other), 1)
            self.replay(self.sample, files)

    def test_exclusions(self):
        busy = {
            "ticks": 100,
            "sibling": 0.0,
            "peak": 0.72,
            "foreign": 0.8,
            "elapsed_ns": 10**9,
            "wait_ns": 0,
        }
        a = {"part": 0, "try": 0, "reason": f"competing CPU activity in window: {busy}"}
        b = {"part": 0, "try": 1, "reason": "CPU tick discrepancy cpu1 91 1000000000"}
        activity_check.exclusions(105, [a, b])
        for invalid in (
            {},
            "",
            [b],
            [a, a],
            [a | {"try": False}],
            [a | {"part": 105}],
            [a | {"reason": "competing CPU activity: slow measured time"}],
            [a | {"reason": None}],
            [a | {"reason": "CPU tick discrepancy cpu01 91 1000000000"}],
            [a | {"reason": a["reason"].replace("0.72", "0.705")}],
            [a | {"reason": a["reason"].replace("0.8", "1e999")}],
            [a | {"reason": a["reason"].replace("0.8", "23.0")}],
            [a, b | {"reason": "CPU tick discrepancy cpu1 92 1000000000"}],
            [a | {"reason": f"measuring thread contention in window: {busy}"}],
        ):
            with self.assertRaisesRegex(ValueError, "trial exclusion"):
                activity_check.exclusions(105, invalid)
        with self.assertRaisesRegex(ValueError, "CPU tick discrepancy"):
            activity_check.check_host(
                {"cpu": 11, "activity": busy, "cpu_ticks_total_busy": {"cpu7": [91, 0]}}
            )

    def test_fresh_series(self):
        with (
            tempfile.TemporaryDirectory() as where,
            patch.object(sys, "argv", ["row_study.py", "--series", "--cpu", "11"]),
            patch.object(plan, "output", return_value=Path(where) / "row-study"),
            patch.object(parts, "run", return_value=True) as run,
        ):
            driver.main()
            with self.assertRaises(FileExistsError):
                driver.main()
            run.assert_called_once()
        for key in ("LD_PRELOAD", "LD_AUDIT"):
            with (
                patch.dict(os.environ, {key: "example"}),
                self.assertRaisesRegex(ValueError, "loader"),
            ):
                driver.check_machine(11)

    def test_session_order(self):
        def run(accepted, previous=0, seen=()):
            with (
                patch.object(plan, "schedule", return_value=[()] * len(accepted)),
                patch.object(parts, "load_parts", return_value=(accepted, [])),
            ):
                return read.series("path", 11, self.identity, previous, set(seen))

        a = (["a"], 100, 200, {"a"})
        b = (["b"], 200, 300, {"b"})
        self.assertEqual(run([a, b]), (["a", "b"], [], 300))
        with self.assertRaisesRegex(ValueError, "overlapping"):
            run([b, a])
        with self.assertRaisesRegex(ValueError, "overlapping"):
            run([b], 201)
        with self.assertRaisesRegex(ValueError, "repeated"):
            run([b], 200, ["b"])

    def test_decisions(self):
        base = self.replay(self.sample)[0]
        rows = [
            base._replace(cpu=cpu, part=i, **cell._asdict())
            for cpu in plan.CPUS
            for i, part in enumerate(plan.schedule(cpu))
            for cell in part
        ]
        result = report.analyze(rows)
        self.assertEqual(len(result), 280)
        self.assertEqual(set(report.field_wins(result)), set(CASES))
        for invalid in (
            rows[:-1],
            [*rows, rows[0]],
            rows[:-1] + [rows[-1]._replace(candidate="packed_flush")],
        ):
            with self.assertRaises(ValueError):
                report.analyze(invalid)
        rows[0] = rows[0]._replace(low=1.0)
        result = report.analyze(rows)
        self.assertEqual(result[0].decision, "inconclusive")
        self.assertEqual(report.field_wins(result), list(CASES[1:]))
        rows = [
            r._replace(low=0.8, high=0.95, ratio=0.9)
            if r.case in ("first", "spread")
            else r
            for r in rows
        ]
        result = report.analyze(rows)
        self.assertEqual({r.decision for r in result if r.case == "spread"}, {"loss"})
        i = next(i for i, r in enumerate(rows) if r.case == "first")
        rows[i] = rows[i]._replace(low=1.4, high=1.6, ratio=1.5)
        contrasts = list(report.contrasts(reversed(rows)))
        self.assertEqual(len(contrasts), 10)
        self.assertEqual(contrasts[0][:3], ("first", "last", "ratio"))
        self.assertEqual(
            [sum(v > 0 for v in d) for *_, d in contrasts],
            [1, 0, 0, 0, 0, 12, 0, 0, 0, 0],
        )

    def test_wrong_writer(self):
        c = plan.schedule(11)[0][0]
        data = driver.Input(c.case, c.seed)
        s = trial.Session.__new__(trial.Session)
        s.metadata = {"runs": {}}
        s.exploratory = False
        clock = Clock(c, data)
        write = clock.measure

        def wrong(*args, **kwargs):
            result = write(*args, **kwargs)
            ct.memset(data.dst.ptr, 0, 2 * data.n)
            return result

        with (
            patch.object(clock, "measure", wrong),
            self.assertRaisesRegex(ValueError, "in preflight"),
        ):
            driver.measure(s, c, data, clock, COPIES)

    def test_buffer_identity_before_and_after_dispatch(self):
        c = plan.schedule(11)[0][0]._replace(case="first")
        other = driver.Input("last", c.seed)

        def change(data, field, fault, *args, **kwargs):
            buf = getattr(data, field)
            if fault == "pointer":
                buf.ptr = getattr(other, field).ptr
            elif fault == "extent":
                buf.view = buf.view[:-1]
            else:
                setattr(data, field, getattr(other, field))

        for field, role in (("src", "source"), ("dst", "destination")):
            for fault, error in (
                ("pointer", f"row {role} pointer differs from view"),
                ("extent", f"invalid row {role} extent"),
                ("buffer", "row storage changed"),
            ):
                for phase in ("before", "after"):
                    data = driver.Input("first", c.seed)
                    self.assertEqual(data.expected, other.expected)
                    clock = Clock(c, data)
                    swap = partial(change, data, field, fault)
                    with (
                        self.subTest(field=field, fault=fault, phase=phase),
                        patch.object(clock, "measure", side_effect=swap) as call,
                    ):
                        if phase == "before":
                            swap()
                        with self.assertRaisesRegex(ValueError, error):
                            data.run(clock, MASKED, 3)
                        self.assertEqual(call.call_count, int(phase == "after"))

    def test_wrong_workload_rejected_before_dispatch(self):
        c = plan.schedule(11)[0][0]._replace(case="first")
        session = trial.Session.__new__(trial.Session)
        session.metadata = {"runs": {}}
        first = driver.Input("first", c.seed)
        last = driver.Input("last", c.seed)
        clock = Clock(c, first)
        with self.assertRaisesRegex(ValueError, "first BF16 mismatch in input_sha256"):
            driver.measure(session, c, last, clock, COPIES)
        first.tag = last.tag
        with self.assertRaisesRegex(ValueError, "wrong row source tag"):
            driver.measure(session, c, first, clock, COPIES)
        first.n -= 1
        with self.assertRaisesRegex(ValueError, "row length changed"):
            first.run(clock, MASKED, 3)
        self.assertEqual(clock.calls, 0)

    def test_equal_output_swap_in_archive(self):
        part, cell = next(
            (i, group[0])
            for i, group in enumerate(plan.schedule(11))
            if group[0].case == "first"
        )
        with tempfile.TemporaryDirectory() as folder:
            m, files, _ = fake_part(Path(folder), part)
        self.assertEqual(len(self.replay(m, files, part)), 24)
        batches = m["traces"][cell.key]["batches"]
        for index, name in (
            (0, "last"),
            (2, "group"),
            (6, "all"),
            (10, "spread"),
            (-1, "same"),
        ):
            with (
                self.subTest(index=index, case=name),
                patch.dict(batches[index], source_tag=source_tag(name, cell.seed)),
                self.assertRaisesRegex(ValueError, "receipt mismatch in source_tag"),
            ):
                self.replay(m, files, part)
