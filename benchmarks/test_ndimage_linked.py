"""Replay a synthetic image-study part without importing scientific packages."""

import gzip
import json
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import ndimage_linked as driver
import ndimage_linked_evidence as reader
import ndimage_refusal as refusal
import paired_evidence as paired
import study_fixture
from scipy_ndimage import plan, visits
from scipy_ndimage.scenes import SCENES
from trial import digest

PART = next(
    i
    for i, p in enumerate(plan.schedule(11))
    if p[0] == plan.Cell("ssimcamera", "main", 11, "wheel", "checked")
)
CELLS = plan.schedule(11)[PART]
# Scalars from the stock wheel for the three planned camera perturbations.
SCORES = {11: "e2fc722982c9ea3f", 29: "82884cc849c5ea3f", 47: "3ef5f17e4ac6ea3f"}


class Clock:
    CLOCK_MONOTONIC_RAW = 1

    def __init__(self):
        self.now = 0
        self.name = ""
        self.calls = 0

    def clock_gettime_ns(self, clock):
        if clock != 1:
            raise ValueError("wrong clock")
        return self.now

    def call(self):
        self.now += 100_000 if self.name == "checked-main" else 200_000
        self.calls += 1

    def bind(self, name, copy):
        def select():
            self.name = name

        def check():
            if self.name != name:
                raise ValueError("wrong arm")

        return SimpleNamespace(
            name=name,
            checked=name == "checked-main",
            lib=self,
            copy_id=lambda: copy,
            select=select,
            check=check,
        )


class Trace:
    def __init__(self, clock, rows):
        self.clock = clock
        self.per_call = visits.counts(rows)

    def reset(self):
        self.clock.calls = 0

    def finish(self, reps):
        if self.clock.calls != reps or self.clock.name != "checked-main":
            raise ValueError("miscounted calls")
        return self.per_call.repeated(reps)


def fake(where, *, bad=None):
    fixture = plan.fixture()
    copies = {k: digest(k.encode()) for k in plan.copy_keys(CELLS)}
    session, m, identity = study_fixture.session(
        where, PART, plan, plan.libraries(fixture), copies, plan.controls(CELLS)
    )
    m["utc_end_ns"] = m["utc_start_ns"] + m["activity"]["elapsed_ns"]
    meter = Clock()
    bindings = {k: meter.bind(k.rsplit("-s", 1)[0], v) for k, v in copies.items()}
    for c in CELLS:
        entry = fixture["inputs"][c.fixture]
        m["inputs"][c.fixture] = entry
        raw = bytes.fromhex(SCORES[c.seed])

        def call(raw=raw):
            meter.call()
            return raw[::-1] if bad == "output" else raw

        if bad == "copy":
            bindings[c.link("checked")] = bindings[CELLS[1].link("checked")]
        if bad == "arm":
            bindings[c.link("checked")] = bindings[c.link("wheel")]
        work = SimpleNamespace(
            spec=SCENES[c.case],
            call=call,
            encode=bytes,
            digest=lambda entry=entry: (
                "wrong" if bad == "input" else entry["input_sha256"]
            ),
        )
        with patch.object(driver, "time", meter), patch.object(driver, "Trace", Trace):
            m["traces"][c.key] = driver.measure(
                session, c, work, raw, entry, bindings, copies
            )
    data = {p.stem: gzip.decompress(p.read_bytes()) for p in where.glob("*.csv.gz")}
    return m, data, identity


class LinkedFilters(unittest.TestCase):
    def test_original_clock_refusal(self):
        m = {
            "status": "excluded",
            "reason": "inconsistent end time",
            "utc_start_ns": 1798284830587047070,
            "activity": {"elapsed_ns": 2413925634},
            "utc_end": "2026-12-26T11:33:52Z",
        }
        refusal.check_refusal(m)
        for change in (
            {"status": "complete"},
            {"reason": "CPU tick discrepancy"},
            {"utc_end": "2026-12-26T11:33:53Z"},
            {"utc_start_ns": 1798284830586047070},
            {"activity": {"elapsed_ns": 2412925634}},
        ):
            with (
                self.subTest(change=change),
                self.assertRaisesRegex(ValueError, "wrong terminal"),
            ):
                refusal.check_refusal(m | change)

    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as folder:
            cls.sample, cls.files, cls.identity = fake(Path(folder))

    def replay(self, m):
        data = self.files | {"manifest.json": json.dumps(m).encode()}
        with patch.object(paired, "HARDWARE", paired.checksum({})):
            return reader.replay(data, 11, PART, self.identity)[0]

    def test_schedule(self):
        parts = plan.schedule(11)
        cells = [c for p in parts for c in p]
        self.assertEqual((len(parts), len(cells), len(plan.targets())), (101, 498, 83))
        self.assertEqual(sum(len(p) == 33 for p in parts), 2)
        self.assertEqual({len(p) for p in parts}, {3, 18, 33})
        self.assertEqual(cells[::-1], [c for p in plan.schedule(14) for c in p])
        self.assertEqual(len({c.key for c in cells}), 498)
        self.assertEqual({c.case for c in cells if c.candidate == "repeat"}, {"spots"})
        self.assertEqual(plan.original("repeat-reverse"), "clang-reverse")
        self.assertEqual(len({c for c in cells if c.baseline == "wheel"}), 14 * 2 * 3)
        for p in parts:
            self.assertEqual(len(plan.copy_keys(p)), len(plan.images(p)) * 3)
            self.assertEqual(
                set(plan.controls(p)),
                {k for k in plan.copy_keys(p) if k.startswith("checked-")},
            )

    def test_costs(self):
        rows = self.replay(self.sample)
        self.assertEqual(len(rows), 3)
        for r in rows:
            self.assertEqual((r.repetitions, r.warmup_pairs, r.batches), (6, 6, 80))
            self.assertEqual((r.ratio, r.low, r.high), (2, 2, 2))
            self.assertEqual(
                (r.n, r.baseline_ns_per_call, r.candidate_ns_per_call),
                (512**2, 200000, 100000),
            )
        self.assertEqual(
            self.sample["traces"][CELLS[0].key]["batches"][1]["native"],
            [80, 80, 320, 0, 0],
        )

    def test_wrong_driver(self):
        for error in ("output", "input", "copy", "arm"):
            with (
                self.subTest(error=error),
                tempfile.TemporaryDirectory() as folder,
                self.assertRaises(ValueError),
            ):
                fake(Path(folder), bad=error)

    def test_wrong_native_batch(self):
        changes = [
            (1, "copy", "0" * 64),
            (1, "name", "wheel"),
            (0, "native", [0] * 5),
            (1, "ordinal", True),
            (1, "phase", "calibration"),
            (1, "repetitions", True),
            (1, "native", None),
            (79, "elapsed_ns", 42),
        ]
        for i in range(5):
            row = [80, 80, 320, 0, 0]
            row[i] += 1
            changes.append((1, "native", row))
        for i, key, value in changes:
            with self.subTest(i=i, key=key, value=value), self.assertRaises(ValueError):
                m = deepcopy(self.sample)
                m["traces"][CELLS[0].key]["batches"][i][key] = value
                self.replay(m)

    def test_wrong_part(self):
        c = CELLS[0]
        for key in (
            "controls",
            "copies",
            "inputs",
            "traces",
            "libraries",
            "fixture",
            "artifacts",
            "utc_end_ns",
        ):
            with self.subTest(key=key), self.assertRaises(ValueError):
                m = deepcopy(self.sample)
                m[key] = {}
                self.replay(m)
        m = deepcopy(self.sample)
        del m["utc_end_ns"]
        with self.assertRaisesRegex(ValueError, "manifest fields"):
            self.replay(m)
        m = deepcopy(self.sample)
        m["inputs"][c.fixture]["reference_sha256"] = m["inputs"][c.fixture][
            "output_sha256"
        ]
        with self.assertRaisesRegex(ValueError, "input records"):
            self.replay(m)
        m = deepcopy(self.sample)
        m["copies"][c.link("checked")] = m["copies"][c.link("wheel")]
        with self.assertRaisesRegex(ValueError, "fresh library"):
            self.replay(m)

    def test_wrong_fixture(self):
        for mutate in (
            lambda f: f["helpers"]["checked-main"]["calls"].clear(),
            lambda f: f["entries"]["checked-main"]["Py_UniformFilter1D"].__setitem__(
                0, 1
            ),
            lambda f: f["build"]["symbols"]["checked-main"][
                "NI_UniformFilter1D"
            ].__setitem__(0, 1),
            lambda f: f["inputs"]["ssimcoins-s29"]["counts"].__setitem__(1, 40 * 2),
            lambda f: f["boundaries"]["totals"].__setitem__("invalid", 1),
        ):
            with self.subTest(mutate=mutate), self.assertRaises(ValueError):
                f = deepcopy(plan.fixture())
                mutate(f)
                plan.validate(f)

    def test_complete_matrix(self):
        base = self.replay(self.sample)[0]
        rows = [
            base._replace(cpu=cpu, part=i, **c._asdict())
            for cpu in plan.CPUS
            for i, p in enumerate(plan.schedule(cpu))
            for c in p
        ]
        self.assertEqual(len(plan.analyze(rows)), 83)
        for broken in (
            rows[:-1],
            rows + [rows[0]],
            [r for r in rows if r.candidate != "repeat"],
        ):
            with self.assertRaises(ValueError):
                plan.analyze(broken)
