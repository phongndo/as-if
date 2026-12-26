"""Exercise the scene plan and result encodings without scientific packages."""

import struct
import unittest
from dataclasses import FrozenInstanceError, fields
from hashlib import sha256
from types import MappingProxyType
from unittest.mock import patch

from scipy_ndimage import repeated_pages, scatter_pages, scenes, snapshot_visits, visits


def chunks(spec):
    """Compute line-buffer visits, complete groups and all scalar lines."""
    entries = groups = tails = 0
    for axis in spec.axes * spec.passes:
        length = spec.shape[axis]
        lines = spec.units // length
        capacity = 256_000 // (8 * (length + spec.size - 1))
        step = 16 * ((capacity + 15) // 16) if capacity else 1
        for start in range(0, lines, step):
            g, t = divmod(min(step, lines - start), 16)
            entries += 1
            groups += g
            tails += t
    return entries, groups, tails


class FilterScenes(unittest.TestCase):
    def test_repeated_page_reference(self):
        # Direct convolution and a binary32 store between visits, independent
        # of the rational construction used with the linked extensions.
        row = [0.0] * 1024
        row[10] = 1.0
        for twice in (False, True):
            halo = row[1::-1] + row + row[:-3:-1]
            data = struct.pack(
                "=1024f", *(sum(halo[i : i + 5]) / 5 for i in range(1024))
            )
            self.assertEqual(
                repeated_pages.expected(twice), data + bytes(30 * 4096) + data
            )
            row = list(struct.unpack("=1024f", data))
            self.assertEqual(
                struct.unpack_from("=I", data, 14 * 4)[0], 0x3D23D70A if twice else 0
            )

    def test_scatter_pages_reference(self):
        # Independently check the page-aliasing strip criterion and last-writer
        # replay for all four vertical scatter shapes without SciPy or mmap.
        clipped = []
        for case in scatter_pages.CASES:
            gap, row = min(
                (1 + (d * case.width - 1) % scatter_pages.P, d)
                for d in range(1, case.height)
            )
            self.assertEqual((gap, row), (case.gap, case.row))
            self.assertEqual(snapshot_visits.width(case.height, case.width), gap)
            stock = scatter_pages.expected(case)

            def replay(strip, *, clip=True, case=case):
                src = list(
                    struct.unpack(
                        f"={case.height * case.width}I", scatter_pages.labels(case)
                    )
                )
                words = src.copy()
                cap = case.capacity if clip else case.width
                for start in range(0, case.width, cap):
                    end = min(start + cap, case.width)
                    for col in range(start, end, strip):
                        stop = min(col + strip, end)
                        for r in range(case.height):
                            for c in range(col, stop):
                                idx = r * case.width + c
                                val = src[idx]
                                if 0 <= idx < scatter_pages.P:
                                    words[idx] = words[idx + case.offset] = val
                                elif case.offset <= idx < case.offset + scatter_pages.P:
                                    words[idx - case.offset] = words[idx] = val
                                else:
                                    words[idx] = val
                return struct.pack(f"={len(words)}I", *words)

            self.assertEqual(replay(gap), stock)
            trial = replay(gap + 1)
            self.assertEqual(trial, scatter_pages.expected(case, gap + 1))
            before = memoryview(stock).cast("I")[: scatter_pages.P]
            after = memoryview(trial).cast("I")[: scatter_pages.P]
            clipped.append(sum(a != b for a, b in zip(before, after, strict=True)))
        self.assertEqual(tuple(clipped), (512, 204, 341, 0))
        last = scatter_pages.CASES[-1]
        stock_u = scatter_pages.expected(last, clip=False)
        trial_u = scatter_pages.expected(last, last.gap + 1, clip=False)
        before_u = memoryview(stock_u).cast("I")[: scatter_pages.P]
        after_u = memoryview(trial_u).cast("I")[: scatter_pages.P]
        self.assertEqual(sum(a != b for a, b in zip(before_u, after_u, strict=True)), 3)

    def test_snapshot_visits(self):
        self.assertEqual(snapshot_visits.width(1, 1025), 1025)
        self.assertEqual(snapshot_visits.width(32, 1024), 1024)
        self.assertEqual(snapshot_visits.width(32, 1025), 1)
        self.assertEqual(snapshot_visits.width(32, 1028), 4)
        self.assertEqual(snapshot_visits.width(32, 1537), 2)
        self.assertEqual(snapshot_visits.width(128, 1280), 256)

        # Nearest-mode in-place (32, 1024) falls back to two stock visits and
        # keeps same_base=1 on both visits.
        near = scenes.Scene((32, 1024), (1,), 5, 1, "line")
        steps = snapshot_visits.predict(near, fallback=True, inplace=True)
        self.assertEqual(
            steps,
            (
                snapshot_visits.Visit(1, 1024, 32, 5, 31, 0, 31, 0, 0, 1),
                snapshot_visits.Visit(1, 1024, 32, 5, 31, 31, 1, 0, 0, 1),
            ),
        )
        summary = snapshot_visits.counts(steps)
        self.assertEqual(summary, (2, 0, 32 * 1024, 0, 0))
        summary.check([6, 0, 3 * 32 * 1024, 0, 0], 3)
        for bad in (
            [6, 1, 3 * 32 * 1024, 0, 0],
            [6, 0, 3 * 32 * 1024, 0, 1],
            [6, 0, 3 * 32 * 1024, 0, False],
        ):
            with self.assertRaisesRegex(ValueError, "snapshot visit"):
                summary.check(bad, 3)

        # 3D rgb and long fallback scenes stay on the stock path; 2D eligible
        # scenes use fast visits with bounded copy counts.
        self.assertEqual(
            snapshot_visits.counts(snapshot_visits.predict(scenes.SCENES["rgb"])).fast,
            0,
        )
        self.assertEqual(
            snapshot_visits.counts(
                snapshot_visits.predict(scenes.SCENES["fallback"])
            ).fast,
            0,
        )
        chart = snapshot_visits.predict(scenes.SCENES["chart"])
        chart_counts = snapshot_visits.counts(chart)
        self.assertEqual(chart_counts.visits, chart_counts.fast)
        self.assertEqual(chart_counts.pixels, 2 * 1080 * 1920)
        self.assertGreater(chart_counts.copies, 0)

    def test_plan(self):
        expected = {
            "chart": ((1080, 1920), "uniform", 5, (128, 187, 8)),
            "spots": ((2000, 2000), "uniform", 5, (250, 250, 0)),
            "label": ((2000, 2000), "label", 5, (250, 250, 0)),
            "short15": ((15, 100), "line", 5, (1, 0, 15)),
            "tail17": ((17, 100), "line", 5, (1, 1, 1)),
            "fit": ((16, 31996), "line", 5, (1, 1, 0)),
            "fallback": ((16, 31997), "line", 5, (16, 0, 16)),
            "small64": ((64, 64), "line", 3, (1, 4, 0)),
            "rgb": ((300, 300, 3), "line", 3, (9, 56, 4)),
            "minimum": ((64, 64), "minimum", 3, (0, 0, 0)),
            "camera": ((512, 512), "uniform", 5, (16, 64, 0)),
            "coins": ((303, 384), "uniform", 5, (8, 42, 15)),
            "ssimcamera": ((512, 512), "ssim", 7, (80, 320, 0)),
            "ssimcoins": ((303, 384), "ssim", 7, (40, 210, 75)),
        }
        self.assertEqual(scenes.SEEDS, (11, 29, 47))
        self.assertIsInstance(scenes.SCENES, MappingProxyType)
        self.assertEqual(tuple(scenes.SCENES), tuple(expected))
        for name, (shape, kind, size, want) in expected.items():
            spec = scenes.SCENES[name]
            with self.subTest(name=name):
                self.assertEqual(
                    (spec.shape, spec.kind, spec.size), (shape, kind, size)
                )
                self.assertEqual(
                    spec.axes, {"minimum": (), "line": (1,)}.get(kind, (0, 1))
                )
                self.assertEqual(spec.passes, 5 if kind == "ssim" else 1)
                self.assertEqual(chunks(spec), want)
                measured = visits.counts(visits.predict(spec))
                calls = 0 if name == "fallback" else want[0]
                self.assertEqual(tuple(measured), (want[0], calls, *want[1:], 0))
        for field in fields(scenes.Scene):
            with self.assertRaises(FrozenInstanceError):
                setattr(scenes.SCENES["chart"], field.name, None)

    def test_trace_repeats(self):
        chart = visits.predict(scenes.SCENES["chart"])
        self.assertTrue(all(v.axis == v.inplace == 0 for v in chart[:60]))
        self.assertTrue(all(v.axis == v.inplace == 1 for v in chart[60:]))
        self.assertEqual(chart[-1], (1, 1920, 5, 1080, 16, 1072, 8, 1, 0, 1))
        events = visits.counts(chart)
        seen = [384, 384, 561, 24, 0]
        events.check(seen, 3)
        for i in range(len(seen)):
            bad = seen.copy()
            bad[i] += 1
            with self.assertRaisesRegex(ValueError, "native visit"):
                events.check(bad, 3)
        for bad in ([*seen[:-1], False], [], seen + [1]):
            with self.assertRaisesRegex(ValueError, "native visit"):
                events.check(bad, 3)
        with self.assertRaisesRegex(ValueError, "native visit"):
            events.check(seen, 2)
        # With 15 lines the scalar code alone produces all of the answers.
        s = scenes.SCENES["short15"]
        seen = visits.counts(visits.predict(s, scalar=True))
        self.assertEqual(seen, (1, 0, 0, 15, 0))
        with self.assertRaisesRegex(ValueError, "native visit"):
            visits.counts(visits.predict(s)).check(seen, 1)

    def test_reject_unplanned(self):
        for args in (("other", 11), ("chart", 12), ("coins", False)):
            with self.assertRaisesRegex(ValueError, "unplanned"):
                scenes.make(*args)
        with patch.object(scenes, "files") as root:
            bundled = root.return_value.joinpath.return_value
            bundled.read_bytes.return_value = b"wrong picture"
            with self.assertRaisesRegex(ValueError, "unexpected packaged"):
                scenes._photo("camera", None)
            bundled.read_bytes.side_effect = FileNotFoundError
            with self.assertRaises(FileNotFoundError):
                scenes._photo("camera", None)

    def test_pixels(self):
        raw = bytearray(struct.pack("<4I", 0, 0x80000000, 1, 0x3F800000))
        pixels = memoryview(raw).cast("f", shape=(2, 2))
        spec = scenes.Scene((2, 2), (0, 1), 5, 1, "uniform")
        case = scenes.Workload(spec, (pixels,), lambda: pixels)
        self.assertEqual(case.encode(case.call()), raw)
        self.assertEqual(case.digest(), sha256(raw).hexdigest())
        for wrong in (raw, pixels[::2], memoryview(raw).cast("f"), None):
            with self.assertRaises(ValueError):
                case.encode(wrong)

    def test_labels(self):
        raw = struct.pack("<4i", 1, 0, 0, 2)
        ids = memoryview(raw).cast("i", shape=(2, 2))
        case = scenes.Workload(
            scenes.Scene((2, 2), (0, 1), 5, 1, "label"), (), lambda: None
        )
        self.assertEqual(case.encode((ids, 2)), raw + struct.pack("<Q", 2))
        for bad in (ids, (ids,), (raw, 2), (ids, False), (ids, -1), (ids, 5)):
            with self.assertRaises(ValueError):
                case.encode(bad)

    def test_ssim(self):
        raw = bytearray(struct.pack("<2f", 0.25, 0.5))
        x = memoryview(raw).cast("f", shape=(1, 2))
        y = memoryview(raw[::-1]).cast("f", shape=(1, 2))
        spec = scenes.Scene((1, 2), (0, 1), 7, 5, "ssim")
        case = scenes.Workload(spec, (x, y), lambda: None)
        self.assertEqual(case.digest(), sha256(raw + raw[::-1]).hexdigest())
        before = case.digest()
        y[0, 1] = 0.25
        self.assertNotEqual(case.digest(), before)
        scalar = memoryview(struct.pack("<Q", 0x3FE0000000000001))
        self.assertEqual(case.encode(scalar.cast("d", shape=())), scalar.tobytes())
        for wrong in (x, scalar.cast("d"), scalar[:4].cast("f", shape=())):
            with self.assertRaises(ValueError):
                case.encode(wrong)
