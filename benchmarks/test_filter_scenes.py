"""Exercise the scene plan and result encodings without scientific packages."""

import struct
import unittest
from dataclasses import FrozenInstanceError, fields
from hashlib import sha256
from types import MappingProxyType
from unittest.mock import patch

from scipy_ndimage import repeated_pages, scenes, visits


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
