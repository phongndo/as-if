"""Mutate the original CPU study in memory without loading its binaries."""

import json
import unittest
from pathlib import Path
from unittest.mock import patch

import evidence
from record import check_build, load, validate

ROOT = Path(__file__).with_name("evidence")


def manifest(name):
    return json.loads(load(ROOT / f"{name}.tar.gz")["manifest.json"])


class FirstStudyTests(unittest.TestCase):
    def test_builds(self):
        # Check all families, including the single-layout matrix control.
        digests, binaries = {}, {}
        planned = evidence.schedule()
        self.assertEqual(len(planned), 26)
        self.assertEqual(sum(map(len, planned.values())), 1137)
        for name, expected in planned.items():
            m = manifest(name)
            check_build(m)
            evidence.check_suite(name, expected, m, digests, binaries)
            path, entry = next(iter(m["libraries"].items()))
            for change in (
                {},
                {k: v for k, v in m["libraries"].items() if k != path},
                m["libraries"] | {"extra": entry},
                m["libraries"] | {path: entry | {"sha256": "0" * 64}},
                m["libraries"] | {path: entry | {"text": "changed"}},
            ):
                with (
                    self.subTest(name=name),
                    self.assertRaisesRegex(ValueError, "build records"),
                ):
                    evidence.check_suite(
                        name, expected, m | {"libraries": change}, {}, {}
                    )
        evidence.check_data(digests)
        key = next(iter(digests))
        src, dst = digests[key]
        for pair in (("0" * 64, dst), (src, "0" * 64)):
            with self.assertRaisesRegex(ValueError, "input or output"):
                evidence.check_data(digests | {key: pair})

    def test_artifacts(self):
        for name in ("root-dynamic", "odd-hot"):
            expected = evidence.schedule()[name]
            m = manifest(name)
            artifacts = m.pop("artifacts")
            for change in (
                {},
                {"artifacts": {}},
                {"artifacts": artifacts | {"AsIf.so": "0" * 64}},
                {"artifacts": artifacts | {"extra.o": "a" * 64}},
            ):
                with self.assertRaisesRegex(ValueError, "build records"):
                    evidence.check_suite(name, expected, m | change, {}, {})

    def test_plan(self):
        rows = [p for p in evidence.plans() if p[0] != "bf16-stream"]
        with (
            patch.object(evidence, "plans", return_value=rows),
            self.assertRaisesRegex(ValueError, "study plan"),
        ):
            evidence.schedule()

    def test_record_format(self):
        # Filtering by symbol can leave an empty listing.
        lib = {"sha256": "a" * 64, "text": ""}
        check_build({"libraries": {"lib": lib}})
        for libraries in (
            {},
            {"lib": {"text": ""}},
            {"lib": lib | {"sha256": None}},
            {"lib": lib | {"sha256": "0" * 63}},
            {"lib": lib | {"sha256": "g" * 64}},
        ):
            with self.assertRaisesRegex(ValueError, "library"):
                check_build({"libraries": libraries})
        for artifacts in ({}, {"test.o": None}, {"test.o": "0" * 63}):
            with self.assertRaisesRegex(ValueError, "artifact"):
                check_build({"libraries": {"lib": lib}, "artifacts": artifacts})

    def test_manifest(self):
        files = load(ROOT / "smol.tar.gz")
        original = files["manifest.json"]
        m = json.loads(original)
        self.assertEqual(len(m["libraries"]), 6)
        files["manifest.json"] = json.dumps(m | {"libraries": {}}).encode()
        with self.assertRaisesRegex(ValueError, "missing library"):
            validate(files)
        files["manifest.json"] = original.replace(b"{", b'{"libraries":{},', 1)
        with self.assertRaisesRegex(ValueError, "duplicate manifest"):
            validate(files)
