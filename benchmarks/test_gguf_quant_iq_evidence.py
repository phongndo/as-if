"""The study of the IQ types: a candidate that is stock again must never pass, and its cells follow the shared rules."""

import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import gguf_quant_evidence as evidence
import gguf_quant_time as driver
import test_gguf_quant_evidence as shared
from gguf_quant_time import (  # fmt: skip
    IQ_ARMS,
    IQ_CELLS,
    IQ_CLONES,
    IQ_NEW,
    IQ_PRIMARY,
    IQ_STOCK,
    ORDERS,
    PARTS,
    SEEDS,
)

gguf_quant, gguf_quant_iq = driver.gguf_quant, driver.gguf_quant_iq
PATCHED = set(gguf_quant_iq.FUNCTIONS)


def names(path):
    """What nm would say of a made-up program: its text is the list of its functions."""
    return set(Path(path).read_text().split())


class Built:
    """A made-up build folder with the records of both build scripts."""

    def __init__(self, folder):
        self.built, self.home = Path(folder, "built"), Path(folder, "home")
        (self.home / "iq").mkdir(parents=True)
        for name in ("build.sh", "lanes.patch", "clones.patch", "iq/build.sh", "iq/lanes.patch", "iq/clones.patch"):  # fmt: skip
            (self.home / name).write_text(name)
        for arm in gguf_quant_iq.ARMS:
            for link in ORDERS:
                functions = " ".join(PATCHED) if arm.startswith("iq-") else ""
                self.program(arm + link, f"{arm}{link} {functions}")
        for arm in ("lanes", "clones", "iq-lanes", "iq-clones"):
            (self.built / "src" / arm).mkdir(parents=True)
            (self.built / "src" / arm / "ggml-quants.c").write_text(arm)
        self.stamp()

    def program(self, name, text):
        (self.built / name).mkdir(parents=True, exist_ok=True)
        (self.built / name / "llama-quantize").write_text(text)

    def stamp(self):
        """What the two scripts do at their ends"""
        sha = gguf_quant.sha256
        for cc in gguf_quant.COMPILERS:
            k = [f"{sha(self.home / n)}  {n}\n" for n in ("build.sh", "lanes.patch", "clones.patch")]  # fmt: skip
            iq = [f"{sha(self.home / n)}  {n}\n" for n in ("iq/build.sh", "iq/lanes.patch", "iq/clones.patch")]  # fmt: skip
            for f in sorted(self.built.glob("*/llama-quantize")) + sorted(self.built.glob("src/*/*")):  # fmt: skip
                name = str(f.relative_to(self.built))
                if cc in name or "src/" in name:
                    (iq if "iq-" in name else k).append(f"{sha(f)}  {name}\n")
            (self.built / f"built-{cc}.txt").write_text("".join(k))
            iq.append(f"{sha(self.built / f'built-{cc}.txt')}  built-{cc}.txt\n")
            (self.built / f"built-iq-{cc}.txt").write_text("".join(iq))

    def check(self):
        with (
            mock.patch.object(gguf_quant, "SOURCES", self.home),
            mock.patch.object(gguf_quant_iq, "SOURCES", self.home / "iq"),
            mock.patch.object(gguf_quant_iq.really_new, "__defaults__", (names,)),
        ):
            return gguf_quant_iq.up_to_date(self.built)


class IQ(unittest.TestCase):
    def refused(self, spoil, why, stamp):
        with tempfile.TemporaryDirectory() as t, self.subTest(why):
            b = Built(t)
            self.assertIn("iq-lanes-gcc/llama-quantize", b.check())
            spoil(b)
            if stamp:
                b.stamp()
            with self.assertRaisesRegex(ValueError, why):
                b.check()

    def test_stock_is_no_candidate(self):
        """The defect that happened: a build failed, stock lay under the candidate's name, and equal bytes looked like a pass."""

        def copy(b):
            b.program(
                "iq-lanes-gcc", (b.built / "lanes-gcc/llama-quantize").read_text()
            )

        # The record of the build knows the copy, so only the comparison of the programs can see it
        self.refused(copy, "are the same program", stamp=True)
        # Another program without the functions of the patch, for example stock from another link
        self.refused(lambda b: b.program("iq-clones-clang", "stock again"), "has none of the functions", stamp=True)  # fmt: skip
        # A baseline that holds the patch would hide its gain
        self.refused(lambda b: b.program("lanes-gcc", "lanes " + " ".join(PATCHED)), "lanes-gcc has", stamp=True)  # fmt: skip
        self.refused(lambda b: (b.built / "src/iq-lanes/ggml-quants.c").write_text("lanes"), "changes nothing", stamp=True)  # fmt: skip

    def test_stale_build(self):
        for spoil, why in (
            (copy_of("iq-lanes-gcc", "lanes-gcc"), "is not the file"),
            (lambda b: (b.built / "built-iq-clang.txt").unlink(), "no .*built-iq-clang"),
            (lambda b: (b.home / "iq/lanes.patch").write_text("new"), "a source has changed"),
            (lambda b: (b.home / "iq/more.patch").write_text("new"), "a source has changed"),
            (built_again, "built-gcc.txt is not the file"),
            (by_release, "were built by release.sh"),
        ):  # fmt: skip
            self.refused(spoil, why, stamp=False)

    def test_a_record_goes_on_only_with_the_same_programs(self):
        now = {"model": "m", "matrix": "i", "small": "s", "programs": {IQ_NEW: "1"}, "files": {}}  # fmt: skip
        with tempfile.TemporaryDirectory() as t:
            path = Path(t, "files.json")
            self.assertEqual(gguf_quant_iq.resumed(now, path), now)
            for old, taken in (({}, True), ({"programs": {IQ_NEW: "2"}}, False), ({"small": "2"}, False)):  # fmt: skip
                saved = now | old | {"files": {"IQ3_S": {f"{IQ_NEW}-1": "x"}}}
                path.write_text(json.dumps(saved))
                self.assertEqual(gguf_quant_iq.resumed(now, path), saved if taken else now)  # fmt: skip

    def test_driver_checks_the_programs_first(self):
        with (
            mock.patch.object(gguf_quant_iq, "up_to_date", side_effect=StopIteration),
            mock.patch.object(driver, "quantize", side_effect=AssertionError),
            mock.patch("sys.argv", ["x", "--check", "--iq"]),
        ):
            self.assertRaises(StopIteration, driver.main)


def built_again(b):
    """The baselines have a new record, which is valid by itself. The candidates belong to the old one."""
    record = b.built / "built-gcc.txt"
    record.write_text(record.read_text() * 2)


def by_release(b):
    """The baselines have the options of a release, and the programs of the sessions had not."""
    for record in b.built.glob("built-gcc.txt"):
        lines = [f"{sha}  {n}\n" for n, sha in gguf_quant.sources().items() if "release" in n]  # fmt: skip
        record.write_text("".join(lines) + record.read_text())


def copy_of(to, name):
    return lambda b: b.program(to, (b.built / name / "llama-quantize").read_text())


class Cells(unittest.TestCase):
    """The cells of this study, with the archive helper of the shared reader's tests."""

    def setUp(self):
        self.reader = shared.Parts()
        self.reader.CELL = IQ_PRIMARY[0]

    def parts(self):
        return [shared.part(self.reader.CELL, i) for i in range(PARTS[self.reader.CELL])]  # fmt: skip

    def refused(self, change, why):
        found = self.parts()
        for m, _ in found:
            change(m)
        with self.assertRaisesRegex(ValueError, why):
            self.reader.read(found)

    def test_baseline(self):
        for cell in IQ_CELLS:
            self.reader.CELL = cell
            results = self.reader.read(self.parts())["results"]
            self.assertEqual(set(results), set(IQ_ARMS))
            self.assertNotIn("median_speedup", results[IQ_STOCK])
            for arm, want in ((IQ_NEW, 2), (IQ_CLONES, 3)):
                self.assertAlmostEqual(results[arm]["median_speedup"], want, 6)

    def test_two_equal_programs(self):
        def same(m):
            sha = m["libraries"][f"build/gguf-quant/{IQ_STOCK}/llama-quantize"][
                "sha256"
            ]
            m["libraries"][f"build/gguf-quant/{IQ_NEW}/llama-quantize"]["sha256"] = sha
            m["artifacts"][f"{IQ_NEW}/llama-quantize"] = sha

        self.refused(same, "two programs are equal")

    def test_committed_sources(self):
        for change in (
            lambda m: m["artifacts"].update({"iq/lanes.patch": "b" * 64}),
            lambda m: m["artifacts"].pop("iq/build.sh"),
            lambda m: m["artifacts"].update({"lanes.patch": "b" * 64}),
        ):
            self.refused(change, "committed sources")
        self.refused(lambda m: m["artifacts"].pop("built-gcc.txt"), "no list of the baselines")  # fmt: skip

    def test_a_build_with_the_options_of_a_release(self):
        """Both sessions of this study ran one build, which was made before release.sh."""
        self.refused(lambda m: m["artifacts"].update(gguf_quant.sources()), "[0-9] ?: built by release.sh")  # fmt: skip

    def test_the_quarter_model(self):
        self.refused(lambda m: m.update(model_sha256=driver.MODEL[1]), "another model")

    def test_losses(self):
        def medians(lost):
            rows = [{k: str(v) for k, v in r.items()} for _, part in self.parts() for r in part]  # fmt: skip
            for r in rows:
                if r["arm"] == IQ_NEW and (r["link"], int(r["seed"])) in lost:
                    r["ns"] = str(int(shared.IQ_SECONDS[IQ_STOCK] * 1.1e9))
            return evidence.pooled(self.reader.CELL, rows)[IQ_NEW]["cells"]

        one, other = {(ORDERS[0], SEEDS[0])}, {(ORDERS[1], SEEDS[2])}
        for sessions, want in (
            ((set(), set()), ""),
            ((one, set()), "accident"),
            ((one, other), "accident"),
            ((one | other, set()), "BLOCKS"),
        ):
            self.assertEqual(evidence.judge(self.reader.CELL, [medians(x) for x in sessions]), want)  # fmt: skip


if __name__ == "__main__":
    unittest.main()
