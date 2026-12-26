"""The times without the options of Nix's compilers: complete, and quoted on the page as they are."""

import copy
import json
import unittest

import hardening_evidence as evidence

PAGE = evidence.RECORD.parents[2] / "docs/accumulate.md"


class Accumulate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads(evidence.RECORD.read_text())

    def damaged(self):
        """A copy of the runs, and the record that holds it."""
        record = copy.deepcopy(
            {
                "studies": {
                    "numpy_accumulate": self.record["studies"]["numpy_accumulate"]
                }
            }
        )
        return record["studies"]["numpy_accumulate"]["runs"], record

    def on_the_page(self, record):
        return evidence.sentences(evidence.runs(record)) in " ".join(
            PAGE.read_text().split()
        )

    def scale(self, runs, name, arm, factor):
        for run in runs:
            for times in run["cells"].get(name, {"ns": {}})["ns"].values():
                times[arm] = [round(factor * v) for v in times[arm]]

    def test_the_page_has_the_computed_numbers(self):
        self.assertTrue(self.on_the_page(self.record))

    def test_other_times_give_another_page(self):
        for name, arm, factor in (
            ("cumsum-2x1000", "lanes bare", 1.02),
            ("add-i4-100x40-back2", "register hard", 1.01),
            # Keep the exception but change its size.
            (evidence.HALF, "both bare", 0.90),
        ):
            with self.subTest(name):
                runs, record = self.damaged()
                self.scale(runs, name, arm, factor)
                self.assertFalse(self.on_the_page(record))

    def test_a_sentence_that_is_no_longer_true(self):
        for name, arm, factor in (
            ("cumsum-1000x1000", "lanes bare", 1.2),  # another call changes most
            (
                "add-i1-400x47-back1",
                "both bare",
                0.8,
            ),  # a loss goes away, which is a larger change too
            ("add-i4-100x32-back1", "lanes bare", 0.975),  # a loss goes away
            ("frame-cumsum-narrow", "lanes bare", 1.065),  # a new loss
            ("add-i4-100x40-back2", "both bare", 0.955),  # the loss no longer grows
            ("cumprod-1000x32", "both bare", 1.08),  # a gain does not rise
            (evidence.HALF, "both bare", 1.15),  # the exception is none
        ):
            with self.subTest(name), self.assertRaises(ValueError):
                runs, record = self.damaged()
                self.scale(runs, name, arm, factor)
                evidence.sentences(evidence.runs(record))

    def test_what_is_missing(self):
        def drop_run(runs):
            runs.pop()

        def drop_call(runs):
            del runs[0]["cells"]["cumsum-1000x1000"]

        def drop_repeat(runs):
            del runs[2]["cells"]["kept-small-3x3"]

        def drop_seed(runs):
            del runs[1]["cells"]["cumsum-2x1000"]["ns"]["29"]

        def drop_arm(runs):
            del runs[2]["cells"]["cumsum-2x1000"]["ns"]["29"]["both bare"]

        def drop_time(runs):
            runs[0]["cells"]["cumsum-2x1000"]["ns"]["29"]["both bare"].pop()

        def one_file_twice(runs):
            runs[2]["libraries"]["both bare"] = runs[2]["libraries"]["both hard"]

        def another_file(runs):
            runs[1]["libraries"]["both bare"] = "0" * 64

        def skipped(runs):
            runs[0]["skipped"].append(["cumsum-2x1000", 29])

        for damage in (
            drop_run,
            drop_call,
            drop_repeat,
            drop_seed,
            drop_arm,
            drop_time,
            one_file_twice,
            another_file,
            skipped,
        ):
            with self.subTest(damage.__name__), self.assertRaises(ValueError):
                runs, record = self.damaged()
                damage(runs)
                evidence.runs(record)

    def test_no_local_path(self):
        self.assertNotIn("/home/", json.dumps(self.record))


if __name__ == "__main__":
    unittest.main()
