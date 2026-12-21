"""Require every benchmark test module to load and every test to pass once."""

import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Review changes to the suite explicitly. Discovery alone silently loses
# coverage if a module disappears or all its tests stop being collected.
MODULES = {
    "test_" + name
    for name in [
        "bfone_evidence",
        "cbrt_evidence",
        "ci",
        "cubic",
        "discover",
        "evidence",
        "explog_evidence",
        "greedy",
        "greedy_evidence",
        "hypot_evidence",
        "inference_wait",
        "nms_evidence",
        "pairs",
        "pass_integrity",
        "projection",
        "quotient_evidence",
        "readout_evidence",
        "record",
        "retained",
        "staged_evidence",
        "team",
        "team_evidence",
        "tiles_evidence",
        "trial",
    ]
}


def cases(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from cases(item)
        else:
            yield item.id()


class Complete(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.passed = []

    def addSuccess(self, test):
        self.passed.append(test.id())
        super().addSuccess(test)


def verify(suite, modules, stream=None):
    ids = list(cases(suite))
    if not ids or len(set(ids)) != len(ids):
        raise ValueError("no tests or duplicate test identity")
    loaded = {name.split(".", 1)[0] for name in ids}
    if loaded != modules:
        raise ValueError(f"test module coverage changed: {sorted(loaded ^ modules)}")
    result = unittest.TextTestRunner(
        resultclass=Complete, verbosity=2, stream=stream
    ).run(suite)
    if (
        not isinstance(result, Complete)
        or not result.wasSuccessful()
        or result.skipped
        or result.expectedFailures
        or result.testsRun != len(ids)
        or sorted(result.passed) != sorted(ids)
    ):
        raise ValueError("not every planned unit test passed exactly once")


def main():
    files = {p.stem for p in HERE.glob("test*.py")}
    if files != MODULES:
        raise ValueError(f"review changed unit test files: {sorted(files ^ MODULES)}")
    loader = unittest.TestLoader()
    suite = loader.discover(str(HERE))
    if loader.errors:
        raise ValueError("\n".join(map(str, loader.errors)))
    verify(suite, MODULES)
    print("Benchmark unit coverage complete")


if __name__ == "__main__":
    main()
