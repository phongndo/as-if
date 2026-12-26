"""Require every benchmark test module to load and every test to pass once."""

import argparse
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent

# Explicit names catch a removed class inside an otherwise healthy
# module. Updates to the inventory should be reviewed with the tests.
INVENTORY = HERE.joinpath("tests.txt").read_text().splitlines()
MODULES = {name.split(".", 1)[0] for name in INVENTORY}

STANDALONE = {
    "apple_direct": (
        "oracle",
        [
            "test_apple_direct.AppleRecords.test_batch",
            "test_apple_direct.AppleRecords.test_chronology",
            "test_apple_direct.AppleRecords.test_quiet_counts",
            "test_apple_direct.AppleRecords.test_slots",
            "test_apple_direct.AppleRecords.test_transcript",
        ],
    ),
    "cuda_words": (
        "oracle",
        [
            "test_cuda_words.CUDARecords.test_capture",
            "test_cuda_words.CUDARecords.test_controls",
            "test_cuda_words.CUDARecords.test_inventory",
            "test_cuda_words.CUDARecords.test_results",
        ],
    ),
    "packet_record": (
        "oracle",
        [
            "test_packet_record.PacketRecords.test_envelope",
            "test_packet_record.PacketRecords.test_identity",
            "test_packet_record.PacketRecords.test_transcript",
        ],
    ),
    "scalar_record": (
        "oracle",
        [
            "test_scalar_record.ScalarRecords.test_build",
            "test_scalar_record.ScalarRecords.test_controls",
            "test_scalar_record.ScalarRecords.test_provenance",
            "test_scalar_record.ScalarRecords.test_rows",
            "test_scalar_record.ScalarRecords.test_tables",
        ],
    ),
    "sweep": (
        "oracle",
        [
            "test_sweep.Coverage.test_archive_census",
            "test_sweep.Coverage.test_boundaries",
            "test_sweep.Coverage.test_canonical_records",
            "test_sweep.Coverage.test_complete",
            "test_sweep.Coverage.test_cross_archive",
            "test_sweep.Coverage.test_cross_execution",
            "test_sweep.Coverage.test_cross_shards",
            "test_sweep.Coverage.test_damaged_results",
            "test_sweep.Coverage.test_identity_and_bounds",
            "test_sweep.Coverage.test_process_output",
            "test_sweep.Coverage.test_program_identity",
            "test_sweep.Coverage.test_stale_cache",
        ],
    ),
    "joint": (
        "inference",
        [
            "test_joint.CheckLedger.test_damage",
            "test_joint.CheckLedger.test_reference",
            "test_joint.CheckLedger.test_small",
        ],
    ),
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


def verify(suite, modules, stream=None, *, inventory=None):
    ids = list(cases(suite))
    if not ids or len(set(ids)) != len(ids):
        raise ValueError("no tests or duplicate test identity")
    if inventory is None and modules == MODULES:
        inventory = INVENTORY
    if inventory is not None and sorted(ids) != inventory:
        raise ValueError(
            f"unit identities changed: {sorted(set(ids) ^ set(inventory))}"
        )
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
    parser = argparse.ArgumentParser()
    parser.add_argument("--suite", choices=sorted(STANDALONE))
    name = parser.parse_args().suite
    if name is not None:
        folder, inventory = STANDALONE[name]
        path = HERE.parent / "tests" / folder
        sys.path.insert(0, str(path))
        loader = unittest.TestLoader()
        suite = loader.discover(str(path), pattern=f"test_{name}.py")
        if loader.errors:
            raise ValueError("\n".join(map(str, loader.errors)))
        verify(suite, {f"test_{name}"}, inventory=inventory)
        print(f"{name} unit coverage complete")
        return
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
