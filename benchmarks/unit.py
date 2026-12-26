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


def standalone(lines):
    """Group the other Make targets' tests by directory and module name."""
    if lines != sorted(set(lines)):
        raise ValueError("standalone tests must be unique and ordered")
    suites = {}
    for row in lines:
        folder, module, cls, method = row.split(".")
        name = module.removeprefix("test_")
        if (
            not module.startswith("test_")
            or not method.startswith("test_")
            or not all(part.isidentifier() for part in (folder, name, cls, method))
        ):
            raise ValueError(f"invalid standalone test identity {row!r}")
        directory, names = suites.setdefault(name, (folder, []))
        if directory != folder:
            raise ValueError(f"ambiguous suite {name}")
        names.append(f"{module}.{cls}.{method}")
    return suites


STANDALONE = standalone(HERE.joinpath("suites.txt").read_text().splitlines())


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
