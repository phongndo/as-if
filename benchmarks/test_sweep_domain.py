"""Bind binary32 sweep sizes and supplemental count checks to their fixtures."""

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def branches(source):
    source = re.sub(r"/\*.*?\*/|//[^\n]*", "", source, flags=re.DOTALL)
    _, kernels = source.split("#ifdef BUILD_KERNELS")
    return kernels.split("#else", 1)


def predicates(target, source):
    # Only unary int(float) kernels count toward exhaustive binary32 coverage.
    definitions, driver = branches(source)
    wanted = re.findall(r"\bint\s+(\w+)\s*\(\s*float\s+\w+\s*\)\s*\{", definitions)
    [(worker, body)] = re.findall(
        r"(?ms)^static void \*(\w+)\(void \*\w+\) \{(.*?)^\}", driver
    )
    loop, completion = body.split("if (!sweep_visit(&next, x))")
    calls = re.findall(r"\b((?:k|opt)_\w+)\s*\(x\)", loop)
    if not wanted or len(set(wanted)) != len(wanted) or sorted(wanted) != sorted(calls):
        raise ValueError(f"{target} does not call each binary32 predicate once")
    if (
        "return NULL;" not in completion
        or "j->completed = next - j->start;" not in completion
        or not re.search(r"j->errs = (errs|d);", completion)
        or driver.count(f"inputs = sweep_all(jobs, {worker});") != 1
        or driver.count(f'sweep_report("{target}", jobs, inputs, {len(calls)});') != 1
    ):
        raise ValueError(f"{target} has inconsistent binary32 sweep accounting")
    return calls


def array_counts(target, source):
    """Check the fixture wiring. Only executing the kernels checks the counts."""
    definitions, driver = branches(source)
    wanted = re.findall(
        r"\b(?:int|size_t)\s+(\w+)\(const float \*\w+, (?:int|size_t) \w+\) \{",
        definitions,
    )
    if not wanted:
        return []
    [sample] = re.findall(r"(?ms)^static void check_samples\(void\) \{(.*?)^\}", driver)
    if not re.search(
        r"check_samples\(\);\s*SweepJob jobs\[SWEEP_WORKERS\];\s*"
        r"uint64_t inputs = sweep_all\(jobs, worker\);",
        driver.split("int main(void) {")[1],
    ):
        raise ValueError(f"{target} missing sample preflight")

    # Match the original N-element arrays separately from the small probes.
    checks = re.findall(
        r'sweep_count\("(\w+)", "(\w+)",\s*\1\((\w+), N\), ([^;]+?), N\);', sample
    )
    if sorted(name for name, *_ in checks) != sorted(wanted):
        raise ValueError(f"{target} missing or repeated array count")
    for name, ref, buf, expected in checks:
        call = f"{ref}({buf}, N)"
        if ref.startswith("count_"):
            matched = expected == call or f"const int {expected} = {call};" in sample
        else:
            matched = (
                ref.startswith("as_if_")
                and f"{expected} += (size_t)({ref}({buf}[i])" in sample
            )
        if not matched:
            raise ValueError(f"{name} missing reference on {buf}")

        # These samples yield a constant predicate. Require both a check
        # of that constant and a second array containing both truth values.
        if name in MIXED:
            constant, size, hits = MIXED[name]
            if not re.search(
                rf'sweep_count\("{ref}", "[^"]+",\s*{re.escape(expected)}, {constant}, N\);',
                sample,
            ) or not re.search(
                rf'sweep_count\("{name}", "[^"]+",\s*{name}\(\w+, {size}\), {hits}, {size}\);',
                sample,
            ):
                raise ValueError(f"{name} missing constant or mixed probe")
    return checks


MIXED = {
    "k_bench_acosh_gt0_asif": ("N", 3, 2),
    "k_bench_atan_pi2_asif": ("0", 3, 1),
    "bench_lw_lt_1": ("N", 5, 3),
    "bench_ic_gt_05": ("N", 5, 4),
    "bench_ss_lt_05": ("N", 5, 2),
}


def targets():
    makefile = (ROOT / "llvm/targets.mk").read_text().replace("\\\n", " ")
    [names] = re.findall(r"(?m)^LLVM_SWEEP_PASSES := (.+)$", makefile)
    return [s.replace("-", "") + "-native" for s in names.split()]


class SweepDomain(unittest.TestCase):
    def test_driver_predicates(self):
        names = targets()
        self.assertEqual(len(names), 31)
        self.assertEqual(len(set(names)), len(names))
        for target in names:
            with self.subTest(target=target):
                path = ROOT / "tests/llvm" / (target.replace("-", "_") + ".c")
                source = path.read_text()
                calls = predicates(target, source)
                first = calls[0] + "(x)"
                for changed in (
                    source.replace(first, "0"),
                    source.replace(first, calls[1] + "(x)"),
                    source.replace(f"inputs, {len(calls)});", "inputs, 1);"),
                    source.replace("sweep_visit(&next, x)", "true"),
                    source.replace("j->errs =", "j->completed ="),
                ):
                    with self.assertRaises(ValueError):
                        predicates(target, changed)

    def test_array_counts(self):
        arrays = []
        for target in targets():
            with self.subTest(target=target):
                path = ROOT / "tests/llvm" / (target.replace("-", "_") + ".c")
                source = path.read_text()
                checks = array_counts(target, source)
                if checks:
                    with self.assertRaises(ValueError):
                        array_counts(target, source.replace("check_samples();", ""))
                for name, _, buf, expected in checks:
                    arrays.append(name)
                    call = f"{name}({buf}, N)"
                    for changed in (
                        source.replace(call, "0"),
                        source.replace(f"{call}, {expected},", f"{call}, {call},"),
                    ):
                        with self.assertRaises(ValueError):
                            array_counts(target, changed)
                    if name in MIXED:
                        constant, size, hits = MIXED[name]
                        for changed in (
                            source.replace(f"{expected}, {constant}, N);", "0, 0, N);"),
                            source.replace(f"), {hits}, {size});", f"), 0, {size});"),
                        ):
                            with self.assertRaises(ValueError):
                                array_counts(target, changed)
        self.assertEqual(len(arrays), 54)
        self.assertTrue(MIXED.keys() <= set(arrays))
