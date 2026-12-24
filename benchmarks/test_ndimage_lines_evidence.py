"""The plan, the driver and the reader of the ndimage sessions agree, and refuse what they should."""

import contextlib
import copy
import itertools
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

import ndimage_lines_evidence as reader
import record
from ndimage_lines_cells import (
    CONTROLS,
    LONGEST,
    PAIRS,
    PARTS,
    SEEDS,
    cells,
    plan,
    seconds,
    title,
)
from trial import digest

sys.path.insert(0, str(Path(__file__).with_name("scipy_ndimage")))
import shift
import unchanged

# The driver needs these only for the calls that the tests replace.
NEEDS = "numpy", "scipy", "scipy.ndimage", "skimage"
with mock.patch.dict(sys.modules, {n: mock.MagicMock() for n in NEEDS}):
    import ndimage_lines as driver

CELLS = 140
CONTROL = title(CONTROLS[0])
SAME = "min_or_max_filter1d", "rank_filter"
LISTED = "".join(f"{name}\n" for name in SAME)
ARTIFACTS = {
    **{name: "a" * 64 for name in (*driver.SOURCES, *driver.NOTES)},
    **{name: f"{i}" * 64 for i, name in enumerate(driver.MODULES)},
    "build/ndimage/nd_image-stock.so": reader.STOCK,
    "build/ndimage/unchanged": digest(LISTED.encode()),
}


def functions(cell):
    return ["rank_filter"] if cell in CONTROLS else ["correlate1d", "rank_filter"]


def session(cpu):
    """A session with the fields that the reader takes from validated parts."""
    return (
        cpu,
        [
            {
                "cpu": cpu,
                "exploratory": False,
                "revision": "abc",
                "schedstat": "thread-self",
                "artifacts": dict(ARTIFACTS),
                "packages": dict(reader.PACKAGES),
                "unchanged": list(SAME),
                "functions": {title(c): functions(c) for c, _ in plan(i)},
                "libraries": {
                    f"build/ndimage/fresh/nd_image-{arm}-s{seed}.so": {
                        "sha256": ARTIFACTS[f"build/ndimage/nd_image-{arm}.so"]
                    }
                    for arm in driver.ARMS
                    for seed in SEEDS
                },
                "runs": {
                    key: {"input_sha256": "i", "output_sha256": "o"}
                    for key, *_ in reader.schedule(plan(i))
                },
            }
            for i in range(PARTS)
        ],
        0,
    )


def timed(key, names, seed):
    """What the driver writes for a comparison of these arms: the statistics and the rows."""
    rng, rows = random.Random(f"{seed}:{key}"), []
    for block in range(30):
        order = [0, 1]
        rng.shuffle(order)
        rows.append(
            {
                "block": str(block),
                "baseline_ns": str(400 + block),
                "candidate_ns": str(100 + block),
                "baseline_hash": "0" * 64,
                "candidate_hash": "0" * 64,
                "first": names[order[0]],
                "repetitions": "1",
            }
        )
    stats = {
        "input_sha256": "1" * 64,
        "output_sha256": "0" * 64,
        "baseline_ns_per_unit": 414.5,
        "candidate_ns_per_unit": 114.5,
        "median_speedup": 4,
        "repetitions": 1,
        "seed": seed,
        "units": 1,
    }
    return stats, rows


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        every = [(title(c), pair) for c, pairs in plan() for pair in pairs]
        self.assertEqual(len({name for name, _ in every}), CELLS)
        self.assertEqual(len(set(every)), CELLS * len(PAIRS))
        parts = [plan(i) for i in range(PARTS)]
        self.assertTrue(all(parts))
        found = [
            (title(c), pair) for part in parts for c, some in part for pair in some
        ]
        self.assertEqual(found, every)
        for part in parts:
            # A part holds a comparison of two arms with all its seeds, as record.py requires.
            seeds = {}
            for key, *_, seed in reader.schedule(part):
                seeds.setdefault(key.rsplit("-s", 1)[0], []).append(seed)
            self.assertEqual({*map(tuple, seeds.values())}, {SEEDS})
            used = sum(seconds(c) * len(some) / len(PAIRS) for c, some in part)
            self.assertLessEqual(used, LONGEST)

    def test_driver_runs_the_schedule(self):
        """Its own loops, without a build or a timing."""
        names = []

        class Session:
            def pair(self, label, seed, name, _in, _want, _out, base, new, _f, units):
                names.append(f"{label}-{name}-{base}-vs-{new}-s{seed}")
                return {}

        with (
            mock.patch.object(driver, "words", lambda _: b"0" * 64),
            mock.patch.object(driver, "load", mock.MagicMock()),
            mock.patch.object(driver, "table", mock.MagicMock()),
            mock.patch.object(driver, "digest", lambda _: "i"),
        ):
            for part in (None, *range(PARTS)):
                names.clear()
                driver.drive(Session(), plan(part), mock.MagicMock())
                want = [key for key, *_ in reader.schedule(plan(part))]
                self.assertEqual(names, want)

    def test_the_archive_takes_every_name(self):
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, _, arms, seed in reader.schedule(plan()):
            record.comparison(key, *timed(key, arms, seed))
        # A hyphen in the first arm, another seed and arms in another order are refused.
        for name, arms, seed in (
            ("x-pass-alt-vs-again", ("pass-alt", "again"), 11),
            ("x-again-vs-pass", ("again", "pass"), 12),
            ("x-again-vs-pass", ("pass", "again"), 11),
        ):
            key = f"{name}-s{seed}"
            self.assertRaises(
                ValueError, record.comparison, key, *timed(key, arms, seed)
            )

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        artifacts, controls, found = reader.read(good, "abc")
        self.assertEqual(artifacts, ARTIFACTS)
        self.assertEqual(controls, sorted(map(title, CONTROLS)))
        self.assertEqual(len(found), 3 * CELLS)
        for (_, base), rows in found.items():
            self.assertEqual(len(rows), 6 if base == "build" else 12)

        def missing(parts):
            parts.pop()

        def twice(parts):
            parts[1] = parts[0]

        def dropped(parts):
            parts[0]["runs"].popitem()

        def swapped(parts):
            runs = parts[0]["runs"]
            name = next(iter(runs))
            runs[name] = runs.pop(name)

        def rebuilt(parts):
            parts[2]["artifacts"]["benchmarks/scipy_ndimage/lines.patch"] = "b" * 64

        def other_module(parts):
            next(iter(parts[0]["libraries"].values()))["sha256"] = "b" * 64

        def other_packages(parts):
            parts[3]["packages"]["scipy"] = "1.18.2"

        def other_words(parts):
            next(iter(parts[0]["runs"].values()))["output_sha256"] = "x"

        def exploratory(parts):
            parts[5]["exploratory"] = True

        def changed_control(parts):
            part = next(p for p in parts if CONTROL in p["functions"])
            part["functions"][CONTROL] = ["correlate1d"]

        def new_control(parts):
            part = parts[0]["functions"]
            part[next(iter(part))] = ["rank_filter"]

        def no_functions(parts):
            part = next(p for p in parts if CONTROL in p["functions"])
            part["functions"][CONTROL] = []

        for spoil in (
            *(missing, twice, dropped, swapped, rebuilt, other_module, other_packages),
            *(other_words, exploratory, changed_control, new_control, no_functions),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[1][1])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, "abc")

    def test_reader_ties_what_ran_to_the_stamp(self):
        def spoiled(change):
            found = [session(11), session(14)]
            for _, parts, _ in found:
                for m in parts:
                    change(m)
            return found

        def module(m):
            for path, entry in m["libraries"].items():
                if "-pass-s" in path:
                    entry["sha256"] = "b" * 64

        def packages(m):
            m["packages"]["numpy"] = "1.26.3"

        def compiler(m):
            m["packages"]["compiler"] = "gcc (GCC) 16.1.0"

        def wheel(m):
            m["artifacts"]["build/ndimage/nd_image-stock.so"] = "b" * 64

        def listed(m):
            m["unchanged"].append("zoom_shift")

        def twins(one, other):
            """Both arms ran the same file, and the stamp says so."""

            def change(m):
                same = m["artifacts"][f"build/ndimage/nd_image-{one}.so"]
                m["artifacts"][f"build/ndimage/nd_image-{other}.so"] = same
                for path, entry in m["libraries"].items():
                    if f"nd_image-{other}-s" in path:
                        entry["sha256"] = same

            return change

        for one, other in itertools.pairwise(driver.ARMS):
            found = spoiled(twins(one, other))
            why = "two modules are the same file"
            self.assertRaisesRegex(ValueError, why, reader.read, found, "abc")

        for change, why in (
            (module, "not that of the build"),
            (listed, "not those of the build"),
            (packages, "another numpy"),
            (compiler, "another compiler"),
            (wheel, "not the wheel's module"),
        ):
            self.assertRaisesRegex(ValueError, why, reader.read, spoiled(change), "abc")

    def test_the_committed_sources_made_what_was_timed(self):
        root = Path(__file__).resolve().parents[1]
        now = {name: digest((root / name).read_bytes()) for name in driver.SOURCES}
        reader.committed(root, now)
        for name in now:
            with self.assertRaisesRegex(ValueError, Path(name).name):
                reader.committed(root, now | {name: "0" * 64})


def rows(values):
    return [{"median_speedup": x} for x in values]


class Decisions(unittest.TestCase):
    def test_two_losses_in_one_session_block(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),  # one in each session
            ((0, 5), "BLOCKS"),
            ((7, 8), "BLOCKS"),
        ):
            some = rows(0.94 if i in lost else 2 for i in range(12))
            self.assertEqual(reader.judge(some), want, lost)
            edge = rows(0.95 if i in lost else 2 for i in range(12))
            self.assertEqual(reader.judge(edge), "")

    def test_a_loss_of_the_build_does_not_block(self):
        slow, fine, new, ok = 0.96, 0.97, 0.94, 1.0
        first, second = [new] * 6 + [ok] * 6, [ok] * 6 + [new] * 6
        for some, build, want in (
            (first, [slow] * 6, "build"),
            (first, [slow] * 3 + [fine] * 3, "build"),
            (first, [fine] * 3 + [slow] * 3, "BLOCKS"),  # slow in the other session
            (second, [slow] * 3 + [fine] * 3, "BLOCKS"),
            ([new] * 12, [slow] * 3 + [fine] * 3, "BLOCKS"),
            (first, [slow, slow, ok] * 2, "build"),  # the median counts
            (first, [slow, fine, ok] * 2, "BLOCKS"),
            (first, (), "BLOCKS"),
            ([ok] * 12, [slow] * 6, ""),
            ([new] + [ok] * 11, [fine] * 6, "accident"),
        ):
            self.assertEqual(reader.judge(rows(some), False, rows(build)), want)

    def test_only_the_wheel_is_excused(self):
        found = {("x", base): rows([0.94] * 12) for base in ("stock", "again")}
        found["x", "build"] = rows([0.94] * 6)
        self.assertEqual(reader.verdict(found, "x", "stock", ()), "build")
        self.assertEqual(reader.verdict(found, "x", "again", ()), "BLOCKS")

    def test_a_control_does_not_block(self):
        found = {(CONTROL, "again"): rows([0.5] * 12)}
        self.assertEqual(reader.verdict(found, CONTROL, "again", [CONTROL]), "control")
        self.assertEqual(reader.verdict(found, CONTROL, "again", []), "BLOCKS")

    def test_plan_names_real_comparisons(self):
        names = {title(c) for c in cells()}
        self.assertLessEqual({*reader.PRIMARY, *map(title, CONTROLS)}, names)
        self.assertFalse({*reader.PRIMARY} & {*map(title, CONTROLS)})
        self.assertLessEqual({c[0] for c in cells()}, set(driver.CALLS))
        self.assertIn(reader.BUILD, PAIRS)

    def test_a_primary_must_pass_its_limit_in_every_run(self):
        def found(more):
            return {
                (name, base): [
                    {"median_speedup": 9, "bootstrap_95": [limit + more, 10]}
                    for _ in range(12)
                ]
                for name, limit in reader.PRIMARY.items()
                for base in ("again", "stock")
            }

        every = [(name, base) for name in reader.PRIMARY for base in ("again", "stock")]
        self.assertEqual(reader.primaries(found(0.01))[1], [])
        self.assertEqual(reader.primaries(found(0))[1], every)
        for key in every:
            some = found(0.01)
            some[key][7]["bootstrap_95"][0] = reader.PRIMARY[key[0]]
            self.assertEqual(reader.primaries(some)[1], [key])


class Study(unittest.TestCase):
    def test_the_study_has_a_place_for_each_table(self):
        study = (Path(__file__).resolve().parents[1] / reader.STUDY).read_text()
        full = {
            (title(cell), base): rows([2, 3 if base == "again" else 1.5])
            for cell, _ in plan()
            for base in ("again", "stock")
        }
        done = reader.filled(study, full)
        self.assertEqual(reader.filled(done, full), done)
        if reader.REVISION == "pending":  # no numbers before the sessions
            self.assertEqual(reader.filled(study), study)
        self.assertEqual(reader.filled(done), reader.filled(study))
        for name, text in reader.tables(full).items():
            self.assertIn(text, done)
            self.assertIn("| 1.50 to 3.00 |", text)
            self.assertNotIn("…", text)
            for bad in (
                study.replace(f"<!-- {name} -->", ""),
                study.replace(f"<!-- end of {name} -->", ""),
                study + f"<!-- {name} -->\n",
                study
                + f"\n<!-- end of {name} -->",  # would cut the text after the table
            ):
                with self.assertRaisesRegex(ValueError, f"place of {name}"):
                    reader.filled(bad, full)

    def test_only_planned_comparisons_fill_the_tables(self):
        text = "".join(reader.tables().values())
        # No sigma 2 for float64 and one volume, and only one filter on the other
        self.assertEqual((text.count("–"), text.count("…")), (5, 4 * 7 - 5 + 7))


SOURCE = """
extern double table[]; double other(double);
static double helper(double x) __attribute__((noinline));
static double helper(double x) { return x * STEP + ADD; }
double same(double x) { return x * 3.5 + 1.25; }
double constant(double x) { return x + ADD; }
double calls(double x) { return helper(x) + helper(x + 1); }
double beyond(double x) { return same(other(x)) + 1; }
static const char *words[] = {"one", WORD, "three"};
const char *word(int i) { return words[i]; }
static _Thread_local int here;
int thread(void) { return here += 3; }
int jump(int x) {
  switch (x) { case 0: return A; case 1: return 17; case 2: return -4; case 3: return 99;
    case 4: return 5; case 5: return 1234; case 6: return -9; default: return 0; } }
double choose(int x, double y) {
  switch (x) { case 0: return other(y); case 1: return y * y; case 2: return y + 1; case 3: return y / 3;
    case 4: return other(y) + 1; case 5: return CASE; case 6: return y - 7; default: return 0; } }
"""


class Unchanged(unittest.TestCase):
    """Only equal machine code makes a control."""

    def build(self, folder, *flags, front=""):
        folder.mkdir()
        (folder / "f.c").write_text(front + SOURCE)
        command = ["gcc", "-O2", "-fPIC", "-c", *flags, "f.c", "-o", "f.o"]
        subprocess.run(command, check=True, cwd=folder)
        return unchanged.load(folder)

    def test_finds_every_change(self):
        names = "same constant calls beyond word thread jump choose"
        table = {name: name for name in names.split()}
        flags = {"STEP": "2.5", "ADD": "0.75", "A": "7", "CASE": "y*2"}
        flags["WORD"] = '"two"'

        def given(**new):
            return [f"-D{k}={v}" for k, v in (flags | new).items()]

        front = "double before(double x) { return x * x * x + 11.0; }\n"
        with tempfile.TemporaryDirectory() as d:
            old = self.build(Path(d) / "old", *given())
            for i, (new, gone) in enumerate(
                (
                    ({}, set()),
                    ({"ADD": "0.5"}, {"constant", "calls"}),
                    ({"STEP": "4.5"}, {"calls"}),
                    ({"CASE": "y*4"}, {"choose"}),
                    ({"A": "8"}, {"jump"}),
                    ({"WORD": '"four"'}, {"word"}),
                )
            ):
                found = self.build(Path(d) / str(i), *given(**new), front=front)
                want = sorted(set(table) - gone)
                self.assertEqual(unchanged.unchanged(old, found, table), want, new)
            self.assertRaises(
                ValueError, unchanged.unchanged, old, found, {"x": "missing"}
            )

    def test_reads_the_table_of_methods(self):
        text = '{"correlate1d", (PyCFunction)Py_Correlate1D, METH_VARARGS, NULL},'
        self.assertEqual(unchanged.methods(text), {"correlate1d": "Py_Correlate1D"})
        self.assertRaises(ValueError, unchanged.methods, "")


ASSEMBLY = """\t.text
\t.p2align 4
\t.type\tlocal, @function
local:
\tret
\t.p2align 4
\t.globl\tShared
\t.type\tShared, @function
Shared:
\t.p2align 6
.L2:
\tjne\t.L2
\tret
"""


class Shift(unittest.TestCase):
    def test_every_function_moves_and_no_loop(self):
        text = shift.moved(ASSEMBLY, {"local": [48], "Shared": [16]})
        self.assertIn("\t.p2align 6\n\t.type\tlocal, @function\nlocal:\n", text)
        self.assertIn("\t.p2align 6\n\t.skip 32, 0xcc\n\t.globl\tShared\n", text)
        self.assertIn("Shared:\n\t.p2align 6\n.L2:\n", text)
        # The object and the assembly must have the same functions.
        for wrong in ({"local": [0]}, {"local": [0], "Shared": [0], "other": [0]}):
            self.assertRaises(SystemExit, shift.moved, ASSEMBLY, wrong)

    def test_a_function_that_stays_is_refused(self):
        a = {"f": [0], "g": [48], "twice": [16, 32], "runtime": [0]}
        b = {"f": [16], "g": [0], "twice": [48, 32], "runtime": [0]}
        names = {"f", "g", "twice"}
        self.assertEqual(shift.check(a, b, names), 3)
        for change in (
            *({"f": [0]}, {"f": [48]}, {"twice": [32, 32]}, {"twice": [32]}),
            *({"g": [48]}, {"g": []}),
        ):
            with self.subTest(change=change):
                self.assertRaises(SystemExit, shift.check, a, b | change, names)
        self.assertRaises(SystemExit, shift.check, a, a, names)
        self.assertRaises(SystemExit, shift.check, a, b, names | {"missing"})
        self.assertRaises(SystemExit, shift.check, a, b, set())


class Driver(unittest.TestCase):
    def test_controls_take_only_unchanged_functions(self):
        calls = {"a": {"x"}, "b": {"x", "y"}, "c": {"z"}}
        self.assertEqual(driver.controls(calls, {"x", "z"}), ["a", "c"])

    def test_watch_notes_the_functions(self):
        watch = driver.Watch(SimpleNamespace(f=lambda x: x + 1, g=None))
        self.assertEqual((watch.f(1), watch.names), (2, {"f"}))

    def test_seeds_must_take_the_same_functions(self):
        with (
            mock.patch.object(driver, "run", lambda *a: [a[2]]),
            mock.patch.object(driver, "load", mock.MagicMock()),
        ):
            self.assertRaises(ValueError, driver.drive, None, plan(0), mock.MagicMock())

    def test_stale_builds_are_refused(self):
        names = [*driver.SOURCES, *driver.MODULES, *driver.NOTES]
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text(name)
            stamp = Path("build/ndimage/stamp")
            self.assertRaises(ValueError, driver.built)
            lines = [f"{digest(n.encode())}  {n}\n" for n in names]
            stamp.write_text("".join(lines))
            self.assertEqual(set(driver.built()), set(names))
            for name in names:  # any changed source or module
                Path(name).write_text("changed")
                self.assertRaises(ValueError, driver.built)
                Path(name).write_text(name)
            stamp.write_text("".join(lines[1:]))
            self.assertRaises(ValueError, driver.built)


if __name__ == "__main__":
    unittest.main()
