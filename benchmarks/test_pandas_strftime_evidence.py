"""The plan, the driver and the reader of the strftime sessions agree, and refuse what they should."""

import contextlib
import copy
import io
import random
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import pandas_strftime_evidence as reader
import pandas_strftime_screens as screens
import record
from pandas_strftime_cells import (
    FILLED,
    FORMATS,
    HOSTS,
    LIMIT,
    LONGEST,
    PARTS,
    SEEDS,
    blocks,
    cells,
    count,
    filled,
    kept,
    mapped,
    plan,
    seconds,
    title,
)
from trial import digest

# The driver needs numpy only for the calls that these tests replace.
with mock.patch.dict(sys.modules, {"numpy": mock.MagicMock()}):
    import pandas_strftime as driver

ARTIFACTS = {
    **{name: digest(name.encode()) for name in driver.SOURCES},
    **{f"{reader.BUILD}/{name}": sha for name, sha in reader.FILES.items()},
}
REVISION = "0123456789" * 4


def hashes(cell, seed):
    """Those of the columns and of the texts."""
    return [digest(f"{what} {title(cell)} {seed}".encode()) for what in ("in", "out")]


def part(i, cpu=11):
    """The fields that the reader takes from a validated part."""
    todo = plan(i)
    ((arm, some),) = todo
    return {
        "cpu": cpu,
        "exploratory": False,
        "revision": REVISION,
        # A part takes 40 seconds. The second session starts an hour after the first.
        "utc_start": f"2026-12-26T{reader.CPUS.index(cpu):02}:{i:02}:00Z",
        "utc_end": f"2026-12-26T{reader.CPUS.index(cpu):02}:{i:02}:40Z",
        "schedstat": "thread-self",
        "host": HOSTS[arm],
        "artifacts": dict(ARTIFACTS),
        "packages": {**reader.PACKAGES, "python": "3.14.6 (main)"},
        "mapped": sorted(title(c) for c in some if mapped(c)),
        "libraries": {
            f"{reader.BUILD}/fresh/tslib-s{seed}.so": {
                "sha256": ARTIFACTS[f"{reader.BUILD}/tslib.so"]
            }
            for seed in SEEDS
        },
        "runs": {
            key: {
                "input_sha256": hashes(cell, seed)[0],
                "output_sha256": hashes(cell, seed)[1],
                "seed": seed,
                "units": cell[2],
                "columns": count(cell),
                "page_faults": {"stock": [0] * 30, arm: [0] * 30},
                "median_speedup": 60.0,
                "bootstrap_95": [59.0, 61.0],
                "baseline_ns_per_unit": 60.0,
                "candidate_ns_per_unit": 1.0,
            }
            for key, cell, seed in reader.schedule(todo)
        },
    }


def session(cpu):
    return cpu, [part(i, cpu) for i in range(PARTS)], 0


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
        "seed": seed,
        "baseline_ns_per_unit": 414.5,
        "candidate_ns_per_unit": 114.5,
        "units": 1,
        "repetitions": 1,
        "median_speedup": 4,
    }
    return stats, rows


def driven(number):
    """The run names of the driver's own loop."""
    names = []

    def run(_session, _arms, seed, arm, cell):
        names.append(f"pandas-{title(cell)}-stock-vs-{arm}-s{seed}")
        return mapped(cell)

    ((arm, some),) = plan(number)
    with (
        mock.patch.object(driver, "run", run),
        mock.patch.object(driver, "load", mock.MagicMock()),
    ):
        found = driver.drive(None, mock.MagicMock(), arm, some, mock.MagicMock())
    return names, found


def by_hand(ns=30.0, lines=None):
    """What --today prints for the ways that a user has."""
    ways = "dt.strftime", "dt.strftime with the patch", "datetime.strftime in a loop"
    found = ["pandas 3, pyarrow 27, 100,000 random times of ten years"]
    for name in ("day", "month", "name", "weekday", "clock"):
        form = FORMATS[name]
        found += [
            f"{form}, {way}: {t} ns, equal"
            for way, t in zip(ways, (1650.2, ns, 970.0), strict=True)
        ]
        found.append(f"{form}, pyarrow.compute.strftime: does not run here, no zones")
        if name in ("month", "name", "weekday"):
            found.append(f"{form}, month_name, day_name and year: 9.6 ns, equal")
    return "\n".join(found[:lines]) + "\n"


@contextlib.contextmanager
def with_jj(file, known=REVISION, tool="jj"):
    """A jj that knows this revision and this file in it. No history without one of the two."""

    def jj(words, **_):
        out = known.encode() if "log" in words else file
        return mock.Mock(stdout=out, returncode=out is None)

    with (
        mock.patch.object(reader.shutil, "which", lambda _: tool),
        mock.patch.object(reader.subprocess, "run", jj),
    ):
        yield


NO_HISTORY = {"known": ""}, {"tool": None}
COMPARISONS = Path(reader.__file__).with_name(Path(reader.COMPARISONS).name)


class Parts(unittest.TestCase):
    def test_parts_are_the_plan(self):
        whole = [key for key, _, _ in reader.schedule(plan())]
        want = len(HOSTS) * len(SEEDS) * len(list(cells()))
        self.assertEqual((len(whole), len(set(whole))), (want, want))
        for arm in HOSTS:
            found = [c for i in range(PARTS) for a, b in plan(i) if a == arm for c in b]
            self.assertEqual(found, list(cells()))
        for some in blocks():
            self.assertLessEqual(sum(map(seconds, some)), LONGEST)

    def test_driver_runs_the_schedule(self):
        for i in range(PARTS):
            names, found = driven(i)
            self.assertEqual(names, [key for key, _, _ in reader.schedule(plan(i))])
            self.assertEqual(found, part(i)["mapped"])

    def test_the_archive_takes_every_name(self):
        # Its bootstrap is slow and does not look at names.
        fixed = mock.patch.object(record, "summarize", lambda _: {"median_speedup": 4})
        fixed.start()
        self.addCleanup(fixed.stop)
        for key, _, seed in reader.schedule(plan()):
            match = re.fullmatch(r".*-stock-vs-([a-z-]+)-s\d+", key)
            if match is None:
                self.fail(f"unexpected comparison {key!r}")
            record.comparison(key, *timed(key, ("stock", match[1]), seed))

    def test_cells(self):
        names = [title(c) for c in cells()]
        self.assertEqual(len(names), len(set(names)))
        self.assertLessEqual({*reader.PRIMARY}, {*names} - reader.KEPT)
        self.assertEqual({form for form, _, _ in cells()}, {*FORMATS})
        self.assertLessEqual({*FILLED}, {shape for _, shape, _ in kept()})
        for cell in cells():
            self.assertTrue(1 <= count(cell) <= 256, cell)
            if mapped(cell):
                self.assertGreaterEqual(filled(cell), LIMIT)
        # The limit is tried from both sides, in both of its parts.
        sides = {
            mapped(c) for c in kept() if c[0] == "day" and filled(c) in (999, 1000)
        }
        self.assertEqual(sides, {True, False})

    def test_every_comparison_is_in_the_table_once(self):
        runs = {title(c): [{"median_speedup": 1.0}] for c in cells()}
        self.assertEqual(len(list(reader.table(runs))), len(reader.ROWS))
        runs["day-other-5"] = [{"median_speedup": 1.0}]
        self.assertRaises(ValueError, list, reader.table(runs))
        del runs["day-other-5"], runs["bank-csv-20000"]
        self.assertRaises(ValueError, list, reader.table(runs))


class Reader(unittest.TestCase):
    def setUp(self):
        # What --inputs would print for the made-up sessions, line for line
        lines = [
            " ".join([title(cell), str(seed), *hashes(cell, seed)])
            for cell in cells()
            for seed in SEEDS
        ]
        sha = digest("\n".join(lines).encode())
        known = mock.patch.object(reader, "INPUTS", sha)
        known.start()
        self.addCleanup(known.stop)

    def test_an_error_that_all_parts_share(self):
        def both(change=lambda m: None):
            found = [session(11), session(14)]
            for _, parts, _ in found:
                for m in parts:
                    change(m)
            return found

        def other(field):
            def change(m):
                for key, s in m["runs"].items():
                    if key.startswith("pandas-week-") and s["seed"] == SEEDS[1]:
                        s[field] = "b" * 64

            return change

        def package(name, version):
            return lambda m: m["packages"].update({name: version})

        reader.read(both(), REVISION)
        for why, change in (
            ("other columns or texts", other("input_sha256")),
            ("other columns or texts", other("output_sha256")),
            ("wrong revision", lambda m: m.update(revision="b" * 40)),
            ("wrong revision", lambda m: m.update(revision=REVISION[:12])),
            ("another Python", package("python", "3.14.5 (main)")),
            *((f"another {name}", package(name, "1")) for name in reader.PACKAGES),
        ):
            with self.subTest(why=why):
                self.assertRaisesRegex(
                    ValueError, why, reader.read, both(change), REVISION
                )
        short = REVISION[:12]
        cut = both(lambda m: m.update(revision=short))
        self.assertRaisesRegex(ValueError, "not a whole", reader.read, cut, short)

    def test_a_try_that_somebody_deleted(self):
        def run(*excluded):
            some = [{"part": p, "try": t, "reason": "host"} for p, t in excluded]
            with mock.patch.object(reader, "load_parts", lambda _: ([], some)):
                return [n for _, _, n in reader.sessions()]

        self.assertEqual(run(), [0, 0])
        self.assertEqual(run((3, 0), (3, 1), (5, 0)), [3, 3])
        for bad in (((3, 1),), ((3, 0), (3, 2)), ((3, 0), (3, 0)), ((PARTS, 0),)):
            self.assertRaises(ValueError, run, *bad)

    def test_reader_takes_whole_sessions_only(self):
        good = [session(11), session(14)]
        runs, artifacts = reader.read(good, REVISION)
        self.assertEqual(artifacts, ARTIFACTS)
        self.assertEqual(set(runs), {title(c) for c in cells()})
        self.assertEqual({len(r) for r in runs.values()}, {2 * reader.LAYOUTS})

        def first(parts):
            return next(iter(parts[0]["runs"].values()))

        def missing(parts):
            parts.pop()

        def twice(parts):
            parts[1] = parts[0]

        def dropped(parts):
            parts[0]["runs"].popitem()

        def swapped(parts):
            runs = parts[-1]["runs"]
            name = next(iter(runs))
            runs[name] = runs.pop(name)

        def repatched(parts):
            parts[2]["artifacts"]["benchmarks/pandas/strftime.patch"] = "b" * 64

        def other_loop(parts):
            next(iter(parts[0]["libraries"].values()))["sha256"] = "b" * 64

        def one_copy_less(parts):
            parts[0]["libraries"].popitem()

        def other_host(parts):
            parts[0]["host"] = "pass"

        def other_pandas(parts):
            for m in parts:
                m["packages"]["pandas"] = "3.1.2"

        def other_python(parts):
            for m in parts:
                m["packages"]["python"] = "3.13.1"

        def other_texts(parts):
            first(parts)["output_sha256"] = "x"

        def other_columns(parts):
            first(parts)["input_sha256"] = "x"

        def other_seed(parts):
            first(parts)["seed"] = SEEDS[1]

        def exchanged_seeds(parts):  # part 0 has a single comparison
            one, two, _ = parts[0]["runs"].values()
            one["seed"], two["seed"] = two["seed"], one["seed"]

        def before_the_first_session_ended(parts):
            parts[0]["utc_start"] = good[0][1][-1]["utc_start"]

        def times_of_another_part(parts):
            for at in "utc_start", "utc_end":
                parts[3][at], parts[4][at] = parts[4][at], parts[3][at]

        def two_parts_at_once(parts):
            parts[4]["utc_start"] = parts[3]["utc_start"]

        def ends_before_it_starts(parts):
            parts[-1]["utc_end"] = parts[-2]["utc_end"]

        def fewer_rows(parts):
            first(parts)["units"] = 1

        def one_column(parts):
            first(parts)["columns"] = 1

        def no_faults(parts):
            first(parts)["page_faults"]["stock"] = []

        def not_mapped(parts):
            parts[0]["mapped"].pop()

        def exploratory(parts):
            parts[-1]["exploratory"] = True

        for spoil in (
            *(missing, twice, dropped, swapped, repatched, other_loop, one_copy_less),
            *(other_host, other_pandas, other_python, other_texts, fewer_rows),
            *(
                one_column,
                no_faults,
                not_mapped,
                exploratory,
                other_columns,
                other_seed,
            ),
            *(before_the_first_session_ended, times_of_another_part, two_parts_at_once),
            *(ends_before_it_starts, exchanged_seeds),
        ):
            bad = copy.deepcopy(good)
            spoil(bad[1][1])
            with self.subTest(spoil=spoil.__name__):
                self.assertRaises(ValueError, reader.read, bad, REVISION)

    def test_order_of_the_sessions(self):
        good = [session(11), session(14)]
        self.assertRaisesRegex(ValueError, "order", reader.read, good[::-1], REVISION)
        self.assertRaisesRegex(ValueError, "order", reader.read, good[:1], REVISION)
        self.assertRaisesRegex(ValueError, "order", reader.read, good[:1] * 2, REVISION)

    def test_every_pair_has_the_seeds_and_the_columns_of_the_others(self):
        def rows(change=lambda some: None):
            some = [
                {"seed": s, "input_sha256": f"i{s}", "output_sha256": f"o{s}"}
                for s in SEEDS * 4
            ]
            change(some)
            return {"a": some}

        reader.pairs(rows())
        for change, why in (
            (lambda some: some[4].update(seed=SEEDS[0]), "seeds"),
            (lambda some: some[4].update(seed=7), "seeds"),
            (lambda some: some.__delitem__(slice(None, None, 3)), "seeds"),
            (lambda some: some[5].update(input_sha256="x"), "columns"),
            (lambda some: some[0].update(output_sha256="x"), "columns"),
        ):
            self.assertRaisesRegex(ValueError, why, reader.pairs, rows(change))

    def test_reader_knows_the_build(self):
        with tempfile.TemporaryDirectory() as root:
            for name in driver.SOURCES:
                path = Path(root, name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(name)
            reader.built(ARTIFACTS, Path(root))
            for name in ARTIFACTS:  # the same other file in every part of both sessions
                bad = {**ARTIFACTS, name: "b" * 64}
                self.assertRaises(ValueError, reader.built, bad, Path(root))
            more = {**ARTIFACTS, "other": "b" * 64}
            self.assertRaises(ValueError, reader.built, more, Path(root))
            Path(root, driver.SOURCES[1]).write_text("another patch")
            self.assertRaises(ValueError, reader.built, ARTIFACTS, Path(root))

    def test_no_floor_moves_unseen(self):
        good = COMPARISONS.read_bytes()
        moved = good.replace(b"0.93", b"0.90")
        self.assertNotEqual(good, moved)

        def run(now=good, then=good, history=False, **jj):
            with tempfile.TemporaryDirectory() as root, with_jj(then, **jj):
                file = Path(root, reader.COMPARISONS)
                file.parent.mkdir()
                file.write_bytes(now)
                return reader.unmoved(REVISION, Path(root), history)

        self.assertEqual(run(), run(history=True))
        for no_history in NO_HISTORY:
            self.assertEqual(run(), run(**no_history))
            self.assertRaisesRegex(
                ValueError, "is not here", run, history=True, **no_history
            )
            self.assertRaisesRegex(
                ValueError, "before the sessions", run, moved, **no_history
            )
        self.assertRaisesRegex(ValueError, "before the sessions", run, moved)
        self.assertRaisesRegex(ValueError, "before the sessions", run, moved, moved)
        self.assertRaisesRegex(ValueError, "at the timed revision", run, good, moved)
        self.assertRaisesRegex(ValueError, "not in the timed", run, good, None)

    def test_the_constants_are_those_of_the_driver(self):
        self.assertEqual(reader.SOURCES, tuple(driver.SOURCES))
        files = [f"{reader.BUILD}/{name}" for name in reader.FILES]
        self.assertEqual(sorted(files), sorted(driver.BUILT))

    def test_the_whole_reader(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name, "benchmarks/evidence")
        root.mkdir(parents=True)
        (root / "pandas-strftime-today.txt").write_text(by_hand() + by_hand(31))
        floors = COMPARISONS.read_bytes()
        Path(folder.name, reader.COMPARISONS).write_bytes(floors)

        def run(change=lambda runs: None, *more, then=floors, **jj):
            found, said = [session(11), session(14)], []
            for _, parts, _ in found:
                for m in parts:
                    change(m["runs"])
            with (
                mock.patch.object(reader, "REVISION", REVISION),
                mock.patch.object(reader, "ROOT", root),
                mock.patch.object(reader, "sessions", lambda: found),
                mock.patch.object(reader, "built", lambda *_: None),
                mock.patch.object(reader, "says", lambda _, lines: said.extend(lines)),
                mock.patch.object(sys, "argv", ["reader", "--show", *more]),
                with_jj(then, **jj),
                contextlib.redirect_stdout(io.StringIO()) as out,
                contextlib.redirect_stderr(out),  # as tools/ci.py reads it
            ):
                reader.main()
            return said, out.getvalue()

        said, out = run()
        self.assertEqual(
            len(said), len(reader.ROWS) + 6 + 4 + 10
        )  # ten are expected to lose
        self.assertIn(reader.CELLS, out)
        self.assertEqual(run(lambda _: None, "--history"), (said, out))
        for no_history in NO_HISTORY:  # the same output, which tools/ci.py pins
            self.assertEqual(run(**no_history), (said, out))
            self.assertRaisesRegex(
                ValueError, "not here", run, lambda _: None, "--history", **no_history
            )
        moved = floors.replace(b"0.93", b"0.90")
        self.assertRaisesRegex(ValueError, "at the timed revision", run, then=moved)
        self.assertIn(
            "0 accidents, 0 small losses, 10 expected losses, 0 blocking, 0 parts", out
        )

        def slower(name, gain, seeds=SEEDS):
            def change(runs):
                for key, s in runs.items():
                    if key.startswith(f"pandas-{name}-stock") and s["seed"] in seeds:
                        s["median_speedup"] = gain
                        s["bootstrap_95"] = [gain, gain]

            return change

        self.assertIn("`iso-random-1`", run(slower("iso-random-1", 0.97))[0])
        self.assertRaisesRegex(
            ValueError, "blocking", run, slower("iso-random-1", 0.94)
        )
        few = slower("day-year-1000", 0.94, (11,))  # one in each arrangement
        self.assertRaisesRegex(ValueError, "blocking", run, few)
        for name, limit in reader.PRIMARY.items():
            self.assertRaisesRegex(ValueError, name, run, slower(name, limit))
        self.assertIn("`day-quarter-4000`", run(slower("day-quarter-4000", 0.93))[0])
        one = slower("day-quarter-4000", 0.92, (11,))
        self.assertRaisesRegex(ValueError, "blocking", run, one)
        self.assertRaisesRegex(
            ValueError, "blocking", run, slower("clock-minutes-1000", 0.94)
        )


class Today(unittest.TestCase):
    def test_what_a_user_can_write_today(self):
        said = list(reader.today(by_hand() + by_hand(31)))
        want = "| dt.strftime with the patch | 30 to 31 | 30 to 31 | 30 to 31 | 30 to 31 | 30 to 31 |"
        self.assertEqual(said[1], want)
        self.assertIn("| month_name, day_name and year |  | 10 | 10 | 10 |  |", said)
        want = "`%A` takes 30 to 31 ns a row instead of 1,650, but `day_name` takes 10"
        self.assertEqual(said[-1], want)
        self.assertEqual(len(said), 4 + 2)
        for wrong in (
            by_hand(),
            3 * by_hand(),
            2 * by_hand().replace("30.0 ns, equal", "30.0 ns, OTHER TEXTS", 1),
            2 * by_hand(lines=-1).replace("%A, dt.strftime:", "%A, something else:"),
            2 * by_hand().replace("month_name, day_name and year", "by hand"),
            2 * by_hand().replace("%A", "%a"),
        ):
            self.assertRaises(ValueError, list, reader.today(wrong))


class Decisions(unittest.TestCase):
    def test_two_losses_in_one_session_block(self):
        for lost, want in (
            ((), ""),
            ((3,), "accident"),
            ((5, 6), "accident"),  # one in each session
            ((0, 5), "BLOCKS"),
            ((7, 8), "BLOCKS"),
        ):
            rows = [{"median_speedup": 0.94 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge("clock-minutes-1000", rows), want, lost)
            edge = [{"median_speedup": 0.95 if i in lost else 2} for i in range(12)]
            self.assertEqual(reader.judge("clock-minutes-1000", edge), "")

    def test_an_expected_loss_has_a_floor(self):
        once = [
            *("day-daily-1000", "day-daily-10000", "day-half-10000", "day-half-2000"),
            *("day-quarter-10000", "day-quarter-4000", "day-third-10000"),
            "day-third-3100",
        ]
        short = ["day-few-1000", "day-none-1000"]
        self.assertEqual(sorted(reader.LOSING), sorted(once + short))
        self.assertLess(set(reader.LOSING), reader.KEPT)
        for names, floor in (once, 0.93), (short, 0.90):
            for low, want in (
                (floor - 0.001, "BLOCKS"),
                (floor, "expected loss"),
                (2, "expected loss"),
            ):
                rows = [{"median_speedup": low if i == 5 else 0.97} for i in range(12)]
                for name in names:
                    self.assertEqual(reader.judge(name, rows), want)
                for name in ("day-few-10000", "day-none-100000", "clock-minutes-1000"):
                    self.assertNotEqual(reader.judge(name, rows), "expected loss")

    def test_the_plan_names_the_limits(self):
        plan = Path(reader.__file__).with_name("pandas-strftime-plan.md").read_text()

        def limits(text):
            found = re.findall(r"\| (\d+) \|$", text, re.MULTILINE)
            return [int(n) for n in found]

        wanted = list(reader.PRIMARY.values())
        self.assertEqual(limits(plan), wanted)
        for n in wanted:
            self.assertNotEqual(
                limits(plan.replace(f"| {n} |", f"| {n + 1} |")), wanted
            )

    def test_what_the_page_says_first(self):
        def said(change=lambda runs: None):
            runs = {
                title(c): [
                    {
                        "median_speedup": 0.98,
                        "baseline_ns_per_unit": 1000.0,
                        "candidate_ns_per_unit": 1010.0,
                    }
                    for _ in range(12)
                ]
                for c in cells()
            }
            change(runs)
            return reader.fastest(runs), reader.slowest(runs), *reader.short(runs)

        first = (
            "With a day or a week in the format it is slower wherever each day occurs "
            "once, from 1,000 rows on: by "
        )
        fast, slow, *little = said()
        self.assertEqual(slow, f"{first}2%, up to 0.1 ms for 10,000 rows.")
        self.assertTrue(fast.endswith("and 1.0 to 1.0 for `%I:%M %p`"), fast)
        self.assertEqual([s.rsplit(" take ")[1] for s in little], ["10 µs more"] * 2)

        def lower(runs):
            runs["day-third-3100"][7]["median_speedup"] = 0.946
            runs["day-half-10000"][3]["candidate_ns_per_unit"] = 1031.0
            runs["clock-minutes-1000"][0]["median_speedup"] = 0.5  # not one of them
            runs["day-daily-1000"][2]["candidate_ns_per_unit"] = 3000.0  # 1,000 rows

        # 1 / 0.946 is 1.057, so the call takes 5.7% more time
        self.assertEqual(
            said(lower)[1], f"{first}2 to 6%, up to 0.3 ms for 10,000 rows."
        )

        def others(runs):
            runs["month-random-100000"][5]["median_speedup"] = 47.04
            runs["day-few-1000"][1]["candidate_ns_per_unit"] = 1003.6
            runs["day-none-1000"][2]["candidate_ns_per_unit"] = 990.0
            runs["clock-minutes-1000"][3]["candidate_ns_per_unit"] = 1054.1

        fast, _, empty, clock = said(others)
        self.assertIn(
            " 1.0 to 1.0 times as fast for `%b %d, %Y`, 1.0 to 47.0 for", fast
        )
        self.assertTrue(empty.endswith("are missing take 0 to 10 µs more"), empty)
        self.assertTrue(clock.endswith("another minute take 10 to 54 µs more"), clock)

    def test_report_names_every_loss(self):
        fine = {"median_speedup": 1.0, reader.FIELDS[0]: 1, reader.FIELDS[1]: 1}
        runs = {title(c): [dict(fine) for _ in range(12)] for c in cells()}
        runs["iso-random-1"][3]["median_speedup"] = 0.9
        for i in (1, 2):
            runs["day-year-1000"][i]["median_speedup"] = 0.94
        for name in ("mixed-random-1000", "day-year-10000"):  # the second is not kept
            for r in runs[name]:
                r["median_speedup"] = 0.97
        lines, lost = reader.report(runs)
        self.assertEqual(lost["accident"], ["iso-random-1"])
        self.assertEqual(lost["BLOCKS"], ["day-year-1000"])
        self.assertEqual(lost["small loss"], ["mixed-random-1000"])
        self.assertEqual(sorted(lost["expected loss"]), sorted(reader.LOSING))
        self.assertEqual(len(lines), 13)
        self.assertEqual(len(reader.report(runs, True)[0]), len(runs))


class Screens(unittest.TestCase):
    def test_the_plan_says_what_the_runs_gave(self):
        with contextlib.redirect_stdout(io.StringIO()):
            screens.main()

    def test_other_runs_are_refused(self):
        found = screens.read()
        for name, old, new in (
            ("first-seeds", "(0.85x)", "(0.84x)"),
            ("first-seeds", "(0.85x)", "(0.95x)"),
            ("more-seeds", "(0.98x)", "(0.94x)"),
            ("missing", "(0.617x)", "(0.577x)"),
            ("rehearsal", "0.933x", "0.923x"),
            ("second-arrangement", "0.946x", "0.956x"),
        ):
            self.assertTrue(old in found[name], (name, old))
            text = found[name].replace(old, new)
            with self.subTest(name=name, new=new), self.assertRaises(ValueError):
                said = screens.statements({**found, name: text})
                screens.says(screens.PLAN, list(said))


class Driver(unittest.TestCase):
    def test_the_hash_of_all_inputs_is_that_of_the_reader(self):
        def source(cell, _):
            return digest(title(cell).encode())

        with (
            mock.patch.object(driver, "Arms", mock.MagicMock()),
            mock.patch.object(driver, "columns", lambda *_: [mock.MagicMock()]),
            mock.patch.object(driver, "function", lambda cell: lambda _: title(cell)),
            mock.patch.object(driver, "result", str.encode),
            mock.patch.object(driver, "source", source),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            driver.inputs()
        *lines, (_, sha) = map(str.split, out.getvalue().splitlines())
        rows = {title(cell): [] for cell in cells()}
        for name, seed, *held in lines:
            both = zip(("input_sha256", "output_sha256"), held, strict=True)
            rows[name].append({"seed": int(seed), **dict(both)})
        self.assertEqual(len(lines), len(rows) * len(SEEDS))
        self.assertEqual(reader.inputs(rows), sha)

    def test_functions_that_differ(self):
        old = "import re\n\ndef f(a):\n    return a\n\nclass A:\n    x = 1\n    def g(self):\n        return 1\n"
        same = "# another place\n" + old.replace(
            "import re\n", "import re\nimport os\n"
        )
        self.assertEqual(driver.differ(old, same), [])
        for a, b, want in (
            ("return a", "return b", ["f"]),
            ("return 1", "return 2", ["A.g"]),
            ("    x = 1\n", "    x = 2\n", ["A."]),
            ("    def g", "    def h(self):\n        pass\n    def g", ["A.h"]),
        ):
            self.assertEqual(driver.differ(old, old.replace(a, b)), want)

    def test_stale_builds_are_refused(self):
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            Path(driver.BUILD).mkdir(parents=True)
            self.assertRaisesRegex(ValueError, "no finished build", driver.built)
            for arm in driver.ARMS:
                (driver.BUILD / arm).mkdir()
                (driver.BUILD / arm / "a.py").write_text(arm)
                sha = digest(arm.encode())
                (driver.BUILD / f"{arm}.files").write_text(f"{sha}  ./a.py\n")
            for name in (*driver.SOURCES, *driver.BUILT):
                path = Path(name)
                path.parent.mkdir(parents=True, exist_ok=True)
                if not path.exists():
                    path.write_text(name)
            names = [*driver.SOURCES, *driver.BUILT]
            lines = [f"{digest(Path(n).read_bytes())}  {n}\n" for n in names]
            stamp = driver.BUILD / "stamp"
            stamp.write_text("".join(lines))
            self.assertEqual(sorted(driver.built()), sorted(names))
            stamp.write_text("".join(lines[1:]))
            self.assertRaisesRegex(ValueError, "other files", driver.built)
            stamp.write_text("".join(lines))
            for path in (*map(Path, names), driver.BUILD / "pass/a.py"):
                kept_text = path.read_text()
                path.write_text(kept_text + "\n")
                self.assertRaisesRegex(
                    ValueError, "not that of the build", driver.built
                )
                path.write_text(kept_text)
            self.assertEqual(len(driver.built()), len(names))


if __name__ == "__main__":
    unittest.main()
