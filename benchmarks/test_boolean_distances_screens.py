"""The page and the plan on boolean distances say what their exploratory record holds, and the reader refuses what it should."""

import contextlib
import gzip
import io
import itertools
import json
import re
import unittest
from pathlib import Path
from unittest import mock

import boolean_distances_screens as screens

HERE = Path(__file__).parent


def rows(text, name):
    """The rows of a marked table without its head, as lists of cells."""
    [table] = re.findall(
        rf"<!-- {name} -->\n(.*?)<!-- end of {name} -->", text, re.DOTALL
    )
    lines = table.splitlines()[2:]
    return [[c.strip() for c in line.strip("|").split("|")] for line in lines]


class Case(unittest.TestCase):
    def setUp(self):
        self.record = json.loads(gzip.decompress(screens.RECORD.read_bytes()))
        self.plan = (HERE / "boolean-distances-plan.md").read_text()
        self.page = (HERE / "../docs/boolean-distances.md").read_text()
        self.scan = [c for part in self.record["scan"] for c in part["cells"]]


class Rule(Case):
    """The scan that chose the two limits, and the run that failed twice."""

    def test_the_rule_gives_the_limits_of_the_patch(self):
        (c0, columns), (p0, least) = screens.limits(self.scan)
        self.assertEqual(screens.compiled(), [columns, least])
        cells = len(self.record["scan"][0]["cells"])
        for text in (
            f"{cells:,} cells on each CPU): C0 is {c0} columns and P0 is {p0} pairs",
            f"**{columns} columns and {least} pairs for each row**",
            f"{', '.join(map(str, screens.COLUMNS))}. C0 is",
            f"{', '.join(map(str, screens.PAIRS))}. P0 is",
        ):
            self.assertIn(text, self.plan)
        # hamming sets both.
        one = screens.limits([c for c in self.scan if c[0] == "hamming"])
        self.assertEqual(one, screens.limits(self.scan))

    def test_one_more_loss_moves_a_limit(self):
        narrow = [c for c in self.scan if c[1] == "bool" and c[3] == 48]
        looks = [c for c in self.scan if c[1] == "late" and c[3] >= 48]
        looks = [c for c in looks if 64 <= screens.pairs(c) < 100]
        for cell, want in ((narrow[0], (96, 64)), (looks[0], (48, 150))):
            form = next(iter(cell[4].values()))
            kept, form[2] = form[2], 0.9499
            (_, columns), (_, least) = screens.limits(self.scan)
            self.assertEqual((columns, least), want)
            form[2] = kept
        for c in self.scan:
            c[4] = {"many": [1e-6, 1, 0.5]}
        self.assertRaisesRegex(ValueError, "no step", screens.limits, self.scan)

    def test_what_the_first_try_found(self):
        first, second = (screens.failures(c["cells"]) for c in self.record["checks"][0])
        self.assertFalse(first[1] + second[1])  # none is unclear
        cells = len(self.record["checks"][0][0]["cells"])
        lost = first[0] + second[0]
        columns = [c[3] for c in lost]
        seconds, _, ratio = zip(*map(screens.value, lost), strict=True)
        more = max((1 / r - 1) * s * 1e6 for s, r in zip(seconds, ratio, strict=True))
        self.assertEqual(sum(c[1] == "bool" for c in lost), 1)
        for text in (
            f"{len(first[0])} of {cells:,} cells failed on CPU 11 and {len(second[0])} on CPU 14",
            f"with {min(columns)} to {max(columns)} columns",
            f"up to {more:.2f} microseconds more a call, and the ratio fell to {min(ratio):.2f}",
        ):
            self.assertIn(text, self.plan)
        self.assertIn(
            f"| {len(first[0])} and {len(second[0])} | 0 and 0 | {min(ratio):.2f} | "
            f"{min(columns)} to {max(columns)} columns |",
            self.page,
        )

    def test_what_the_second_try_found(self):
        first, second = (screens.failures(c["cells"]) for c in self.record["checks"][1])
        fail, unclear = first[0] + second[0], first[1] + second[1]
        lost = fail + unclear
        more = [(1 / r - 1) * s * 1e9 for s, _, r in map(screens.value, lost)]
        kinds = [c[1] == "bool" for c in fail]
        low = min(screens.value(c)[2] for c in fail)
        unsure = min(screens.value(c)[2] for c in unclear)
        doubles = len(fail) - sum(kinds)
        for text in (
            f"{len(first[0])} cells failed on CPU 11 and {len(second[0])} on CPU 14",
            f"In {len(first[1])} and {len(second[1])} more the control was off",
            f"All {len(lost)} have 3, 5 or 8 columns, or 47 columns and a single pair",
            f"took {min(more):.0f} to {max(more):.0f} ns more a call",
            f"The lowest ratio is {low:.3f}, and {unsure:.3f} among the unclear ones",
            f"{sum(kinds)} of the {len(fail)} that failed hold booleans and {doubles} hold doubles",
        ):
            self.assertIn(text, self.plan)
        for _, _, shape, columns, _ in lost:
            self.assertTrue(columns in (3, 5, 8) or (columns, sum(shape)) == (47, 2))
        took = [screens.value(c)[0] * 1e6 for c in lost]
        cells = len(self.record["checks"][1][0]["cells"])
        for text in (
            f"| {len(first[0])} and {len(second[0])} | {len(first[1])} and {len(second[1])} | {low:.3f} |",
            f"{min(more):.0f} to {max(more):.0f} ns more, on calls of {min(took):.2f} to {max(took):.2f} microseconds",
            f"There were {cells:,} on each of two CPUs",
        ):
            self.assertIn(text, self.page)

    def test_a_cell_with_a_bad_control_is_no_pass(self):
        def cell(control, ratio):
            return ["dice", "bool", [2], 3, {"many": [1e-6, control, ratio]}]

        lost, unclear, fine = cell(1.019, 0.94), cell(1.021, 0.94), cell(1.5, 0.95)
        found = screens.failures([lost, unclear, fine])
        self.assertEqual(found, ([lost], [unclear]))


class Diagnoses(Case):
    def test_the_counted_instructions(self):
        found = screens.more_work(self.record)
        self.assertEqual(len(self.record["counts"]), 104)
        for named, call in itertools.product((True, False), ("cdist", "pdist")):
            (a, b), (c, d) = found[named, call, "again"], found[named, call, "wheel"]
            self.assertEqual(found[named, call, "wheel"], found[named, call, "copy"])
            again = f"{a}" if a == b else f"{a} to {b}"
            text = f"`{call}` ran {again} more than `again` and {c} to {d} more than the wheel"
            self.assertIn(text, self.plan)
        some = [n for call in ("cdist", "pdist") for n in found[True, call, "again"]]
        self.assertIn(f"{min(some)} to {max(some)} instructions more", self.page)

    def test_the_functions_with_other_code(self):
        other = self.record["functions"]["other code"]
        reaches = self.record["functions"]["reaches other code"]
        both = self.record["functions"]["in both builds"]
        named = re.compile(rf"({'|'.join(screens.METRICS)})distance", re.IGNORECASE)
        free = [f for f in other if not named.search(f)]
        self.assertIn(
            f"other machine code for {len(other)} of the {both} functions that both builds "
            f"have. {len(free)} of them name none of the seven metrics",
            self.page,
        )
        for name in ("cpp_function::dispatcher(", "::get_descriptor("):
            self.assertEqual(sum(name in f for f in free), 1)

        def methods(call, names):
            return {
                m for f in names for m in re.findall(rf"::{call}<(\w+)Distance>", f)
            }

        self.assertEqual(len(methods("pdist", other)), 14)
        self.assertEqual(methods("pdist", free), methods("cdist", reaches))
        self.assertEqual(len(methods("cdist", other)), 7)
        self.assertEqual(len(methods("cdist", reaches)), 7)
        self.assertFalse(methods("cdist", other) & methods("cdist", reaches))
        self.assertTrue({"Euclidean", "CityBlock"} <= methods("cdist", reaches))

    def test_the_tiny_calls(self):
        found = screens.tiny(self.record, "again")
        self.assertIn(f"{len(self.record['tiny'][0]['cells'])} cells", self.page)
        self.assertTrue(all(c[3] < 48 for c in self.record["tiny"][0]["cells"]))
        arms = (
            ["wheel-0", "wheel-1"],
            ["again-1"],
            ["patch-0", "patch-1"],
            ["patch-alt-0", "patch-alt-1"],
        )
        table = rows(self.page, "tiny")
        self.assertEqual(len(table), len(arms))
        for (_, *cells, extra), names in zip(table, arms, strict=True):
            for cpu, text in zip((11, 14), cells, strict=True):
                want = ", ".join(str(found[cpu, a][0]) for a in names)
                self.assertEqual(text, want)
            more = [found[cpu, a][3] for cpu in (11, 14) for a in names]
            self.assertEqual(extra, f"{min(more):.1f} to {max(more):.1f} ns")

        def lowest(name):
            return min(v[1] for (_, arm), v in found.items() if arm in name)

        patch, wheel = lowest(arms[2]), lowest(arms[0])
        self.assertIn(
            f"down to {patch:.3f} for the patch, and to {wheel:.3f}", self.page
        )
        self.assertIn(
            f"of the patch is {patch:.3f}, and that of the wheel {wheel:.3f}", self.plan
        )
        for text in (
            "{} and {} cells of the patch were below 0.95 on CPU 11 for its two files, "
            "and {} and {} on CPU 14".format(
                *(found[cpu, a][0] for cpu in (11, 14) for a in arms[2])
            ),
            "At other places they were {} and {}, then {} and {}".format(
                *(found[cpu, a][0] for cpu in (11, 14) for a in arms[3])
            ),
            "The wheel had {} and {}, then {} and {}".format(
                *(found[cpu, a][0] for cpu in (11, 14) for a in arms[0])
            ),
        ):
            self.assertIn(text, self.plan)
        other = screens.tiny(self.record, "again", ("other",))
        ratios = [other[cpu, a][2] for cpu in (11, 14) for a in arms[2]]
        self.assertIn(
            f"their median was {min(ratios):.2f} to {max(ratios):.2f} of", self.page
        )


class Tables(Case):
    def test_the_first_look_is_that_of_the_plan(self):
        look = screens.first_look(self.record)
        small, large = (500, 100), (2000, 1024)
        for metric, shape, way, text in (
            ("jaccard", small, "patch", "| 31.6 | Half of the first look"),
            ("jaccard", small, "words", "by hand gained 15.3 there"),
            ("jaccard", large, "patch", "| 111 at 2000 x 1024 |"),
            ("jaccard", large, "blas", "By hand it was 57 |"),
            ("hamming", small, "patch", "| 7.8 |"),
            ("hamming", small, "blas", "By hand it was 4.6 |"),
            ("hamming", large, "patch", "| 25 at 2000 x 1024 |"),
            ("jaccard", small, "patch f8", "| 31.4 |"),
        ):
            self.assertIn(text, self.plan)
            number = max(re.findall(r"[\d.]+", text.split("at ")[0]), key=float)
            digits = len(number.partition(".")[2])
            self.assertEqual(f"{look[metric, shape, way]:.{digits}f}", number)

    def test_the_quiet_run_is_that_of_the_page(self):
        times = screens.quiet(self.record)
        table = rows(self.page, "quiet")
        self.assertEqual(len(table), 12)
        self.assertEqual({row[0].strip("`") for row in table}, set(screens.METRICS))
        for metric, shape, *cells in table:
            found = times[(metric.strip("`"), *map(int, shape.split(" x ")), "bool")]
            for arm, text in zip(("patch", "blas", "words"), cells, strict=True):
                self.assertEqual(
                    text, f"{found[arm]:.{0 if found[arm] >= 100 else 1}f}"
                )
        # Against the better way by hand, for all tables of the run that take bits
        gains = [
            t["patch"] / max(t["blas"], t["words"])
            for (_, _, columns, _), t in times.items()
            if columns >= 48 and "blas" in t
        ]
        self.assertIn(
            f"{min(gains):.1f} to {max(gains):.1f} times as fast as", self.page
        )
        self.assertIn(
            f"gave {1 / max(gains):.2f} to {1 / min(gains):.2f} of the patch's factor",
            self.page,
        )
        by_hand = times["hamming", 100, 20, "bool"]
        self.assertIn(
            f"({by_hand['blas']:.2f} and {by_hand['words']:.2f} times its speed)",
            self.page,
        )

    def test_dice_on_main(self):
        ms = {tuple(map(str, t[:4])): t[4] for t in self.record["quiet"]["times"]}
        found = [
            ms["dice", shape, "bool", "main"] / ms["dice", shape, "bool", "again"]
            for shape in ("[500, 100]", "[2000, 1024]")
        ]
        text = "took {:.1f} times as long as in 1.18.1 for 500 x 100 and {:.1f} times"
        self.assertIn(text.format(*found), self.page)

    def test_the_modules(self):
        table = [row[1].strip("`") for row in rows(self.page, "modules")]
        modules = self.record["modules"]
        places = self.record["tiny"][0]["sha256"]
        self.assertEqual(
            table,
            [
                self.record["scan"][0]["wheel_sha256"],
                modules["again"],
                modules["patch"],
                places["patch-alt"],
                self.record["quiet"]["patch_sha256"],
                modules["main patch"],
            ],
        )
        self.assertEqual(places["wheel"], table[0])
        self.assertIn(places["patch-alt"], self.plan)
        # Both tries of point 6 timed a form of the table
        tried = [both[0]["patch_sha256"] for both in self.record["checks"]]
        self.assertEqual(tried, [table[4], table[2]])

    def test_the_share_of_the_wheel(self):
        share = f"{self.record['instructions_as_the_wheel']:.1%} of the instructions"
        self.assertIn(f"has {share} of the wheel", self.plan)
        self.assertIn(f"has {share} of the wheel", self.page)


class Results(Case):
    def test_the_compared_calls(self):
        calls = self.record["random_calls"]
        patched = [c for c in calls if "patch" in c["new"]]
        self.assertEqual({c["old"] for c in patched}, {"wheel", "main"})
        [copy] = [c for c in calls if c not in patched]
        self.assertEqual(
            (copy["old"], copy["new"], copy["differ"]), ("wheel", "again", 0)
        )
        total = sum(c["calls"] for c in patched)
        different = sum({c["seed"]: c["calls"] for c in patched}.values())
        differ = sum(c["differ"] for c in patched)
        for text in (
            f"{different:,} random calls, each compared in four pairs",
            f"{differ} of {total:,} comparisons differ",
            f"0 of {copy['calls']:,} random calls differ from the wheel",
        ):
            self.assertIn(text, self.page)
        self.assertEqual(total, 4 * different)

    def test_the_border_cases(self):
        first, second = self.record["borders"]
        self.assertEqual(first["checks"], second["checks"])
        cases = sum(first["checks"].values())
        self.assertIn(
            f"{cases:,} border cases on each of the two sources, 0 faults", self.page
        )
        self.assertEqual(first["faults"] + second["faults"], 0)

    def test_the_planted_errors(self):
        planted = self.record["planted"]
        self.assertEqual(len({name for name, _ in planted}), len(planted))
        n = len(planted)
        self.assertIn(f"{n} errors planted in the C++ code", self.page)
        self.assertIn(f"{n} found, 0 missed", self.page)
        self.assertTrue(all(by for _, by in planted))


class Reader(Case):
    def refused(self, message, change):
        change(self.record)
        data = gzip.compress(json.dumps(self.record).encode())
        with (
            mock.patch.object(screens, "RECORD", mock.Mock(read_bytes=lambda: data)),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            self.assertRaisesRegex(ValueError, message, screens.main)

    def test_reads_the_record(self):
        with contextlib.redirect_stdout(io.StringIO()) as told:
            screens.main()
        self.assertIn("limits 48 columns and 100 pairs", told.getvalue())
        self.assertIn("54 planted errors, all found", told.getvalue())

    def test_refuses_other_limits(self):
        with mock.patch.object(screens, "compiled", lambda: [48, 50]):
            self.refused("the patch has other", lambda _: None)

    def test_refuses_a_difference(self):
        self.refused("results differ", lambda r: r["random_calls"][0].update(differ=1))

    def test_refuses_a_fault_at_a_border(self):
        self.refused("results differ", lambda r: r["borders"][1].update(faults=1))

    def test_refuses_a_missed_error(self):
        self.refused("was missed", lambda r: r["planted"][3].__setitem__(1, []))

    def test_refuses_a_check_of_other_limits(self):
        self.refused(
            "check of other limits", lambda r: r["checks"][1][0].update(limits=[48, 99])
        )


if __name__ == "__main__":
    unittest.main()
