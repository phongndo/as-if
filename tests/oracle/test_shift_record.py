"""Check the parsed experiment before consulting its archive hash."""

import gzip
import json
import os
import unittest
from unittest.mock import patch

import sample_link
import shift_cases
import shift_decisions as decision
import shift_joint as joint
import shift_ranges as ranges
import shift_record as record
import shift_rows as rows
import shift_trig as trig
from shift_rows import Counts, Trace


class ShiftRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.clean = json.loads(gzip.decompress(record.RECORD.read_bytes()))
        record.metadata(cls.clean)
        cls.size = len(cls.clean["sites"])

    def rejects(self, key, value, diagnostic):
        with self.subTest(key=key), self.assertRaisesRegex(ValueError, diagnostic):
            record.metadata(self.clean | {key: value})

    def test_provenance(self):
        self.rejects("schema", True, "schema")
        self.rejects("sweep", self.clean["end"], "sweep order")
        self.rejects("command", ["@/check", "16", "sample"], "sweep command")
        self.rejects("commands", self.clean["commands"][1:], "build commands")
        self.rejects("sources", {}, "regenerate")
        self.rejects(
            "built", self.clean["built"] | {"candidate.o": "f" * 64}, "candidate"
        )
        self.rejects("control", {}, "shift fault")
        control = self.clean["control"]
        for altered in ({"count32": True}, {"repeat": 1}, {"second": 31}):
            wrong = control | {"trials": control["trials"] | altered}
            self.rejects("control", wrong, "shift fault")
        for path in ("check", "probe.o"):
            self.rejects("built", self.clean["built"] | {path: "0" * 64}, "changed")

    def test_sample_link(self):
        rest = "-L/store/lib -rpath /other/lib"
        for out in ("/a/outputs/out", "/longer/checkout/outputs/out"):
            prefix = f"-rpath {out}/lib"
            for flags, expected in (
                (f"{prefix}  {rest}", rest),
                (prefix, ""),
                (f"{prefix}64 {rest}", f"{prefix}64 {rest}"),
                (rest, rest),
            ):
                with (
                    self.subTest(flags=flags),
                    patch.dict(os.environ, out=out, NIX_LDFLAGS=flags),
                ):
                    with sample_link.environment():
                        self.assertEqual(os.environ["NIX_LDFLAGS"], expected)
                    self.assertEqual(os.environ["NIX_LDFLAGS"], flags)

    def test_sample_files(self):
        archived = self.clean["built"]
        built = archived | {"check": sample_link.LINKS["check"][1]}
        sample_link.verify(built, archived, "check")
        for name in built:
            with (
                self.subTest(name=name),
                self.assertRaisesRegex(ValueError, f"changed {name}"),
            ):
                sample_link.verify(built | {name: "0" * 64}, archived, "check")
        with self.assertRaisesRegex(ValueError, "unreviewed check link"):
            sample_link.verify(built, built, "check")
        with self.assertRaisesRegex(ValueError, "file list"):
            sample_link.verify(built | {"extra": "0" * 64}, archived, "check")

    def test_locations(self):
        both = [s for s in self.clean["sites"] if s[2] == 4254]
        self.assertEqual(len(both), 2)
        self.assertEqual(ranges.locate(both, "tgammaf", 4254), 0)
        self.assertEqual(ranges.locate(both[::-1], "tgammaf", 4254), 1)
        for wrong in (both[1:], both + both[:1]):
            with self.assertRaisesRegex(ValueError, "missing or duplicated"):
                ranges.locate(wrong, "tgammaf", 4254)
        site, *rest = self.clean["sites"]
        for index, replacement, reason in (
            (0, "asif_mc_other", "site manifest"),
            (2, site[2] + 1, "location"),
            (5, "not_an_operand", "operands"),
            (1, 32 if site[1] == 64 else 64, "different header"),
        ):
            changed = list(site)
            changed[index] = replacement
            self.rejects("sites", [changed, *rest], reason)

    def test_calls(self):
        original = self.clean["sample"]["raw"]
        for index, replacement, why in (
            (0, "group 1", "repeated group"),
            (1, original[1].replace(" 256 ", " 255 ", 1), "reordered entry"),
            (2, original[2].split()[0], "incomplete input partition"),
            (2, "trace 1", "malformed trace"),
        ):
            with self.subTest(line=index), self.assertRaisesRegex(ValueError, why):
                rows.parse(
                    [*original[:index], replacement, *original[index + 1 :]],
                    self.size,
                    "sample",
                )

    def test_sum_and_footer(self):
        original = self.clean["sample"]["raw"]
        with self.assertRaisesRegex(ValueError, "extra output"):
            rows.parse([*original, "ignored"], self.size, "sample")
        changed = list(original)
        fields = changed[1].split()
        fields[3] = f"{int(fields[3], 16) ^ 1:016x}"
        changed[1] = " ".join(fields)
        with self.assertRaisesRegex(ValueError, "sample sums"):
            rows.parse(changed, self.size, "sample")

    def test_projection(self):
        # Merging two distinct failed trace IDs with the same verdict
        # would lose the reached sites. Keep the counts and totals intact.
        a, b = Trace(3, 1, 0), Trace(1, 1, 0)
        table = {((0, a),): Counts(2, 4, 12), ((0, b),): Counts(2, 5, 11)}
        expected = {(0, a): Counts(2, 4, 12), (0, b): Counts(2, 5, 11)}
        rows.projected(table, expected)
        for x, y in (
            (Counts(2, 4, 11), Counts(2, 5, 12)),
            (Counts(2, 5, 12), Counts(2, 4, 11)),
            (Counts(3, 4, 12), Counts(1, 5, 11)),
        ):
            with self.subTest(a=x), self.assertRaisesRegex(ValueError, "projection"):
                rows.projected(table, {(0, a): x, (0, b): y})

    def test_categories(self):
        # Distinct visits to one site can fail both ways.
        def encode(*values):
            return [f"{x:016x}" for x in values]

        self.assertEqual(rows.parse_trace(encode(1, 1, 1), 2).bad, 1)
        for invalid in ((2, 1, 0), (1, 0, 2), (4, 0, 0)):
            with self.assertRaisesRegex(ValueError, "reach mask"):
                rows.parse_trace(encode(*invalid), 2)
        for labels in (["0.0"], ["0.2"], ["1.1"], ["0.1", "0.1"]):
            with self.assertRaisesRegex(ValueError, "joint index"):
                rows.batch_key(labels, [[Trace(1, 1, 0)]])
        with self.assertRaisesRegex(ValueError, "passing trace"):
            rows.batch_key(["0.1"], [[Trace(1, 0, 0)]])

    def test_incomplete_summary(self):
        # Even the right population, first word and sum need not establish
        # the membership of a row. The live cursor is a separate check.
        def summarize(parts):
            return [Counts(len(s), min(s), sum(s)) for s in parts]

        self.assertEqual(
            summarize([{0, 2, 5}, {1, 3, 4}]), summarize([{0, 3, 4}, {1, 2, 5}])
        )

    def test_residue_classes(self):
        for period in range(1, 8):
            for lo in range(2 * period):
                for hi in range(lo, 2 * period + 1):
                    for a in range(period + 1):
                        for b in range(a, period + 1):
                            literal = [k for k in range(lo, hi) if a <= k % period < b]
                            self.assertEqual(
                                ranges.residues(lo, hi, period, a, b),
                                Counts(len(literal), literal[0], sum(literal))
                                if literal
                                else None,
                            )

    def test_product(self):
        trig.controls()
        # A strided argument is crucial when two tests observe the same word.
        digits, _ = trig.constants()
        for exponent in range(142, 255):
            index, shift = divmod(exponent - 120, 32)
            p = 0
            for i in range(index, index + 4):
                piece = digits[i] << shift | digits[i + 1] >> (32 - shift)
                p = p << 32 | (piece & 0xFFFFFFFF)
            for step in (1, 2, 32, 512):
                start = exponent * trig.N + 113
                actual = dict(joint.high_bit(p, start, step, 257))
                inputs = range(start, start + step * 257, step)
                by_bit = {0: [], 1: []}
                for x in inputs:
                    bit = (p * (trig.N + x % trig.N) >> 125) & 1
                    by_bit[bit].append(x)
                self.assertEqual(
                    actual,
                    {
                        k: Counts(len(xs), xs[0], sum(xs))
                        for k, xs in by_bit.items()
                        if xs
                    },
                )

    def test_joint_failures(self):
        predicted = joint.predictions()
        data = rows.Observations(
            {},
            {
                tuple((e, Trace(n | o, n, o)) for e, n, o in key): part
                for key, part in predicted.items()
            },
            {},
        )
        self.assertEqual(joint.verify(data), len(predicted))
        first = data.batches.pop(())
        with self.assertRaisesRegex(ValueError, "signatures"):
            joint.verify(data)
        data.batches[()] = first._replace(total=first.total + 1)
        with self.assertRaisesRegex(ValueError, "simultaneous inputs"):
            joint.verify(data)

    def test_decisions(self):
        self.assertEqual(list(decision.subsets(5)), [0, 1, 4, 5])
        with self.assertRaisesRegex(ValueError, "no strategy"):
            decision.strategy(range(4), [1, 2], 1)
        active = sum(
            1 << i for i in (87, 124, *decision.GROUPS[0], *decision.GROUPS[1])
        )
        words = {1: (1 << 87,), 2: (1 << 124,)}
        with self.assertRaisesRegex(ValueError, "mixes"):
            decision.solve({**words, 3: ((1 << 43) | (1 << 85),)}, active)
        with self.assertRaisesRegex(ValueError, "hidden distinction"):
            decision.solve({**words, 3: ((1 << 43) | (1 << 87),)}, active)

    def test_replies(self):
        width = shift_cases.WIDTH
        pattern = (1 << 16).to_bytes(width, "little")
        zero = bytes(width)
        words = ["00000000", "80000000"]
        table = {words[0]: [(16, 1)], words[1]: [(16, 2)]}

        def check(reply):
            return shift_cases.check_verdicts(reply, words, table, [1, 2])

        self.assertEqual(check(pattern + zero + zero + pattern), (2, [2, 2]))
        with self.assertRaisesRegex(ValueError, "truncated"):
            check(pattern + zero)
        with self.assertRaisesRegex(ValueError, "wrong verdict"):
            check(zero + pattern + pattern + zero)
        with self.assertRaisesRegex(ValueError, "padding"):
            pad = (1 << (8 * width - 1)).to_bytes(width, "little")
            check(pattern + zero + pad + pattern)

    def test_witnesses(self):
        def row(x, n, o):
            return f"0 {x:08x} {1:016x} {n:016x} {o:016x}"

        expected = {(0, 0): Trace(1, 1, 0), (0, 1): None}
        rows.check_witnesses(expected, [row(0, 1, 0), row(1, 0, 0)], 1)
        for invalid in (
            [row(0, 0, 1), row(1, 0, 0)],
            [row(0, 1, 0), row(1, 0, 1)],
            [row(0, 1, 0)],
            [row(0, 1, 0), row(0, 1, 0)],
        ):
            with self.assertRaises(ValueError):
                rows.check_witnesses(expected, invalid, 1)


if __name__ == "__main__":
    unittest.main()
