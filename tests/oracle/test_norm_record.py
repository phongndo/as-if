"""Challenge the norm counts, boundary cases and archive before its digest check."""

import copy
import json
import re
import tempfile
import unittest
from pathlib import Path

import norm_check
import norm_extrema
import norm_loss
import norm_quick as quick
import norm_record as audit
import norm_run


def edit(line, name, change):
    altered, hits = re.subn(
        rf"(?<= ){name}=(-?\d+)",
        lambda match: f"{name}={int(match[1]) + change}",
        line,
    )
    if hits != 1:
        raise AssertionError(name)
    return altered


class Census(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.clean = json.loads(audit.RECORD.read_bytes())

    def reject(self, **changes):
        self.assertNotEqual(self.clean | changes, self.clean)
        with self.assertRaises(ValueError):
            audit.verify(self.clean | changes)

    def test_counts(self):
        live, costs = audit.read(audit.RECORD)
        self.assertEqual(live["calls"], 31973523680)
        self.assertEqual(live["wrong"], 3618773080)
        self.assertEqual(
            [costs[k]["minimum"] for k in ("root", "sum")], [231906128, 131033992]
        )

    def test_wrong_build(self):
        self.reject(finished=self.clean["started"])
        self.reject(jobs=True)
        self.reject(compiler="unknown")
        self.reject(binaries={})
        self.reject(
            sources=self.clean["sources"] | {"tests/oracle/norm_view.cpp": "0" * 64}
        )
        build = copy.deepcopy(self.clean["build"])
        build[0].append("-ffast-math")
        self.reject(build=build)

    def test_coverage(self):
        for field in ("census", "cross"):
            self.reject(**{field: edit(self.clean[field], "rows", -1)})
        self.reject(cross=edit(self.clean["cross"], "visits", -1))
        self.reject(table_bytes=self.clean["table_bytes"] - 16)
        self.reject(view=self.clean["view"][:-1])

    def test_live(self):
        for name in [
            "rows",
            "calls",
            "mixed",
            "ties",
            "wrong",
            "sub",
            "overflow",
            "want",
        ]:
            self.reject(live=edit(self.clean["live"], name, -1))
        self.reject(live=edit(self.clean["live"], "host_wrong", 1))
        self.reject(live=self.clean["live"] + " wrong=0")
        self.reject(live=self.clean["live"].replace("overflow=16", "overflow=016"))
        # A swapped witness is numerically just as good, but it cannot
        # be the first disagreement in signed input order.
        first = audit.first_wrong()
        self.assertEqual(first, (0x02003A14, 0x5A97, 0x02003A15))
        x, y, _ = first
        moved = self.clean["live"].replace(f"x={x} y={y}", f"x={y} y={x}")
        with self.assertRaisesRegex(ValueError, "first host"):
            audit.verify(self.clean | {"live": moved})

    def test_mpfr(self):
        for name in (
            "below",
            "above",
            "minus",
            "plus",
            "overflow",
            "ties",
            "x",
            "want",
        ):
            self.reject(audit=edit(self.clean["audit"], name, -1))

    def test_wrong_group(self):
        lines = self.clean["view"]
        self.reject(view=[lines[1], lines[0], *lines[2:]])
        for key in ("n", "k", "x", "sk", "sn", "odd", "d", "offset", "overflow"):
            self.reject(view=[edit(lines[0], key, 1), *lines[1:]])

    def test_gap_and_collision(self):
        for tag, key in (
            ("gap", "wrong"),
            ("gap", "ties"),
            ("collision", "k"),
            ("collision", "side"),
        ):
            lines = self.clean["view"].copy()
            i = next(i for i, line in enumerate(lines) if line.startswith(tag))
            lines[i] = edit(lines[i], key, 1)
            self.reject(view=lines)

    def test_lost_pairs(self):
        # Alter both a class and its partner without changing their total.
        lines = self.clean["view"].copy()
        lines[-1] = edit(edit(lines[-1], "upper", 1), "lower", -1)
        self.reject(view=lines)
        lines = self.clean["view"].copy()
        lines[-2] = edit(lines[-2], "minimum", -1)
        self.reject(view=lines)
        checks = copy.deepcopy(self.clean["independent"])
        checks["d11"]["too_low"] += 1
        checks["d11"]["too_high"] -= 1
        self.reject(independent=checks)

    def test_cross_platform(self):
        for host, (name, _) in audit.PORTS.items():
            record = json.loads(audit.RECORD.with_name(name).read_bytes())
            audit.verify_port(record, host, self.clean)
            for change in (
                {"table": "0" * 64},
                {"core": "0" * 40},
                {"commands": record["commands"][1:]},
                {"faults": {}},
                {"quick": record["quick"] | {"host_other": 1}},
                {"quick": record["quick"] | {"got": 0}},
                {"live": edit(record["live"], "calls", -8)},
            ):
                with self.assertRaises(ValueError):
                    audit.verify_port(record | change, host, self.clean)

    def test_matching_error_counts_are_insufficient(self):
        for host, (name, _) in audit.PORTS.items():
            record = json.loads(audit.RECORD.with_name(name).read_bytes())
            live = edit(record["live"], "host_other", 1)
            with self.assertRaisesRegex(ValueError, "host results differ"):
                audit.verify_port(
                    record | {"live": live}, host, self.clean | {"live": live}
                )

    def test_ambiguous_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "norm.json"
            data = norm_run.encode(self.clean)
            for raw in (data + b"\n", b'{"revision":"omitted",' + data[1:]):
                path.write_bytes(raw)
                with self.assertRaises(ValueError):
                    audit.read(path)


class Integer(unittest.TestCase):
    def test_fibers(self):
        with tempfile.TemporaryDirectory() as tmp:
            table = Path(tmp) / "hits"
            data = b"".join(quick.ROW.pack(*entry) for entry in quick.EXAMPLES)
            table.write_bytes(data)
            totals, expected = quick.fixture()
            self.assertEqual(totals["calls"], 22056)
            self.assertEqual(norm_loss.loss(table), expected)
            for bad in (
                data[:-1],
                data + data,
                data[:16] + data,
                b"",
                quick.ROW.pack(0, 1, 2**24 + 1, 2**24),
            ):
                table.write_bytes(bad)
                with self.assertRaises(ValueError):
                    norm_loss.loss(table)

    def test_direct_integer_rounding(self):
        self.assertEqual(len(norm_check.small(7)), 33)
        self.assertEqual(
            norm_check.endpoints(),
            {"thresholds": 12, "witnesses": 6, "overflow_inexact": 0},
        )
        for p in (2, 11):
            with self.assertRaises(ValueError):
                norm_check.small(p)

    def test_extreme_boundaries(self):
        for example in norm_extrema.bounds().values():
            d, n, k, x = (example[field] for field in ("d", "n", "k", "x"))
            up, _ = norm_loss._observe(d, n, k, x)
            self.assertEqual(up, k % 4 == 1)
            score = example["excess_floor"]
            # Independent comparison with the squares of the interval ends.
            signed = score if up else -score - 1
            center = (k << 96) + signed
            exact = ((x * x << (2 * d)) + n * n) << (192 - 2 * d)
            self.assertLess(center**2, exact)
            self.assertLess(exact, (center + 1) ** 2)
