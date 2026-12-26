"""Check the translation drivers' inventories, operands and historical inputs offline.

The Lean checks here inspect the source tables and guards. Running the two
executables and comparing their output words with C belongs to the oracle targets.
"""

import hashlib
import re
import struct
import sys
import unittest
from contextlib import chdir
from fractions import Fraction
from itertools import batched, product
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT), *sys.path]):
    from tests.oracle import lean_core64_run as f64
    from tests.oracle import lean_core_run as f32
    from tools import math32_history as history


def runner(name):
    return " ".join((ROOT / "tests/oracle" / name).read_text().split())


def operation_rows(source):
    return ["= " + name for name in re.findall(r'\("(\w+)",', source)]


class InventoryTests(unittest.TestCase):
    def reject_corruptions(self, check, functions, rows, split):
        # Exercise operations and functions separately, including replacements
        # that preserve the expected row count or even the entire multiset.
        for i in (0, split):
            for replacement in (
                [],
                [rows[i]],
                [rows[i], rows[i]],
                [rows[i + 1], rows[i]],
                ["unknown", rows[i + 1]],
                [rows[i], rows[i + 1], "unexpected"],
            ):
                bad = rows[:i] + replacement + rows[i + 2 :]
                with (
                    self.subTest(i=i, replacement=replacement),
                    self.assertRaisesRegex(ValueError, "unexpected"),
                ):
                    check("\n".join(bad), functions)
        for bad in (rows[:-1], rows + [rows[0]], rows[split:] + rows[:split]):
            with self.assertRaisesRegex(ValueError, "unexpected"):
                check("\n".join(bad), functions)

    def test_binary32_stream(self):
        names = f32.inventory()
        self.assertEqual(len(names), 100)
        source = (ROOT / "AsIf/MathCore/Source.lean").read_text()
        unary = re.findall(r'\("(\w+)",\s*as_if_(\w+)_cr\)', source)
        self.assertEqual(unary, [(name, name) for name in names])
        ops = operation_rows(runner("CoreRun.lean"))
        self.assertEqual(len(ops), 18)
        rows = names + ops
        f32.check_rows("\n".join(rows) + "\n", names)
        self.reject_corruptions(f32.check_rows, names, rows, len(names))

    def test_binary64_stream(self):
        functions = f64.inventory()
        self.assertEqual(len(functions), 38)
        rows = re.findall(r'\("(\w+)", "(\w+)", fun n w => (.*)', f64.TABLE.read_text())
        self.assertEqual([(name, shape) for name, shape, _ in rows], functions)
        for name, shape, body in rows:
            self.assertEqual(re.findall(r"\bas_if_\w+_cr\b", body), [name])
            args = re.findall(r"w\[(\d+)\]!(\.setWidth 32)?", body)
            self.assertEqual([int(i) for i, _ in args], list(range(len(shape) - 1)))
            types = "".join("f" if low else "d" for _, low in args)
            self.assertEqual(types + ("f" if "setWidth 64" in body else "d"), shape)

        ops = operation_rows(runner("Core64Run.lean"))
        self.assertEqual(len(ops), 27)
        for chosen in (functions, functions[::7]):
            stream = ops + [f"{name} {shape}" for name, shape in chosen]
            got = f64.check_rows("\n".join(stream) + "\n", chosen)
            self.assertEqual(got[len(ops) :], chosen)
            self.assertEqual(["= " + n for n, _ in got[: len(ops)]], ops)
            self.assertEqual(dict(got)["d2f"], "f")
            self.assertEqual(dict(got)["d2i64"], "i")
            self.assertEqual(dict(got)["dfma"], "d")
            self.reject_corruptions(f64.check_rows, chosen, stream, len(ops))
            stream[len(ops)] = chosen[0][0] + " ff"
            with self.assertRaisesRegex(ValueError, "signatures"):
                f64.check_rows("\n".join(stream), chosen)

    def test_manifests(self):
        manifest = f32.MANIFEST.read_text().splitlines()
        with patch.object(f32, "MANIFEST") as path:
            path.read_text.return_value = "\n".join(reversed(manifest))
            self.assertEqual(len(f32.inventory()), 100)
            for first in ([], [manifest[1]], ["FUNCTION(bogus)"], manifest[:2]):
                path.read_text.return_value = "\n".join(first + manifest[1:])
                with self.assertRaisesRegex(ValueError, "functions.inc"):
                    f32.inventory()

        table = f64.TABLE.read_text()
        a, b, *_ = [line for line in table.splitlines() if line.startswith('  ("')]
        with patch.object(f64, "TABLE") as path:
            for bad in (
                table.replace(a, b),
                table.replace(a + "\n" + b, b + "\n" + a),
                table.replace('"dd"', '"fd"', 1),
                table.replace('"dd"', '"df"', 1),
                table.replace('"dd"', '"ddd"', 1),
            ):
                path.read_text.return_value = bad
                with self.assertRaisesRegex(ValueError, "signatures"):
                    f64.inventory()

    def test_public_declarations(self):
        for module, header, count, kind in (
            (f32, "HEADER", 100, "float"),
            (f64, "HEADERS", 38, "double"),
        ):
            with patch.object(module, header) as path:
                path.glob.return_value = [path]
                declarations = [
                    f"static inline {kind} as_if_f{i}_cr({kind} a)"
                    for i in range(count + 1)
                ]
                for bad in (
                    declarations,
                    declarations[2:],
                    [declarations[2], *declarations[2:]],
                ):
                    path.read_text.return_value = "\n".join(bad)
                    with self.assertRaisesRegex(ValueError, f"{count} distinct"):
                        module.inventory()
        with patch.object(f64, "HEADERS") as path:
            path.glob.return_value = [path]
            for args in ("", "int x", "double x, double y, float z, float t"):
                path.read_text.return_value = f"static inline float as_if_f_cr({args})"
                with self.assertRaisesRegex(ValueError, "unsupported arguments"):
                    f64.inventory()


def double(word):
    return struct.unpack(">d", word.to_bytes(8, "big"))[0]


def exact32(word):
    """Decode a nonnegative finite word in units of the smallest subnormal."""
    exponent, tail = divmod(word, 1 << 23)
    units = ((1 << 23) + tail) << (exponent - 1) if exponent else tail
    return Fraction(units, 1 << 149)


def tie(word):
    return (exact32(word) + exact32(word + 1)) / 2


class OperandTests(unittest.TestCase):
    def test_binary32_guards(self):
        pairs = {(a, b) for a, b, _ in f32.triples()}
        self.assertTrue({(0, 0), (0, 1), (1, 0), (0xCF000000, 0)} <= pairs)
        source = runner("CoreRun.lean")
        self.assertIn("cond (a == 0 && b == 0) 0 (clzll (a ++ b))", source)
        self.assertEqual(
            f32.OPERATIONS["clzll"],
            "(i || j) ? (uint32_t)__builtin_clzll((uint64_t)i << 32 | j) : 0",
        )
        self.assertIn(
            "cond (a = 0xcf000000#32 ∨ (a &&& 0x7fffffff#32).toNat < 0x4f000000) (toInt a) 0",
            source,
        )
        self.assertIn("a >= -0x1p31f && a < 0x1p31f ?", f32.OPERATIONS["toInt"])

    def test_binary64_cast_bounds_after_truncation(self):
        source = runner("Core64Run.lean")
        self.assertIn(
            "cond (a.toNat < positiveBound ∨ (2^63 ≤ a.toNat ∧ a.toNat ≤ lastNegative)) w 0",
            source,
        )
        words = {a for a, b, c in f64.triples(0) if b == 0x3FF0000000000000 and not c}
        for width, guard, limits in (
            (
                32,
                "a > -2147483649.0 && a < 0x1p31 ?",
                (-2147483649, -2147483648.5, -(2**31), 2**31),
            ),
            (64, "a >= -0x1p63 && a < 0x1p63 ?", (-(2**63), 2**63)),
        ):
            self.assertIn(guard, f64.OPERATIONS[f"d2i{width}"])
            [(pos, neg)] = re.findall(
                rf'\("d2i{width}", fun a _ _ => signedCast a (0x\w+) (0x\w+)', source
            )
            bound = 1 << (width - 1)
            for x, delta in product(limits, (-1, 0, 1)):
                w = int.from_bytes(struct.pack(">d", x), "big") + delta
                self.assertIn(w, words)
                allowed = w < int(pos, 16) or 1 << 63 <= w <= int(neg, 16)
                self.assertEqual(allowed, -bound <= int(double(w)) < bound, hex(w))

    def test_binary32_midpoints(self):
        # Cross every exponent transition and both signs without averaging floats.
        for exponent, offset, sign in product(range(1, 255), (-1, 0), (0, 1)):
            w = (exponent << 23) + offset
            mid = f64.midpoint(w) | (sign << 63)
            self.assertEqual(Fraction(double(mid)), (-1) ** sign * tie(w))
        directed = set(f64.triples(0))
        for w in (
            0,
            1,
            0x7FFFFF,
            0x800000,
            0x3F7FFFFF,
            0x3F800000,
            0x3F800001,
            0x7F7FFFFE,
        ):
            for sign in (0, 1):
                mid = f64.midpoint(w) | (sign << 63)
                self.assertEqual(Fraction(double(mid)), (-1) ** sign * tie(w))
                for delta in (-1, 0, 1):
                    self.assertIn((mid + delta, 0x3FF0000000000000, 0), directed)
        for invalid in (-1, 0x7F7FFFFF, 0x7F800000, 0x80000000):
            with self.assertRaisesRegex(ValueError, "finite successor"):
                f64.midpoint(invalid)

    def test_directed_and_random_triples(self):
        words = f64.triples(60)
        self.assertEqual(len(words), 4570)
        self.assertEqual(words, f64.triples(60))
        self.assertEqual(words[:4150], f64.triples(0))
        for block, count in ((words[:3600], 60), (words[3600:4084], 22)):
            values = {a for a, _, _ in block}
            self.assertEqual(len(values), count)
            self.assertEqual(
                {(a, b) for a, b, _ in block}, set(product(values, repeat=2))
            )
            self.assertTrue(all(c in values for _, _, c in block))
        offsets = set()
        for group in batched(words[4150:], 7):
            (a, near, x), (b, n, opposite), cancel, (u, y, z), raw, usual, half = group
            self.assertEqual(
                (x, n, opposite, y, z), (a, near, near ^ (1 << 63), b, near)
            )
            self.assertEqual(cancel[1:], (b, b ^ (1 << 63)))
            self.assertLessEqual(abs(near - b), 3)
            self.assertTrue(all(0 <= w < 1 << 32 for w in raw + usual))
            self.assertEqual(half[1:], (near, a))
            self.assertEqual(double(half[0]) % 1, 0.5)
            # One endpoint is the nearest binary32. Find the exact tie independently.
            r = int.from_bytes(struct.pack(">f", double(u)), "big")
            ties = {tie(w) for w in (r - 1, r) if 0 <= w < 0x7F7FFFFF}
            [offset] = [d for d in (-1, 0, 1) if Fraction(double(u - d)) in ties]
            offsets.add(offset)
        self.assertEqual(offsets, {-1, 0, 1})


class HistoryTests(unittest.TestCase):
    def test_exact_previous_headers_only(self):
        for path, digest in (
            (
                history.SCALAR,
                "3cae6cd2cd9eea84ef326b9473d1c1bae73915e61ea10dea990ec54ad7515544",
            ),
            (
                history.METAL,
                "e6d2b0c9a3ac315bee6a7706c071c18fe32ed075696e3a612dccbd64a17ac9ac",
            ),
        ):
            live = (ROOT / path).read_bytes()
            old = history.before_shift(path, live)
            self.assertEqual(hashlib.sha256(old).hexdigest(), digest)
            self.assertIn(b")((q - 50) << 23)", old)
            for bad in (
                old,
                live.replace(b"(q - 50) << 23", b"(q - 51) << 23"),
                live + live,
            ):
                with self.assertRaisesRegex(ValueError, "one unsigned"):
                    history.before_shift(path, bad)
            with self.assertRaisesRegex(ValueError, "cannot reconstruct"):
                history.before_shift(path, live + b"\n")

    def test_live_identity_before_historical_projection(self):
        key = str(history.SCALAR)
        live = hashlib.sha256((ROOT / key).read_bytes()).hexdigest()
        sources = {key: live, "object": "untouched"}
        with chdir(ROOT):
            old = history.old_scalar(sources)
            self.assertEqual(sources[key], live)
            self.assertEqual(
                old, {key: history.ORIGINAL[history.SCALAR][1], "object": "untouched"}
            )
            for bad in (old, {**sources, key: "0" * 64}):
                with self.assertRaisesRegex(ValueError, "inconsistent live"):
                    history.old_scalar(bad)


if __name__ == "__main__":
    unittest.main()
