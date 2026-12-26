"""Reconstruct the 16-row observations independently of the archive."""

import unittest
from unittest.mock import patch

import line_codes as study
import paired_evidence as paired

STOCK = bytes.fromhex("aa2aaa2accccf0f000ff")


class LineCodes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = bytearray()
        # A skipped refresh copies one bit of the preceding output.
        for pattern in (0xAAAA, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00):
            for cuts in range(32768):
                word = pattern
                for i in range(15):
                    if cuts & (1 << i):
                        word = (word & ~(2 << i)) | ((word & (1 << i)) << 1)
                raw.extend(word.to_bytes(2, "little"))
        cls.raw = bytes(raw)
        cls.images = {}
        for name in study.plan.fixture()["build"]["images"]:
            previous = name.startswith(("previous-", "gccprevious-"))
            for seed in (11, 29, 47):
                cls.images[f"{name}-s{seed}"] = {
                    "copy": f"{len(cls.images):064x}",
                    "shared": STOCK.hex(),
                    "separate": "aaaaaaaaccccf0f000ff" if previous else STOCK.hex(),
                }
        cls.data = study.receipt("a" * 40, {}, STOCK, cls.raw, cls.images)

    def test_whole_record(self):
        with patch.object(paired, "HARDWARE", paired.checksum({})):
            study.verify(self.data)
        self.assertEqual(list(study.blocks(16384)), [(0, 15), (15, 16)])
        self.assertEqual(list(study.blocks(5)), [(0, 1), (1, 3), (3, 16)])

    def test_repeat_is_an_independent_check(self):
        for j, reason in ((0, "certificate"), (1, "row code"), (4, "row code")):
            raw = bytearray(self.raw)
            raw[j * 65536 + 2] ^= 4
            with self.subTest(j=j), self.assertRaisesRegex(ValueError, reason):
                study.check(STOCK, bytes(raw))

    def test_changed_probes(self):
        pictures = study.probes()
        pictures[1][12] ^= 1
        with (
            patch.object(study, "probes", return_value=pictures),
            self.assertRaisesRegex(ValueError, "input row codes"),
        ):
            study.check(STOCK, self.raw)

    def test_stock_and_split_are_both_required(self):
        for data in (self.raw[:-1], self.raw + b"x"):
            with self.assertRaisesRegex(ValueError, "missing or extra"):
                study.check(STOCK, data)
        with self.assertRaisesRegex(ValueError, "single call"):
            study.check(bytes(10), self.raw)

    def test_mapping_regression(self):
        old = self.images["previous-main-s11"]
        for key, record in (
            ("previous-main-s11", old | {"separate": STOCK.hex()}),
            ("wheel-s11", old | {"copy": self.images["wheel-s11"]["copy"]}),
            ("checked-main-s47", self.images["wheel-s29"]),
        ):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "mapped"):
                study.check_mappings(self.images | {key: record}, STOCK, self.raw)
        missing = self.images.copy()
        del missing["gcc-main-s11"]
        with self.assertRaisesRegex(ValueError, "missing mapped case"):
            study.check_mappings(missing, STOCK, self.raw)

    def test_wrong_experiment(self):
        for key in ("program", "environment", "wheel", "revision", "stock"):
            with (
                self.subTest(key=key),
                patch.object(paired, "HARDWARE", paired.checksum({})),
                self.assertRaises(ValueError),
            ):
                study.verify(self.data | {key: "wrong"})
