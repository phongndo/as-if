"""Attack the direct-root reader after bypassing the outer archive digest."""

import re
import struct
import unittest
from unittest.mock import patch

import direct


class Archive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = (direct.DIR / "t4.txt").read_text().splitlines()
        cls.data = direct.transfer.pieces(direct.DIR, cls.lines, "direct")
        code = cls.data["direct-code"]
        cls.sass = code[8 + struct.unpack_from("<Q", code)[0] :].decode()

    def test_manifest(self):
        self.assertTrue(direct.source_match(self.lines))
        with (
            patch.object(direct, "source_match", return_value=False),
            self.assertRaisesRegex(ValueError, "source drift"),
        ):
            direct.check(current=True)
        for prefix in (
            "mutated ",
            "exponent 224 ",
            "direct complete",
            "checked mixed",
            "forced ",
            "GPU ",
            "compile ",
        ):
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                direct.metadata([s for s in self.lines if not s.startswith(prefix)])

    def test_counts(self):
        raw = self.data["direct-check"]
        direct.census(raw, self.lines)
        for old, new in (
            (b"8388607", b"8388606"),
            (b"1938864", b"1938863"),
            (b"00000003", b"00000004"),
            (b"11759", b"11758"),
            (b"0,g,8388607,0", b"0,g,8388607,1"),
            (b"1,late,", b"1,linear,"),
        ):
            with self.subTest(old=old), self.assertRaises(ValueError):
                direct.census(raw.replace(old, new, 1), self.lines)
        with self.assertRaises(ValueError):
            direct.census(raw[: raw.rfind(b"254,gn,")], self.lines)
        with self.assertRaises(ValueError):
            direct.census(raw, [s for s in self.lines if not s.startswith("census g ")])

    def test_trials(self):
        raw = self.data["direct-times"]
        obs = direct.paired_trials(raw, direct.WORK, direct.arms)
        self.assertEqual([len(rows) for rows in obs.values()], [30] * 15)
        for bad in (
            raw[: raw.rfind(b"unit,")],
            raw + b"\n",
            raw.replace(b",native,", b",linear,", 1),
            raw.replace(b",67108864,", b",1,", 1),
            raw.replace(b",-5,", b",-4,", 1),
            raw[: raw.rstrip().rfind(b",")] + b",nan\n",
        ):
            with self.assertRaises(ValueError):
                direct.paired_trials(bad, direct.WORK, direct.arms)

    def test_register_alias(self):
        # Rename the reciprocal-root result and all its consumers in
        # one function. The dependency tree alone cannot see the error.
        blocks = self.sass.split("Function : ")
        (index,) = [
            i
            for i, b in enumerate(blocks)
            if "pointwiseILNS_3ArmE2E" in b.split("\n", 1)[0]
        ]
        code = blocks[index]
        self.assertIn("MUFU.RSQ R7,", code)
        changes = [("R7", x) for x in ("RZ", "R255", "URZ", "P0")]
        for old, new in changes:
            with self.subTest(old=old, new=new):
                blocks[index] = re.sub(rf"\b{old}\b", new, code)
                self.assertNotEqual(blocks[index], code)
                with self.assertRaises(ValueError):
                    direct.direct_graph.validate("Function : ".join(blocks))

    def test_rounding_and_feedback(self):
        direct.code(self.data["direct-code"], self.lines)
        for old, new in (
            ("FMUL.RP", "FMUL"),
            ("0x3e900000", "0x3ec00000"),
            ("FFMA R6, R2, R7, -R4", "FFMA R6, R2, R7, R4"),
            ("R14, 0x40, PT", "R14, 0x41, PT"),
            ("FSEL R5, R5, R2, !P0", "FSEL R5, R2, R5, !P0"),
            ("@P0 BRA 0x110", "@P0 BRA 0x100"),
            ("FFMA R7, R7, R6, R7", "FFMA R5, R7, R6, R7"),
            ("chainILNS_3ArmE3ELi4", "chainILNS_3ArmE8ELi4"),
        ):
            with self.subTest(old=old), self.assertRaises(ValueError):
                direct.direct_graph.validate(self.sass.replace(old, new))
