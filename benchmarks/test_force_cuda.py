"""Fault injection after bypassing hashes in the force archive."""

import copy
import json
import re
import unittest
from unittest.mock import patch

import force_cuda as fc


class Force(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines, cls.files, _ = fc.load(current=True)
        cls.sass = fc.direct.listing(cls.files["force-code"], cls.lines, "force")

    def test_run(self):
        with (
            patch.object(fc, "source_match", return_value=False),
            self.assertRaisesRegex(ValueError, "source drift"),
        ):
            fc.load(current=True)
        for prefix in (
            "force complete",
            "normal census",
            "qualified normal=0",
            "checked n=40960",
            "compile ",
            "pilot ",
        ):
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                fc.metadata([s for s in self.lines if not s.startswith(prefix)])

    def test_census(self):
        data = self.files["force-check"]
        _, values = fc.census(data)
        self.assertEqual(
            values,
            {
                0x3FBA2A39: [0x3F54460C],
                0x3FDAE942: [0x3F43C110],
                0x3FED3230: [0x3F3C0EC8],
                0x4009F038: [0x3F2E6055],
                0x4023707B: [0x3F20322B],
                0x407FFFFE: [0x3F000000],
            },
        )
        for old, new in (
            (b"seed,0,000ed323", b"seed,0,000ed322"),
            (b",5fbc0ec8\n", b",5fbc0eca\n"),
            (b",3f20322b\n", b",3f20322a\n"),
            (b",3f20322b\n", b",3f203222\n"),
            (b",5fbc0eca,", b",00000000,"),
            (b"probe,0,-5,", b"probe,0,-5,nan"),
            (b"probe,1,29,", b"probe,1,27,"),
            (
                b"exponent,127,8388608,0,0,0,0,8388608",
                b"exponent,127,8388608,0,0,0,0,0",
            ),
            (b"exponent,254,8388608,0", b"exponent,254,8388608,1"),
        ):
            self.assertIn(old, data)
            with self.subTest(old=old), self.assertRaises(ValueError):
                fc.census(data.replace(old, new, 1))
        with self.assertRaises(ValueError):
            fc.census(data + data)

    def test_frames(self):
        data = self.files["force-output"]
        records = fc.outputs(data)
        frames = json.loads(data)
        for n, key, value in (
            (0, "input_sha256", frames[1]["input_sha256"]),
            (1, "direct_sha256", frames[1]["raw_sha256"]),
            (2, "raw_wrong", 0),
            (0, "sample", frames[0]["sample"][:-1]),
            (0, "tile", 256),
            (3, "raw_wrong", 1),
        ):
            bad = copy.deepcopy(frames)
            bad[n][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                fc.outputs(json.dumps(bad))
        with self.assertRaises(ValueError):
            fc.outputs(json.dumps(frames[:-1]))
        records[11, 4096]["sample"][0] = "00" * 12
        with self.assertRaisesRegex(ValueError, "integer reference"):
            fc.integer_reference(records, False)

    def test_graph(self):
        fc.force_graph.validate(self.sass)
        for old, new in (
            ("0x3ee00000", "0x3ec00000"),
            ("LDS.U.128 R32, [R7+-0x40]", "LDS.U.128 R32, [R7+-0x30]"),
            ("0.000244140625", "0.00048828125"),
            ("FMUL.RP", "FMUL"),
            ("IADD3 R7, R7, 0x80", "IADD3 R7, R7, 0x90"),
            ("STG.E.SYS [R2+0x4]", "STG.E.SYS [R2+0x8]"),
            ("UMOV UR4, URZ", "UMOV UR4, 0x4"),
            ("FADD R18, -R6", "FADD R18, -R5"),
            ("@!P1 FMUL R33", "@!P7 FMUL R33"),
        ):
            self.assertIn(old, self.sass)
            with self.subTest(old=old), self.assertRaises(ValueError):
                fc.force_graph.validate(self.sass.replace(old, new, 1))

    def test_register_alias(self):
        # Rename the reciprocal-root result and all its consumers in
        # one function. The dependency tree alone cannot see the error.
        blocks = self.sass.split("Function : ")
        (index,) = [
            i
            for i, b in enumerate(blocks)
            if "5forceILNS_3ArmE2ELi128ELi4E" in b.split("\n", 1)[0]
        ]
        code = blocks[index]
        self.assertIn("MUFU.RSQ R33,", code)
        changes = [("R33", x) for x in ("RZ", "R255", "R7", "P1")]
        changes += [("P0", "PT"), ("P0", "P7")]
        for old, new in changes:
            with self.subTest(old=old, new=new):
                blocks[index] = re.sub(rf"\b{old}\b", new, code)
                self.assertNotEqual(blocks[index], code)
                with self.assertRaises(ValueError):
                    fc.force_graph.validate("Function : ".join(blocks))

    def test_trials(self):
        data = self.files["force-times"]

        def read(raw):
            return fc.paired_trials(raw, fc.WORK, lambda _: fc.ARMS)

        self.assertEqual([len(t) for t in read(data).values()], [30] * 12)
        for bad in (
            data[: data.rfind(b"20480x256,")],
            data.replace(b",raw,", b",linear,", 1),
            data.replace(b",16777216,", b",16777215,", 1),
            data.replace(b",0.161408007", b",inf", 1),
        ):
            with self.assertRaises(ValueError):
                read(bad)


if __name__ == "__main__":
    unittest.main()
