"""Adversarial checks for a full CUDA word transcript. No GPU needed."""

import json
import unittest

import cuda_words as words


class CUDARecords(unittest.TestCase):
    def test_inventory(self):
        rows = [r.split() for r in words.rows()]
        self.assertEqual(len(rows), 98 + 2 * 16)
        self.assertEqual({len(r) for r in rows}, {20})
        self.assertEqual(sum(int(r[2]) for r in rows), 10_234_101_564)
        # Both infinities contribute one extra raw difference, but
        # only +infinity breaks the compact batch correction.
        self.assertEqual(sum(int(r[11]) for r in rows), 90 * ((1 << 24) - 4) + 2)
        for column in (15, 17, 18, 19):
            failures = [(r[0], r[1]) for r in rows if int(r[column])]
            expected = [("sinf", "70000000"), ("sinf", "f0000000")]
            self.assertEqual(failures, expected[: {15: 2, 17: 1, 18: 0, 19: 0}[column]])

    def test_capture(self):
        data = words.RECORD.read_bytes()
        meta = words.read(data)
        lines = data.splitlines(keepends=True)

        def damage(row, changed):
            with self.assertRaises(ValueError):
                words.read(b"".join(lines[:row] + [changed] + lines[row + 1 :]))

        # Changing either copy of the PCI bus ID must fail. The process
        # reporting the runtime device is distinct from nvidia-smi.
        runtime = 2 + len(words.CONTROLS)
        for edit in (
            {"bus": "00000000:ff:ff.7"},
            {"sweep": meta["start"]},
            {"device": "Tesla T4, 8.0, 0.00"},
            {"commands": meta["commands"][1:]},
            {"digests": meta["digests"] | {"math_core_device.h": "0" * 64}},
        ):
            with self.subTest(edit=edit):
                damage(
                    1,
                    b"build "
                    + json.dumps(meta | edit, sort_keys=True).encode()
                    + b"\n",
                )
        damage(runtime, b"runtime 0 Tesla T4 7.5 0000:ff:ff.7\n")
        damage(0, lines[0].replace(b"math_core_cr", b"math_core_cx"))
        for token in (
            b"drop-positive=32",
            b"drop-negative=0",
            b"truncate=2",
            b"guards=40960",
        ):
            damage(runtime + 2, lines[runtime + 2].replace(token, token + b"0"))
        for i in (
            0,
            1,
            2,
            runtime - 1,
            runtime,
            runtime + 1,
            runtime + 2,
            len(lines) - 4,
            len(lines) - 1,
        ):
            with self.subTest(missing=i):
                damage(i, b"")
        with self.assertRaises(ValueError):
            words.read(data + lines[-1])

    def test_results(self):
        data = words.RECORD.read_bytes()
        lines = data.splitlines(keepends=True)
        idx = next(
            i for i, row in enumerate(lines) if row.startswith(b"sinf 70000000 ")
        )
        fields = lines[idx].split()
        # Preserve the number of rows while corrupting any individual
        # counter, including the one *expected* correction failure.
        for i, field in enumerate(fields):
            changed = fields.copy()
            changed[i] = b"0" if field != b"0" else b"1"
            with (
                self.subTest(field=i),
                self.assertRaisesRegex(ValueError, "CUDA words row"),
            ):
                words.read(
                    b"".join(
                        lines[:idx] + [b" ".join(changed) + b"\n"] + lines[idx + 1 :]
                    )
                )
        # Adjacent sinf blocks contain the same number of inputs and
        # have identical outcome totals. Their identities still matter.
        self.assertEqual(lines[idx - 2].split()[2:], lines[idx - 1].split()[2:])
        lines[idx - 1] = lines[idx - 2]
        with self.assertRaisesRegex(ValueError, "CUDA words row"):
            words.read(b"".join(lines))

    def test_controls(self):
        rows = {r.split()[0]: list(map(int, r.split()[2:])) for r in words.CONTROLS}
        self.assertEqual(len(rows), 18)
        self.assertEqual(rows["zero-fill"], [1] + [0] * 17)
        self.assertEqual(rows["sin-hole"][:2], [1, 1])
        self.assertEqual(rows["sin-hole"][-4:], [1] * 4)
        self.assertEqual(rows["last-input"][1], 1)
        self.assertEqual(rows["last-output"][8], 1)
        self.assertEqual(rows["last-output"][-3:], [1] * 3)
        self.assertEqual(rows["nan"][1:], [0] + rows["input"][2:])
        self.assertEqual(rows["input"][1], 1)
        self.assertEqual(
            [sum(rows[k][-3:]) for k in ("nan", "lost", "merged")], [0, 3, 3]
        )
        self.assertEqual(rows["common"][9:13], [0, 1, 1, 1])
        self.assertEqual(rows["sin-shared"][9:13], [0, 1, 1, 1])
        self.assertEqual(rows["duplicate"], [1, 1] + [0] * 16)
        self.assertEqual(rows["sin-plus"][-3:], [1, 0, 0])
        self.assertEqual(rows["sin-minus"][-3:], [0, 0, 0])
