"""Can portable controls distinguish useful computation from repeated answers?"""

import struct
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import nv_q8 as q


class Work(unittest.TestCase):
    def setUp(self):
        self.expected = struct.pack(f"<{q.ROWS}f", *range(q.ROWS))
        self.original = b"".join(
            struct.pack("<f", i) + bytes(32) for i in range(q.ROWS)
        )

    def setup_case(self, copies):
        src = q.Buffer(len(self.original) * copies)
        tile = q.Buffer(len(src.view))
        src.view[:] = tile.view[:] = self.original * copies
        return SimpleNamespace(raw=src, packed=tile, copies=copies, blocks=4), q.Buffer(
            copies * len(self.expected)
        )

    def test_missing_tool_or_entry(self):
        with (
            patch.object(q.shutil, "which", return_value=None),
            self.assertRaisesRegex(FileNotFoundError, "llama-cli"),
        ):
            q.runtime()
        # With just one arm, sorting addresses does not catch a null.
        lib = SimpleNamespace(
            measure=SimpleNamespace(),
            pack_matrix=SimpleNamespace(),
            ggml=SimpleNamespace(),
        )
        with (
            patch.object(q.ct, "CDLL", return_value=lib),
            patch.object(q.ct, "cast", return_value=q.PTR()),
            self.assertRaisesRegex(ValueError, "null function address: ggml"),
        ):
            q.load(Path("unused.so"), ("ggml",))

    def test_pack_poison(self):

        def skip():
            y.view[:] = self.expected
            return q.ROWS

        def pack():
            matrix.packed.view[:] = self.original
            return skip()

        for fn in (skip, pack):
            matrix, y = self.setup_case(1)

            def check(fn=fn, matrix=matrix, y=y):
                q.work_check(
                    SimpleNamespace(pack=fn), matrix, ("pack",), (), y, self.expected
                )

            if fn == skip:
                with self.assertRaisesRegex(ValueError, "omitted work"):
                    check()
            else:
                check()

    def test_stream_strides(self):
        for name in ("raw", "packed"):
            for repeat in (True, False):
                matrix, y = self.setup_case(4)

                arm = "raw" if name == "raw" else "x86"

                def copy(*_, matrix=matrix, y=y, name=name, repeat=repeat):
                    x = getattr(matrix, name).view
                    for r in range(q.ROWS * matrix.copies):
                        j = r % q.ROWS if repeat else r
                        y.view[4 * r : 4 * r + 4] = x[36 * j : 36 * j + 4]
                    return q.ROWS * matrix.copies

                def check(y=y, matrix=matrix, copy=copy, arm=arm):
                    q.work_check(
                        SimpleNamespace(**{arm: copy}),
                        matrix,
                        (arm,),
                        (None, matrix.raw.ptr, matrix.packed.ptr),
                        y,
                        self.expected,
                    )

                if repeat:
                    with self.assertRaisesRegex(ValueError, "omitted work"):
                        check()
                else:
                    check()
                    for buf in (matrix.packed, matrix.raw):
                        self.assertEqual(buf.view, self.original * matrix.copies)

    def test_substituted_layout(self):
        # Raw and packed represent the same numbers. A mistaken dispatch
        # to the other path satisfies the rotated-output checks too.
        import ctypes as ct

        for copies in (1, 4):
            for name, slot in (
                *((name, 1) for name in (*q.SCALE_RAW, *q.STREAM_RAW)),
                *((name, 2) for name in (*q.BYTE_ARM, *q.BYTE_X86)),
                ("raw", 1),
                ("row", 1),
                ("merge", 1),
                ("first2", 1),
                ("second2", 1),
                ("factor3", 1),
                ("zero13", 1),
                ("ggml", 1),
                ("x86", 2),
                ("half", 2),
                ("lift", 2),
            ):
                for wrong in (True, False):
                    matrix, y = self.setup_case(copies)
                    inputs = (None, matrix.raw.ptr, matrix.packed.ptr)

                    def dot(*args, slot=slot, wrong=wrong, y=y, copies=copies):
                        x = ct.string_at(
                            args[3 - slot if wrong else slot], copies * q.ROWS * 36
                        )
                        for i in range(copies * q.ROWS):
                            y.view[4 * i : 4 * i + 4] = x[36 * i : 36 * i + 4]
                        return q.ROWS * copies

                    with self.subTest(copies=copies, arm=name, wrong=wrong):
                        lib = SimpleNamespace(**{name: dot})
                        call = (lib, matrix, (name,), inputs, y, self.expected)
                        if wrong:
                            with self.assertRaisesRegex(ValueError, "omitted work"):
                                q.work_check(*call)
                        else:
                            q.work_check(*call)
                            self.assertEqual(
                                y.view,
                                b"".join(
                                    q.rotated(self.expected, i) for i in range(copies)
                                ),
                            )

    def test_undeclared_layout(self):
        import ctypes as ct

        for copies in (1, 4):
            matrix, y = self.setup_case(copies)
            inputs = (None, matrix.raw.ptr, matrix.packed.ptr)

            def uses_tile(dot, raw, tile, y=y, copies=copies):
                for i in range(q.ROWS * copies):
                    y.view[4 * i : 4 * i + 4] = ct.string_at(tile.value + 36 * i, 4)
                return q.ROWS * copies

            with self.assertRaisesRegex(ValueError, "undeclared layout"):
                q.work_check(
                    SimpleNamespace(newraw=uses_tile),
                    matrix,
                    ("newraw",),
                    inputs,
                    y,
                    self.expected,
                )

    def test_mixed_orders(self):
        import ctypes as ct

        w = (bytes([56, 0, 0, 0, 2]) + bytes(31)) * q.ROWS
        x = bytes.fromhex("00 3c 01") + bytes(65)
        y = struct.pack("<f", 1.0) * q.ROWS
        self.assertEqual(q.q8_ref.reference(w, x), y * 2)

        for raw in (*q.STREAM_RAW, *q.BYTE_X86):
            for arm in q.BYTE_ARM:
                with self.assertRaisesRegex(
                    ValueError, "different accumulation orders"
                ):
                    q.order((raw, arm))
        for name in (*q.STREAM_RAW, *q.BYTE_X86):
            self.assertEqual(q.order(("ggml", name)), 1)
        for name in q.BYTE_ARM:
            self.assertEqual(q.order(("lift", name)), 0)

        def pack(src, dst, blocks):
            ct.memmove(dst, src, len(w))

        def correct(dot, src, tile, act, dst, blocks, copies):
            ct.memmove(dst, y, len(y))
            return q.ROWS

        with self.assertRaisesRegex(ValueError, "different accumulation orders"):
            q.invoke(
                SimpleNamespace(pack_matrix=pack, raw=correct, lift=correct),
                "probe",
                SimpleNamespace(dot=None),
                {(11, "up"): (w, x, (y, y))},
                cases=lambda: [(11, "up", "hot", 1, "raw", "lift")],
            )

    def test_same_shape_different_weights(self):
        import ctypes as ct

        # Both low nibbles in lane 0 encode +1. The only difference
        # multiplies zero in lane 1 and cannot be detected from outputs.
        x = bytes.fromhex("00 3c 01") + bytes(65)
        w = [(bytes([56, 0, 0, 0, 2, k]) + bytes(30)) * q.ROWS for k in (0, 1)]
        answer = struct.pack("<f", 1.0) * q.ROWS
        for a in w:
            self.assertEqual(q.q8_ref.reference(a, x), answer * 2)

        def pack(src, dst, blocks):
            ct.memmove(dst, src, q.ROWS * blocks * 9)

        def raw(dot, src, tile, act, dst, blocks, copies):
            ct.memmove(dst, answer, len(answer))
            return q.ROWS

        truth = {(i, "up"): (a, x, (answer, answer)) for i, a in enumerate(w)}
        results = q.invoke(
            SimpleNamespace(pack_matrix=pack, row=raw, merge=raw),
            "probe",
            SimpleNamespace(dot=None),
            truth,
            cases=lambda: [(i, "up", "hot", 1, "row", "merge") for i in range(2)],
        )
        for i, a in enumerate(w):
            self.assertEqual(
                results[f"probe-up-hot-row-vs-merge-s{i}"][0], q.fingerprint(a, x)
            )
