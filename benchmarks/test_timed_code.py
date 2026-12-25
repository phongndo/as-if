"""Offline controls for the checks that connect timing archives to code."""

import unittest
from dataclasses import replace

import timed_code as code


class TimedCode(unittest.TestCase):
    def test_archives(self):
        code.check_archives()

    def test_swapped_layout(self):
        record = code.manifest("bf16-primary")
        first, second = code.BF16
        libs = record["libraries"]
        libs[str(first.path)] = libs[str(second.path)]
        with self.assertRaisesRegex(ValueError, "wrong library"):
            code.check_record(first, record)

    def test_missing_symbol(self):
        record = code.manifest("ordered")
        image = code.ORDERED[0]
        record["libraries"][str(image.path)]["text"] = ""
        with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
            code.check_record(image, record)

    def test_wrong_object(self):
        record = code.manifest("ordered-alt")
        image = code.ORDERED[1]
        record["artifacts"]["build/loop-optimized.o.body"] = image.code_hash
        with self.assertRaisesRegex(ValueError, "wrong object section"):
            code.check_record(image, record)

    def test_one_changed_bit(self):
        data = bytes(316)
        image = replace(code.BF16[0], code_hash=code.sha(data))
        code.check_bytes(image, data)
        with self.assertRaisesRegex(ValueError, "wrong linked bytes"):
            code.check_bytes(image, data[:-1] + b"\x01")

    def test_wrong_path(self):
        code.check_selection(1, 1)
        with self.assertRaisesRegex(ValueError, "different BF16 function"):
            code.check_selection(2, 1)
