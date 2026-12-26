"""Offline controls for BF16 dispatch with synthetic receipts.

The shared JSON contains static ELF slices and relative addresses from the
two row_dispatch links and llama.mk's ggml CPU library on z. Extraction used
row_dispatch._elf and _check_calls, with tools.check_text.text as a cross-check.
Mapped code and the live assembly controls require the native study.
"""

import ctypes as ct
import hashlib
import json
import unittest
from copy import deepcopy
from itertools import permutations
from pathlib import Path
from unittest.mock import patch

import row_dispatch as d

FIXTURE = Path(__file__).with_name("evidence") / "row-dispatch.json"
GGML = "ggml_cpu_fp32_to_bf16"
TAG = "007fffff0080000000800000"
# Independently inspected entry points and the PC following call *%r12.
TARGETS = {
    "main": {d.ROW: 0x3980, d.MASKED: 0x3AC0, GGML: 0x1FF60},
    "alt": {d.ROW: 0x1300, d.MASKED: 0x1140, GGML: 0x1FF60},
}
RETURN = {"main": 0x128E, "alt": 0x3ACE}


class Dispatch(unittest.TestCase):
    def setUp(self):
        self.layouts = json.loads(FIXTURE.read_bytes())
        self.digests = {
            k: record["image"]["sha256"] for k, record in self.layouts.items()
        }
        self.main = self.layouts["main"]
        self.cpu = {GGML: self.main["external"][GGML]["sha256"]}

    def verify(self, record, layout="main"):
        d.check_evidence(record, self.digests[layout], self.cpu)

    def receipt(self, name, layout="main"):
        return {
            "name": name,
            "image": self.cpu[GGML] if name == GGML else self.digests[layout],
            "target": TARGETS[layout][name],
            "n": 4099,
            "requested": 23,
            "completed": 23,
            "remaining": 0,
            "src_mod64": 4,
            "dst_mod64": 34,
            "source_tag": TAG,
            "slot_mod16": 8,
            "return_pc": RETURN[layout],
            "mxcsr_before": 0x1F80,
            "mxcsr_after": 0x1F80,
            "elapsed_ns": 500123,
        }

    def replay(self, receipt, name=d.MASKED, layout="main"):
        d.check_receipt(
            receipt, self.layouts[layout], name, 4099, 23, 500123, 17, source_tag=TAG
        )

    def test_checked_images(self):
        self.assertEqual(self.layouts.keys(), TARGETS.keys())
        for layout, record in self.layouts.items():
            self.verify(record, layout)
            for name in TARGETS[layout]:
                self.replay(self.receipt(name, layout), name, layout)
        with self.assertRaisesRegex(ValueError, "wrong image"):
            self.verify(self.layouts["alt"])
        for name in (d.ROW, d.MASKED):
            partial = deepcopy(self.main)
            del partial["image"]["symbols"][name]
            with self.assertRaisesRegex(ValueError, "image symbols"):
                self.verify(partial)

    def test_code_and_control_flow(self):
        # Recompute each local digest so the instruction or destination check
        # has to catch the change, including the masked path beyond the RET.
        for name, offset, reason in (
            (d.ROW, 7, "different BF16 row bytes"),
            (d.MASKED, 0x141, "different BF16 masked bytes"),
            (d.REPEAT, 77, "different dispatcher bytes"),
            (d.MEASURE, 97, "timer does not call the checked dispatcher"),
            (d.MEASURE, 59, "different timer PLT targets"),
            (d.MEASURE, 0, "different timer instructions"),
            *((name, -1, f"{name} tail") for name in d.SCHEDULES),
        ):
            record = deepcopy(self.main)
            entry = record["image"]["symbols"][name]
            code = bytearray.fromhex(entry["bytes"])
            code[offset] ^= 1
            entry.update(bytes=code.hex(), sha256=hashlib.sha256(code).hexdigest())
            with (
                self.subTest(name=name, offset=offset),
                self.assertRaisesRegex(ValueError, reason),
            ):
                self.verify(record)
        for key in ("timer_call", "row_call", "return_pc"):
            with self.assertRaisesRegex(ValueError, "dispatch edge mismatch"):
                self.verify(self.main | {key: self.main[key] + 1})

    def test_elf_ranges(self):
        record = deepcopy(self.main)
        masked = record["image"]["symbols"][d.MASKED]
        masked["offset"] += 1
        with self.assertRaisesRegex(ValueError, "ELF load does not cover"):
            self.verify(record)
        # An alias of code bytes at a disjoint virtual address.
        masked["offset"] -= 1
        masked["vaddr"] += 0x10000
        masked["segment"][0] += 0x10000
        with self.assertRaisesRegex(ValueError, "inconsistent executable segment"):
            self.verify(record)
        constants = self.main["image"]["rodata"]
        constants["offset"] -= 0x2000
        constants["segment"][1] -= 0x2000
        with self.assertRaisesRegex(ValueError, "overlapping code and constants"):
            self.verify(self.main)

    def test_swapped_symbols(self):
        # In the reverse layout a swap now overlaps the following pair32.
        for layout, original in self.layouts.items():
            record = deepcopy(original)
            symbols = record["image"]["symbols"]
            a, b = symbols[d.ROW], symbols[d.MASKED]
            for key in ("offset", "vaddr"):
                a[key], b[key] = b[key], a[key]
            with self.assertRaisesRegex(ValueError, "overlapping symbols"):
                self.verify(record, layout)
        alt = self.layouts["alt"]
        for key in ("offset", "vaddr"):
            alt["image"]["symbols"][d.MASKED][key] -= 64
        with self.assertRaisesRegex(ValueError, "unexpected BF16 row placement"):
            self.verify(alt, "alt")

    def test_external_arm(self):
        cpu = self.main["external"][GGML]
        with self.assertRaisesRegex(ValueError, "external arm selection"):
            self.verify(self.main | {"external": {}})
        with self.assertRaisesRegex(ValueError, "external arm selection"):
            d.check_evidence(
                self.main | {"external": {d.ROW: cpu}},
                self.digests["main"],
                {d.ROW: self.cpu[GGML]},
            )
        with self.assertRaisesRegex(ValueError, "wrong image"):
            d.check_evidence(
                self.main, self.digests["main"], {GGML: self.digests["alt"]}
            )
        cpu["symbols"][GGML]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "code digest mismatch"):
            self.verify(self.main)

    def test_selected_target(self):
        for name, other in permutations(TARGETS["main"], 2):
            wrong = self.receipt(name) | {"target": TARGETS["main"][other]}
            with self.assertRaisesRegex(ValueError, "receipt mismatch in target"):
                self.replay(wrong, name)
        # Same ggml body and target, different caller.
        with self.assertRaisesRegex(ValueError, "receipt mismatch in return_pc"):
            self.replay(self.receipt(GGML, "alt"), GGML)
        with self.assertRaisesRegex(ValueError, "unknown row implementation"):
            self.replay(self.receipt(d.ROW), "inputs")

    def test_source_tag_comes_from_the_verified_pointer(self):
        # A synthetic stack and receipt are enough to test the boundary.
        # Only the three source words need storage. No DSO is loaded.
        timer = d.Timer.__new__(d.Timer)
        timer.image = d.Image.__new__(d.Image)
        timer.image._data = self.main["image"]
        timer.image._base = 0x10000
        timer.external = {}
        timer._evidence = self.main
        storage = ct.create_string_buffer(6 * 4096 + 63)
        src = (ct.addressof(storage) + 63) & -64
        dst = src + 4 * 4096
        batch = d._Batch(
            target=timer.image.address(d.ROW),
            source=src,
            dest=dst,
            n=4096,
            requested=23,
            completed=23,
            slot=0x1008,
            pc=timer.image._base + RETURN["main"],
            before=0x1F80,
            after=0x1F80,
        )
        stack = [d._Map(0x1000, 0x2000, "rw-p", 0, 0, 0, True)]

        def capture(tag):
            return timer._receipt(
                d.ROW, src, dst, batch.n, 23, 500123, batch, stack, source_tag=tag
            )

        low, high = bytes.fromhex("ffff7f00"), bytes.fromhex("00008000")
        ct.memmove(src, low + high * 4095, 4 * 4096)
        self.assertEqual(capture(TAG)["source_tag"], TAG)
        ct.memmove(src, high, 4)
        ct.memmove(src + 4 * 4032, low, 4)
        with self.assertRaisesRegex(ValueError, "receipt mismatch in source_tag"):
            capture(TAG)
        last = "0080000000800000007fffff"
        self.assertEqual(capture(last)["source_tag"], last)
        batch.n = 33
        self.assertEqual(capture("00800000" * 3)["source_tag"], "00800000" * 3)
        batch.source += 4
        with (
            patch.object(
                d.ct, "string_at", side_effect=AssertionError("unverified read")
            ),
            self.assertRaisesRegex(ValueError, "different row arguments"),
        ):
            capture(TAG)

    def test_receipt_fields(self):
        original = self.receipt(d.MASKED)
        for key, value in original.items():
            wrong = (value + 1, float(value)) if type(value) is int else ("",)
            for bad in wrong:
                with (
                    self.subTest(key=key, bad=bad),
                    self.assertRaisesRegex(ValueError, f"receipt mismatch in {key}"),
                ):
                    self.replay(original | {key: bad})
            with self.assertRaisesRegex(ValueError, "receipt fields"):
                self.replay({k: v for k, v in original.items() if k != key})
        with self.assertRaisesRegex(ValueError, "receipt fields"):
            self.replay(original | {"extra": 1})
        with self.assertRaisesRegex(ValueError, "receipt mismatch in remaining"):
            self.replay(original | {"remaining": False})

    def test_receipt_limits(self):
        for args in (
            (0, 1, 1, 0),
            (2**62, 1, 1, 0),
            (1, True, 1, 0),
            (1, 1, 0, 0),
            (1, 1, 1, -1),
        ):
            with self.assertRaisesRegex(ValueError, "invalid batch extent or time"):
                d.check_receipt(
                    self.receipt(d.ROW), self.main, d.ROW, *args, source_tag=TAG
                )
        for bad in ("", TAG[:-1], TAG.upper(), TAG + "0"):
            receipt = self.receipt(d.ROW)
            receipt["source_tag"] = bad
            with self.assertRaisesRegex(ValueError, "invalid expected source tag"):
                d.check_receipt(
                    receipt,
                    self.main,
                    d.ROW,
                    4099,
                    23,
                    500123,
                    17,
                    source_tag=bad,
                )
