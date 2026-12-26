"""Synthetic LLVM records and loader mappings. Never execute a fixture."""

import ctypes as ct
import hashlib
import json
import os
import struct
import unittest
from copy import deepcopy
from pathlib import Path
from typing import TYPE_CHECKING, Any
from unittest.mock import Mock, mock_open, patch

if TYPE_CHECKING or __package__ == "benchmarks":
    from benchmarks.scipy_ndimage import helper_image as h
else:
    from scipy_ndimage import helper_image as h

BASE, TARGET, FIRST, INIT = 0x7F1000000000, 0x2000, 0x3100, 0x3200


def call(pc, target=TARGET):
    return b"\xe8" + struct.pack("<i", target - (pc + 5))


def load(va, off, size, flags):
    return {
        "ProgramHeader": {
            "Type": {"Name": "PT_LOAD"},
            "VirtualAddress": va,
            "Offset": off,
            "FileSize": size,
            "MemSize": size,
            "Flags": {"Value": flags},
        }
    }


def section(i, name, va, off, size, rela=False):
    return {
        "Section": {
            "Index": i,
            "Name": {"Name": name},
            "Address": va,
            "Offset": off,
            "Size": size,
            "Flags": {"Value": 2 if rela else 6},
            "EntrySize": 24 if rela else 0,
            "Type": {"Name": "SHT_RELA" if rela else "SHT_PROGBITS"},
        }
    }


def symbol(name, va, size, index):
    return {
        "Symbol": {
            "Name": {"Name": name},
            "Type": {"Name": "Function"},
            "Value": va,
            "Size": size,
            "Section": {"Value": index},
        }
    }


class HelperImage(unittest.TestCase):
    def setUp(self):
        # The first E8 is part of a 64-bit immediate, not an instruction.
        self.caller = (
            b"\x48\xb8" + call(FIRST + 2) + bytes(3) + call(FIRST + 10) + b"\xc3"
        )
        self.raw = bytearray(0x4000)
        self.raw[0x1000:0x1370] = h._image()
        self.raw[0x2100:0x2110] = self.caller
        self.raw[0x2200] = 0xC3
        struct.pack_into("<QQqQQq", self.raw, 0x200, 0x5000, 8, 0, 0x5010, 7, 0)
        anchor = symbol(h.INIT, INIT, 1, 2)
        tags = {
            "RELA": 0x200,
            "RELASZ": 24,
            "RELAENT": 24,
            "JMPREL": 0x218,
            "PLTRELSZ": 24,
            "PLTREL": 7,
        }
        self.info: dict[str, Any] = {
            "FileSummary": {"Format": "elf64-x86-64"},
            "ElfHeader": {"Type": "SharedObject (0x3)"},
            "ProgramHeaders": [
                load(0, 0, 0x900, 4),
                load(TARGET, 0x1000, 0x1400, 5),
                load(0x5000, 0x3000, 0x100, 6),
            ],
            "Sections": [
                section(1, h.SECTION, TARGET, 0x1000, 880),
                section(2, ".text", 0x3000, 0x2000, 0x400),
                section(3, ".rela.dyn", 0x200, 0x200, 24, True),
                section(4, ".rela.plt", 0x218, 0x218, 24, True),
            ],
            "Symbols": [
                anchor,
                symbol(h.CALLER, FIRST, len(self.caller), 2),
                symbol(h.HELPER, TARGET, 850, 1),
            ],
            "DynamicSymbols": [anchor],
            "DynamicSection": [{"Type": k, "Value": v} for k, v in tags.items()],
        }
        self.listing = "".join(
            f" {FIRST + i:x}: {self.caller[i : i + n].hex(' ')}\t{op}\n"
            for i, n, op in (
                (0, 10, "movabsq"),
                (10, 5, "callq 0x2000"),
                (15, 1, "retq"),
            )
        )
        self.stat = Path(__file__).stat()
        self.mapping = h.elf._Map(
            BASE + TARGET,
            BASE + 0x4000,
            "r-xp",
            0x1000,
            self.stat.st_dev,
            self.stat.st_ino,
            False,
        )

    def linked(self):
        with patch.object(
            h, "_llvm", side_effect=[json.dumps([self.info]), self.listing.encode()]
        ):
            record, public = h._linked(bytes(self.raw))
        self.assertEqual(public, {h.INIT})
        return json.loads(json.dumps(record))

    def test_record(self):
        record = self.linked()
        self.assertEqual(
            record["ranges"][h.HELPER]["sha256"],
            "459abe84c954d9c379376f27ca9785aa78fe26d49d202701abe3bf5c49ef1dbe",
        )
        self.assertEqual(record["widths"], "a51")
        self.assertEqual(record["calls"], [FIRST + 10])
        h.check_helper(record)

    def test_helper_and_edge_even_after_rehashing(self):
        record = self.linked()
        for name, at, replacement, error in (
            (h.HELPER, 0, b"\xcc", "Lean helper"),
            (h.HELPER, 849, b"\x90", "Lean helper"),
            (h.HELPER, 850, b"\x90", "Lean helper"),
            (h.HELPER, 879, b"\x90", "Lean helper"),
            (h.CALLER, 10, call(FIRST + 10, TARGET + 1), "inside helper"),
            (h.CALLER, 10, call(FIRST + 10, INIT), "missing direct call"),
            (h.CALLER, 10, b"\xe9", "missing direct call"),
        ):
            with self.subTest(name=name, at=at, replacement=replacement):
                bad = deepcopy(record)
                item = bad["ranges"][name]
                raw = bytearray.fromhex(item["bytes"])
                raw[at : at + len(replacement)] = replacement
                item.update(bytes=raw.hex(), sha256=hashlib.sha256(raw).hexdigest())
                with self.assertRaisesRegex(ValueError, error):
                    h.check_helper(bad)
        bad = deepcopy(record)
        bad["widths"] = "25351"
        with self.assertRaisesRegex(ValueError, "helper call site"):
            h.check_helper(bad)
        # Reject a second, prefixed direct call even if the plain E8 is intact.
        caller = bad["ranges"][h.CALLER]
        code = b"\xf2" + call(FIRST + 1) + b"\x90" * 4 + self.caller[10:]
        caller.update(bytes=code.hex(), sha256=hashlib.sha256(code).hexdigest())
        bad["widths"] = "6111151"
        with self.assertRaisesRegex(ValueError, "plain rel32"):
            h.check_helper(bad)

    def test_specialized_loops_need_all_sites(self):
        row = self.linked()
        caller = row["ranges"][h.CALLER]
        code = call(FIRST) + b"\x90" * 5 + self.caller[10:]
        caller.update(bytes=code.hex(), sha256=hashlib.sha256(code).hexdigest())
        row.update(widths="51111151", calls=[FIRST, FIRST + 10])
        h.check_helper(row)
        for calls in ([FIRST], [FIRST + 10], [FIRST, FIRST], [FIRST + 10, FIRST]):
            with self.assertRaisesRegex(ValueError, "call site"):
                h.check_helper(dict(row, calls=calls))

    def test_malformed_record(self):
        record = self.linked()
        for bad in (
            dict(record, size=100),
            dict(record, calls=[True]),
            dict(record, widths="a5"),
            dict(record, widths=[]),
            dict(record, calls=[FIRST + 2]),
            dict(record, extra=0),
        ):
            with self.assertRaises(ValueError):
                h.check_helper(bad)
        for fields in (
            {"vaddr": TARGET + 1, "offset": 0x1001},
            {"offset": 0x2000},
            {"segment": [TARGET, 0x1000, 879, 880]},
        ):
            bad = deepcopy(record)
            bad["ranges"][h.HELPER].update(fields)
            with self.assertRaises(ValueError):
                h.check_helper(bad)

    def test_section_mapping_and_relocations(self):
        self.info["ProgramHeaders"][1]["ProgramHeader"]["Flags"]["Value"] = 7
        with self.assertRaisesRegex(ValueError, "writable code"):
            self.linked()
        self.info["ProgramHeaders"][1]["ProgramHeader"]["Flags"]["Value"] = 5
        self.info["Sections"][0]["Section"]["Size"] = 850
        with self.assertRaisesRegex(ValueError, "extent"):
            self.linked()
        self.info["Sections"][0]["Section"]["Size"] = 880
        for tag in ("TEXTREL", "RELR", "RELA"):
            self.info["DynamicSection"].append({"Type": tag, "Value": 0})
            with self.assertRaisesRegex(
                ValueError, "relocation format|duplicate dynamic"
            ):
                self.linked()
            self.info["DynamicSection"].pop()
        for where in (TARGET, FIRST + 11, TARGET + 879):
            struct.pack_into("<Q", self.raw, 0x200, where)
            with self.assertRaisesRegex(ValueError, "relocation"):
                self.linked()

    def test_complete_disassembly(self):
        self.listing = self.listing.splitlines()[-1]
        with self.assertRaisesRegex(ValueError, "disassembly"):
            self.linked()

    def test_ambiguous_image(self):
        self.raw[0x1500:0x1852] = self.raw[0x1000:0x1352]
        with self.assertRaisesRegex(ValueError, "duplicate helper"):
            self.linked()
        self.raw[0x1500:0x1852] = bytes(850)
        self.info["ProgramHeaders"].append(load(TARGET, 0x1000, 880, 5))
        with self.assertRaisesRegex(ValueError, "overlapping ELF"):
            self.linked()
        self.info["ProgramHeaders"].pop()
        self.info["DynamicSymbols"].append(symbol(h.HELPER, TARGET + 1, 850, 1))
        with self.assertRaisesRegex(ValueError, "inconsistent export"):
            self.linked()

    def test_mapped_copy(self):
        record = self.linked()
        path = Mock(spec=Path)
        path.resolve.return_value = path
        path.stat.return_value = self.stat
        path.read_bytes.return_value = bytes(self.raw)
        lib = Mock(spec=ct.CDLL)
        lib.PyInit__nd_image = ct.c_void_p(BASE + INIT)
        lib._uniform_filter_groups = ct.c_void_p(BASE + TARGET)
        maps = [self.mapping]

        def read(_fd, n, addr):
            off = addr - BASE - 0x1000
            return self.raw[off : off + n]

        with (
            patch.object(h, "_linked", return_value=(record, {h.INIT, h.HELPER})),
            patch.object(h.elf, "_maps", return_value=maps),
            patch.object(os, "readlink", return_value=str(Path(__file__).absolute())),
            patch("builtins.open", mock_open()),
            patch.object(os, "pread", side_effect=read) as pread,
        ):
            self.assertEqual(h.inspect_helper(path, lib), record)
            self.assertEqual(pread.call_count, 3)
            for bad in (
                self.mapping._replace(perms="rwxp"),
                self.mapping._replace(offset=0),
                self.mapping._replace(inode=0),
                self.mapping._replace(end=BASE + TARGET + 100),
            ):
                maps[0] = bad
                with self.assertRaises(ValueError):
                    h.inspect_helper(path, lib)
            self.assertEqual(pread.call_count, 3)
            maps[0] = self.mapping
            maps.append(
                self.mapping._replace(
                    start=BASE + 0x6000, end=BASE + 0x8000, perms="rw-p"
                )
            )
            with self.assertRaisesRegex(ValueError, "writable alias"):
                h.inspect_helper(path, lib)
            maps.pop()
            lib.PyInit__nd_image = ct.c_void_p(BASE + INIT + 1)
            with self.assertRaisesRegex(ValueError, "load base"):
                h.inspect_helper(path, lib)
            lib.PyInit__nd_image = ct.c_void_p(BASE + INIT)
            lib._uniform_filter_groups = ct.c_void_p(BASE + TARGET + 1)
            with self.assertRaisesRegex(ValueError, "symbol address"):
                h.inspect_helper(path, lib)
            lib._uniform_filter_groups = ct.c_void_p(BASE + TARGET)
            for at in (0x136F, 0x210B):
                self.raw[at] ^= 1
                with self.assertRaisesRegex(ValueError, "mapped bytes"):
                    h.inspect_helper(path, lib)
                self.raw[at] ^= 1
            path.read_bytes.side_effect = [bytes(self.raw), bytes(self.raw) + b"\x00"]
            with self.assertRaisesRegex(ValueError, "library changed"):
                h.inspect_helper(path, lib)
