"""A linked symbol must agree in the file and at the loader's address."""

import ctypes
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tools import check_text


class SharedText(unittest.TestCase):
    def test_linked_and_mapped_bytes(self):
        path = Path(__file__)
        name = "example"
        fmt = check_text.ARCH_ELF["X86"]
        original = bytes([0x40, 0, 0x10])
        changed = bytes([0x40, 0, 0x11])
        for linked, mapped, failure in (
            (original, original, None),
            (changed, original, "linked"),
            (original, changed, "mapped"),
        ):
            image = SimpleNamespace(example=ctypes.create_string_buffer(mapped))
            with (
                self.subTest(failure=failure),
                patch.object(check_text, "text", return_value=linked) as text,
                patch.object(check_text.ctypes, "CDLL", return_value=image) as load,
                patch.object(check_text.subprocess, "check_output") as execute,
            ):
                if failure:
                    with self.assertRaisesRegex(ValueError, f"{failure} example"):
                        check_text.check_library(path, name, fmt, original)
                else:
                    check_text.check_library(path, name, fmt, original)
                text.assert_called_once_with(path, name, fmt, linked=True)
                execute.assert_not_called()
                if failure == "linked":
                    load.assert_not_called()
                else:
                    load.assert_called_once_with(str(path.resolve()))
