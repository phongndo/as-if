"""The inventory must catch a plausible edit with unchanged printed summaries."""

import tempfile
import unittest
from pathlib import Path

from archives import listing, verify


class InventoryTests(unittest.TestCase):
    def test_content_and_coverage(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            deep = root / "a" / "data"
            deep.parent.mkdir()
            deep.write_bytes(b"1000")
            other = root / "b"
            other.write_bytes(b"2000")
            pin = listing(root)
            verify(root, pin)
            for data in (b"1001", b"", None):
                with self.subTest(data=data), self.assertRaises(ValueError):
                    if data is None:
                        deep.unlink()
                    else:
                        deep.write_bytes(data)
                    verify(root, pin)
            deep.write_bytes(b"1000")
            extra = root / "c"
            extra.write_bytes(b"1000")
            with self.assertRaises(ValueError):
                verify(root, pin)
            extra.unlink()
            deep.unlink()
            other.write_bytes(b"1000")
            deep.symlink_to(other)
            with self.assertRaises(ValueError):
                listing(root)
