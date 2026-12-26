"""Review the connection between source roots, Make and the object proof."""

import hashlib
import io
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tests.cross import leaf_images
    from tools import leaf_contracts as leaves
    from tools import portable_bytes


class LeafContracts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.table = self.root / leaves.TABLE
        self.table.parent.mkdir()
        self.source = Path("kernels/x86_64/pair.S")
        self.proof = Path("AsIf/X86/Pair.lean")
        for path in (self.source, self.proof):
            file = self.root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.touch()
        digest = hashlib.sha256(b"code").hexdigest()
        self.rows = [
            f"as_if_{s} {digest} {self.source} AsIf.X86.Pair AsIf.X86.Pair.{s}\n"
            for s in ("a", "b")
        ]
        self.table.write_text("".join(self.rows))
        self.contracts = leaves.read(self.root)
        self.obj = Path("build/pair.o")
        self.bindings = [
            ("X86", f"AsIf.X86.Pair.{s}Bytes", f"as_if_{s}", self.obj)
            for s in ("a", "b")
        ]
        self.trace = f"clang -c {self.source} -o {self.obj}\n"

    def test_table(self):
        self.assertEqual(list(self.contracts), ["as_if_a", "as_if_b"])
        self.assertEqual(self.contracts["as_if_a"].proof, self.proof)
        a, b = self.rows
        for bad in (
            "",
            b + a,
            a + a,
            a + b.replace("as_if_b", "as_if_a"),
            a + b.replace("Pair.b", "Pair.a"),
            a.replace("x86_64", ".."),
            a.replace("x86_64", "unknown"),
            a.replace(self.contracts["as_if_a"].sha256, "0"),
            a.replace("pair.S", "absent.S"),
            a.replace("AsIf.X86.Pair ", "AsIf.X86.Other "),
            a.rstrip() + " unreviewed\n",
        ):
            self.table.write_text(bad)
            with self.subTest(table=bad), self.assertRaises(ValueError):
                leaves.read(self.root)
        self.table.write_text(a)
        (self.root / self.source).unlink()
        (self.root / self.source).symlink_to(self.root / self.proof)
        with self.assertRaisesRegex(ValueError, "indirect"):
            leaves.read(self.root)

    def test_code_identity(self):
        entry = self.contracts["as_if_a"]
        entry.check_code("as_if_a", b"code")
        with self.assertRaisesRegex(ValueError, "changed bytes"):
            entry.check_code("as_if_a", b"codd")
        with self.assertRaisesRegex(ValueError, "changed bytes"):
            entry._replace(sha256=hashlib.sha256(b"").hexdigest()).check_code(
                "as_if_a", b""
            )

    def test_single_instruction(self):
        # Two entries with the same code, just as for the NEON weighted sums.
        before = b"hdr--origorig--"
        site = leaf_images.Site(0x100, 5, "fsub", "v0, v1, v2")
        after = b"hdr--editorig--"
        hit = (site.address, b"edit", site.opcode, site.operands)
        leaf_images.verify_edit(before, after, site, [hit])
        for code in (
            before,
            b"hdr--origedit--",
            b"hdr--editedit--",
            b"new--editorig--",
            after[:-1],
            after + b"x",
        ):
            with (
                self.subTest(code=code),
                self.assertRaisesRegex(ValueError, "one instruction"),
            ):
                leaf_images.verify_edit(before, code, site, [hit])
        for decoded in (
            [],
            [hit, hit],
            [(0x104, *hit[1:])],
            [(0x100, b"orig", *hit[2:])],
            [(0x100, b"edit", "fmul", site.operands)],
            [(0x100, b"edit", "fsub", "v0, v2, v1")],
        ):
            with (
                self.subTest(rows=decoded),
                self.assertRaisesRegex(ValueError, "replacement"),
            ):
                leaf_images.verify_edit(before, after, site, decoded)

    def test_stale_object(self):
        stale = self.root / self.obj
        stale.parent.mkdir()
        stale.write_bytes(b"old")
        makefile = self.root / "Makefile"
        for dry, action in (
            ("", "true"),
            ("n", "printf fresh >build/pair.o"),
            ("", "printf fresh >build/pair.o"),
        ):
            makefile.write_text(
                f"{self.obj}: {self.source}\n\tmkdir -p build\n\t{action} # -c $< -o $@\n"
            )
            with (
                self.subTest(dry=dry, action=action),
                patch.dict(os.environ, {"MAKEFLAGS": dry}),
                redirect_stdout(io.StringIO()),
            ):
                built = portable_bytes.assemble(
                    self.bindings, self.contracts, self.root
                )
                if dry or action == "true":
                    with (
                        self.assertRaisesRegex(ValueError, "missing fresh object"),
                        built,
                    ):
                        self.fail("accepted stale object")
                else:
                    with built as rows:
                        self.assertEqual(len(rows), 2)
                        for *_, path in rows:
                            self.assertEqual(path.read_bytes(), b"fresh")
                self.assertEqual(list(stale.parent.iterdir()), [stale])
                self.assertEqual(stale.read_bytes(), b"old")

    def test_shared_object(self):
        def check(trace):
            leaves.match_build(self.contracts, self.bindings, trace)

        check("mkdir -p build\n" + self.trace)
        for bad in (
            "",
            self.trace * 2,
            self.trace.replace("pair.S", "other.S"),
            self.trace.replace("pair.o", "other.o"),
            self.trace + self.trace.replace("pair", "extra"),
        ):
            with (
                self.subTest(trace=bad),
                self.assertRaisesRegex(ValueError, "assembly"),
            ):
                check(bad)
        with self.assertRaisesRegex(ValueError, "symbols"):
            leaves.match_build(self.contracts, self.bindings[:1], self.trace)
        first = self.contracts["as_if_a"]
        for change, why in (
            (first._replace(source=self.source.with_name("other.S")), "conflicting"),
            (first._replace(execution="AsIf.RISCV.wrong"), "architecture"),
            (first._replace(decoder="AsIf.AArch64.decode"), "architecture"),
            (first._replace(source=Path("kernels/riscv/pair.S")), "architecture"),
        ):
            self.contracts["as_if_a"] = change
            with self.subTest(edit=change), self.assertRaisesRegex(ValueError, why):
                check(self.trace)
