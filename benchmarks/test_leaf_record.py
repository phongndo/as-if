"""Attack the live and archived cross-architecture checks without running an ELF."""

import struct
import sys
import unittest
from hashlib import sha256
from pathlib import Path
from unittest.mock import patch

with patch.object(sys, "path", [str(Path(__file__).resolve().parents[1]), *sys.path]):
    from tests.cross import leaf_elf, leaf_record, leaves, vector_policy, vl_policy


class CrossRecord(unittest.TestCase):
    def setUp(self):
        self.record = leaf_record.load()
        self.images = self.record["images"]
        self.runs = self.record["runs"]

    def test_record(self):
        traces = leaf_record.verify(self.record)
        self.assertEqual(
            [len(v) for v in vector_policy.explore(traces).values()], [2, 6, 14]
        )
        # Swap two viable CPUs and reroute only the response at the band edge.
        with self.assertRaisesRegex(ValueError, "policy"):
            vector_policy.explore([traces[1], traces[0], *traces[2:]])
        bad = bytearray(traces[-1])
        bad[30] = 16
        with self.assertRaisesRegex(ValueError, "policy"):
            vector_policy.explore([*traces[:-1], bytes(bad)])

    def test_mapped_function(self):
        arch = "riscv64"
        code = bytes.fromhex(self.images[arch + "-leaves"])
        table = leaf_elf.symbols(code, arch)
        self.assertEqual(len(table), 41)
        with self.assertRaises(ValueError):
            leaf_elf.symbols(code, "aarch64")
        ph = struct.unpack_from("<Q", code, 32)[0]
        n = struct.unpack_from("<H", code, 56)[0]
        [rx] = [
            off
            for off in range(ph, ph + 56 * n, 56)
            if struct.unpack_from("<II", code, off) == (1, 5)
        ]
        for field, value in ((4, 4), (4, 7), (8, 0), (32, 1)):
            changed = bytearray(code)
            struct.pack_into("<I" if field == 4 else "<Q", changed, rx + field, value)
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                leaf_elf.symbols(bytes(changed), arch)
        a, b = b"as_if_df_mul_rvv_step", b"as_if_df_add_rvv_step"
        self.assertEqual(code.count(a), 1)
        with self.assertRaises(ValueError):
            leaf_elf.symbols(code.replace(a, b), arch)

    def test_duplicate_reports(self):
        self.runs[-1] = self.runs[-2]
        with self.assertRaisesRegex(ValueError, "inventory"):
            leaf_record.verify(self.record)

    def test_edited_instruction(self):
        trial = next(item for item in self.runs if "change" in item)
        change = trial["change"]
        with (
            patch.dict(change, {"offset": 0}),
            self.assertRaisesRegex(ValueError, "outside"),
        ):
            leaf_record.verify(self.record)
        with (
            patch.dict(change, {"after": change["before"]}),
            self.assertRaisesRegex(ValueError, "instruction"),
        ):
            leaf_record.verify(self.record)
        with (
            patch.dict(trial, {"status": 0}),
            self.assertRaisesRegex(ValueError, "status"),
        ):
            leaf_record.verify(self.record)
        with (
            patch.dict(trial, {"stdout": self.runs[0]["stdout"]}),
            self.assertRaisesRegex(ValueError, "blame"),
        ):
            leaf_record.verify(self.record)

    def test_moved_multiply(self):
        for arch in ("riscv64", "aarch64"):
            trial = min(
                (r for r in self.runs if r["image"].startswith(arch + "-axpby_")),
                key=lambda r: r["change"]["offset"],
            )
            change = trial["change"]
            base = bytes.fromhex(self.images[arch + "-leaves"])
            src = bytes.fromhex(change["before"])
            dst = bytes.fromhex(change["after"])
            # Reseal the wrong edit at the preceding load or the next multiply.
            for shift in (-4, 4):
                pos = change["offset"] + shift
                before = base[pos : pos + 4]
                after = bytes(
                    a ^ b ^ c for a, b, c in zip(before, src, dst, strict=True)
                )
                moved = dict(
                    change,
                    offset=pos,
                    address=change["address"] + shift,
                    before=before.hex(),
                    after=after.hex(),
                )
                digest = sha256(base[:pos] + after + base[pos + 4 :]).hexdigest()
                with (
                    self.subTest(arch=arch, shift=shift),
                    patch.dict(trial, {"change": moved, "sha256": digest}),
                    self.assertRaisesRegex(ValueError, "outside expected instruction"),
                ):
                    leaf_record.verify(self.record)

    def test_compressed_boundaries(self):
        def sites(hex_code):
            return list(
                leaf_record.edit_sites("riscv64", bytes.fromhex(hex_code), ["vfmul.vv"])
            )

        # The same bytes at offset 2 follow a compressed instruction in
        # the first stream and straddle two instructions in the second.
        self.assertEqual(sites("0100 57102092 8280"), [(2, "vfmul.vv")])
        self.assertEqual(sites("1300 57102092"), [])
        for bad in ("1f0000000000", "5710", "01"):
            with self.subTest(code=bad), self.assertRaises(ValueError):
                sites(bad)

    def test_unrelated_change_in_return_pair(self):
        # Even with a fresh image digest another edit in the driver is fatal.
        name = "riscv64-truncate"
        image = bytearray.fromhex(self.images[name])
        extension = b"hypot_vl "
        image[image.index(extension)] ^= 1
        self.images[name] = image.hex()
        for row in self.runs:
            if row["image"] == name:
                row["sha256"] = sha256(image).hexdigest()
        with self.assertRaisesRegex(ValueError, "also changed driver"):
            leaf_record.verify(self.record)

    def test_projection(self):
        good = self.runs[0]
        cut = next(r for r in self.runs if r["image"] == "riscv64-truncate")
        a, av = vl_policy.split_lengths(good["stdout"])
        b, bv = vl_policy.split_lengths(cut["stdout"])
        self.assertEqual(a, b)
        self.assertEqual((av[2], bv[2]), (2, 1))
        self.assertEqual(
            vl_policy.observe(good["cpu"], cut["stdout"], good["stdout"]), a
        )
        with self.assertRaisesRegex(ValueError, "row 2"):
            vl_policy.observe(good["cpu"], cut["stdout"])
        with (
            patch.dict(cut, {"stdout": good["stdout"]}),
            self.assertRaisesRegex(ValueError, "return trace"),
        ):
            leaf_record.verify(self.record)
        for bad in (a, good["stdout"][:-3] + "\n", good["stdout"] + "\n"):
            with self.assertRaisesRegex(ValueError, "lengths"):
                vl_policy.observe(good["cpu"], bad)

    def test_incomplete_plan(self):
        with patch.dict(leaves.TARGETS):
            del leaves.TARGETS["riscv64"]
            with self.assertRaisesRegex(ValueError, "matrix"):
                leaves.check_reports()
        with (
            patch.dict(leaves.WIDTH_CONTROLS, {"aarch64": ()}),
            self.assertRaisesRegex(ValueError, "strip controls"),
        ):
            leaves.check_reports()

    def test_mislabeled_cpu(self):
        plan = leaves.TARGETS["riscv64"]
        cpus = plan["cpus"]
        for bad in ([cpus[0]] * 6, cpus[::-1], cpus[:-1]):
            with self.assertRaises(ValueError):
                leaves.mutations("riscv64", dict(plan, cpus=bad))
        for a in cpus:
            for b in cpus:
                if a != b:
                    with self.subTest(model=a, actual=b), self.assertRaises(ValueError):
                        vl_policy.check_lengths(a, vl_policy.expected_lengths(b))
