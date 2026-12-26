"""Portable controls for BF16 workload identities and modeled path counts."""

import hashlib
import json
import struct
import tarfile
import unittest
from pathlib import Path

if __package__:
    from . import row_inputs as r
else:
    import row_inputs as r


class RowInputs(unittest.TestCase):
    def test_rounding(self):
        # Independent bias-and-shift reference. Every retained half includes
        # both signs of the infinity/NaN boundary and both parities at ties.
        for high in range(65536):
            for low in (0, 1, 0x7FFF, 0x8000, 0x8001, 0xFFFF):
                word = (high << 16) | low
                if word & 0x7FFFFFFF > 0x7F800000:
                    want = high | 0x40
                else:
                    want = (word + 0x7FFF + (high & 1)) >> 16
                got = r._bf16(word)
                if got != want:
                    self.fail(f"BF16({word:08x}) = {got:04x}, expected {want:04x}")

    def test_original_workloads(self):
        # The two manifests contain the original C generator and oracle hashes.
        # evidence.py independently pins these studies' combined data identity.
        self.assertEqual(r.SEEDS, (11, 29, 47))
        folder = Path(__file__).with_name("evidence")
        for suite, cases in (
            ("primary", [("dense", 4096, 0, 0)]),
            (
                "controls",
                [
                    ("tiny", 33, 0, 0),
                    ("tail", 4099, 1, 3),
                    ("zero", 4096, 0, 1),
                    ("bits", 4096, 0, 2),
                ],
            ),
        ):
            with tarfile.open(folder / f"bf16-{suite}.tar.gz") as archive:
                manifest = archive.extractfile("manifest.json")
                if manifest is None:
                    self.fail(f"no {suite} manifest")
                runs = json.load(manifest)["runs"]
            for name, n, offset, kind in cases:
                self.assertEqual(r.size(name), (n, offset))
                for seed in r.SEEDS:
                    key = f"bench-bf16-{n}-o{offset}-k{kind}-as_if_row-vs-as_if_bf16_row-s{seed}"
                    old = runs[key]
                    desc = r.describe(name, seed)
                    src, out = r.words(name, seed)
                    self.assertEqual((len(src), len(out)), (4 * n, 2 * n))
                    self.assertEqual(
                        (desc["n"], desc["offset"]), (old["units"], offset)
                    )
                    for field, data in (("input_sha256", src), ("output_sha256", out)):
                        self.assertEqual(
                            hashlib.sha256(data).hexdigest(), old[field], key
                        )
                        self.assertEqual(desc[field], old[field], key)

    def test_position_swap(self):
        for seed in r.SEEDS:
            src, out = map(bytearray, r.words("dense", seed))
            struct.pack_into("<I", src, 0, 0x00010000)
            struct.pack_into("<H", out, 0, 1)
            self.assertEqual(r.words("early", seed), (src, out))
            for data, width in ((src, 4), (out, 2)):
                last = slice(4032 * width, 4033 * width)
                data[:width], data[last] = data[last], data[:width]
            self.assertEqual(r.words("late", seed), (src, out))

    def test_equal_outputs(self):
        expected = struct.pack("<H", 0x80) * 4096
        for name, changed in (
            ("same", ()),
            ("first", (0,)),
            ("last", (4032,)),
            ("group", range(64)),
            ("spread", range(0, 4096, 64)),
            ("all", range(4096)),
        ):
            src = bytearray(struct.pack("<I", 0x00800000) * 4096)
            for i in changed:
                struct.pack_into("<I", src, i * 4, 0x007FFFFF)
            for seed in r.SEEDS:
                self.assertEqual(r.words(name, seed), (src, expected), name)
                self.assertEqual(r.describe(name, seed), r.describe(name, 11), name)

    def test_source_tags(self):
        low, high = "007fffff", "00800000"
        equal = {
            "same": high + high + high,
            "first": low + high + high,
            "last": high + high + low,
            "group": low + low + high,
            "spread": low + high + low,
            "all": low + low + low,
        }
        self.assertEqual(len(set(equal.values())), 6)
        seen = {}
        for name in r.CASES:
            n, _ = r.size(name)
            for seed in r.SEEDS:
                tag = r.source_tag(name, seed)
                self.assertEqual(r.describe(name, seed)["source_tag"], tag)
                # The stream starts with the same dense block.
                src, _ = r.words("dense" if name == "stream" else name, seed)
                want = "".join(
                    src[i * 4 : i * 4 + 4][::-1].hex() for i in (0, 1, min(n - 1, 4032))
                )
                self.assertEqual(tag, want)
                if name in equal:
                    self.assertEqual(tag, equal[name])
                # Across the whole plan, length and tag identify the input.
                key = n, tag
                digest = r.describe(name, seed)["input_sha256"]
                self.assertEqual(seen.setdefault(key, digest), digest)

    def test_stream(self):
        # This periodic stream differs from bf16-stream's uninterrupted PRNG.
        self.assertEqual(r.size("stream"), (16777216, 0))
        desc = r.describe("stream", 29)
        src, out = r.words("stream", 29)
        for data, block, field in zip(
            (src, out),
            r.words("dense", 29),
            ("input_sha256", "output_sha256"),
            strict=True,
        ):
            self.assertEqual(len(data), len(block) * 4096)
            view = memoryview(data)
            for i in range(0, len(data), len(block)):
                if view[i : i + len(block)] != block:
                    self.fail(f"{field} differs at byte offset {i}")
            self.assertEqual(desc[field], hashlib.sha256(data).hexdigest())

    def test_path_counts(self):
        fields = (
            "zero_exponent_lanes",
            "nonzero_corrections",
            "failed_probe_groups",
            "masked_reload_lanes",
            "old_prefix_commits",
            "old_corrected_groups",
            "masked_suffix_groups",
        )
        # In tail, two of three corrections are in the unprobed suffix.
        # In zero, every reread recovers the same signed zero.
        expected = {
            "dense": (0, 0, 0, 0, 64, 0, 0),
            "early": (1, 1, 1, 1, 0, 128, 0),
            "late": (1, 1, 1, 1, 63, 2, 0),
            "zero": (1366, 0, 64, 1366, 0, 128, 0),
            "bits": (15, 15, 14, 15, 0, 128, 0),
            "tiny": (0, 0, 0, 0, 0, 2, 2),
            "tail": (3, 3, 1, 1, 63, 3, 1),
            "same": (0, 0, 0, 0, 64, 0, 0),
            "first": (1, 1, 1, 1, 0, 128, 0),
            "last": (1, 1, 1, 1, 63, 2, 0),
            "group": (64, 64, 1, 64, 0, 128, 0),
            "spread": (64, 64, 64, 64, 0, 128, 0),
            "all": (4096, 4096, 64, 4096, 0, 128, 0),
            "stream": (0, 0, 0, 0, 262144, 0, 0),
        }
        self.assertEqual(r.CASES, tuple(expected))
        for seed in r.SEEDS:
            if seed == 29:
                expected["bits"] = (14, 14, 13, 14, 0, 128, 0)
            if seed == 47:
                expected["bits"] = (17, 17, 17, 17, 3, 122, 0)
            for name, counts in expected.items():
                desc = r.describe(name, seed)
                self.assertEqual(tuple(desc[k] for k in fields), counts, (name, seed))

    def test_description_controls(self):
        d = json.loads(json.dumps(r.describe("tail", 11)))
        r.check_description("tail", 11, d)
        for key, value in d.items():
            wrong = (value + 1, float(value)) if type(value) is int else (value[::-1],)
            for bad in wrong:
                with self.assertRaisesRegex(ValueError, f"mismatch in {key}"):
                    r.check_description("tail", 11, d | {key: bad})
            with self.assertRaisesRegex(ValueError, "description fields"):
                r.check_description(
                    "tail", 11, {k: v for k, v in d.items() if k != key}
                )
        with self.assertRaisesRegex(ValueError, "description fields"):
            r.check_description("tail", 11, d | {"extra": 0})
        with self.assertRaisesRegex(ValueError, "mismatch in offset"):
            r.check_description("tail", 11, d | {"offset": True})
        with self.assertRaisesRegex(ValueError, "mismatch in input_sha256"):
            r.check_description("tail", 29, d)
        # Mutating a returned dictionary must never alter the reader's oracle.
        damaged = r.describe("tail", 11)
        damaged["n"] = 4096
        with self.assertRaisesRegex(ValueError, "mismatch in n"):
            r.check_description("tail", 11, damaged)

    def test_selectors(self):
        for fn in (r.words, r.describe, r.source_tag):
            with self.assertRaisesRegex(ValueError, "workload"):
                fn("unknown", 11)
            for seed in (11.0, 0, 12):
                self.assertRaisesRegex(ValueError, "seed", fn, "dense", seed)


if __name__ == "__main__":
    unittest.main()
