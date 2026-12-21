"""Compare pinned layer 6 NVFP4 expert bytes across two published containers.

Only the ranges in ranges.json are attested here. No network or model loader.
The paired files have different formats, quantization and tensor inventories.
"""

import argparse
import hashlib
import json
import struct
import sys
from fractions import Fraction
from pathlib import Path

from project import binary
from state import require

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from gguf_index import directory

FILES = {
    "st": (
        "thinkingmachines/Inkling-2-Mini",
        "5703cc202c340ac1bfcaa761345d5fd4cfc1d21c",
        "model-00001-of-00001.safetensors",
        19526019168,
    ),
    "gg": (
        "ggml-org/Inkling-2-Mini-GGUF",
        "0bdc580634ceac4c4d921f452777bf44228de9af",
        "Inkling-2-Mini-NVFP4.gguf",
        17627963488,
    ),
}
ROWS, EXPERTS = 2304, (0, 47)
PROJECTIONS = {"w2": ("down", 1152), "w13": ("gate_up", 2304)}


def unique(entries):
    obj = dict(entries)
    require(len(entries) == len(obj), "duplicate JSON key")
    return obj


def plan():
    p = Path(__file__).with_name("ranges.json")
    items = json.loads(p.read_bytes(), object_pairs_hook=unique)
    need = {"st-head", "gg-head", "st-outer"}
    for key in PROJECTIONS:
        need.add(f"gg-{key}-outer")
        for e in EXPERTS:
            need.update((f"st-{key}-code-{e}", f"st-{key}-scale-{e}", f"gg-{key}-{e}"))
    require(items.keys() == need, "range inventory")
    for name, (file, pos, n, digest) in items.items():
        require(
            name.startswith(file + "-") and 0 <= pos < pos + n <= FILES[file][3], name
        )
        require(len(digest) == 64 and bytes.fromhex(digest).hex() == digest, name)
    return items


def region(root, whole, name, item):
    file, pos, length, digest = item
    _, _, filename, size = FILES[file]
    path = root / (filename if whole else name)
    require(path.stat().st_size == (size if whole else length), ("file length", name))
    with path.open("rb") as f:
        f.seek(pos if whole else 0)
        data = f.read(length)
    require(
        len(data) == length and hashlib.sha256(data).hexdigest() == digest,
        ("digest", name),
    )
    return data


def compare(codes, scales, packed, rows, width, interleaved):
    """Safetensors low nibble first. GGUF has four scales then four 16-value blocks."""
    require(rows > 0 and rows % 2 == 0 and width > 0 and width % 64 == 0, "shape")
    blocks = width // 16
    require(
        len(codes) == 8 * rows * blocks and len(scales) == rows * blocks, "matrix size"
    )
    require(
        len(packed) == 9 * len(scales) and max(scales) < 127, "NVFP4 scale or length"
    )
    for row in range(rows):
        # In the fused projection, safetensors alternates the two halves.
        src = (row % (rows // 2)) * 2 + row // (rows // 2) if interleaved else row
        for col in range(0, blocks, 4):
            start = 9 * (row * blocks + col)
            block = src * blocks + col
            require(
                packed[start : start + 4] == scales[block : block + 4],
                ("scale", row, col),
            )
            for j in range(4):
                src0, dst0 = (block + j) * 8, start + 4 + 8 * j
                for k in range(8):
                    lo = (codes[src0 + k // 2] >> (4 * (k % 2))) & 15
                    hi = (codes[src0 + 4 + k // 2] >> (4 * (k % 2))) & 15
                    if packed[dst0 + k] != lo + 16 * hi:
                        raise ValueError(("payload", row, col + j, k))


def outer(data, packed):
    maxima = struct.unpack("<129f", data)
    require(maxima[-1] == 2688, "denominator")
    for j, (m, s) in enumerate(
        zip(maxima[:-1], struct.unpack("<128f", packed), strict=True)
    ):
        require(m > 0 and binary(Fraction(m) / 2688) == s, ("outer scale", j))


def verify(root, whole=False):
    todo = plan()

    def take(name, start, size):
        item = todo.pop(name)
        require(item[1:3] == [start, size], ("tensor offset or size", name))
        return region(root, whole, name, item)

    gg = take("gg-head", 0, 11979872)
    gt, tensors = directory(gg)
    require(gt == len(gg) and len(tensors) == 744, "GGUF inventory")
    st = take("st-head", 0, 148416)
    require(int.from_bytes(st[:8], "little") + 8 == len(st), "safetensors header size")
    head = json.loads(st[8:], object_pairs_hook=unique)
    st_outer = take("st-outer", 691264, 1032)

    def original(key, dtype, shape, size):
        info = head[f"model.llm.layers.6.mlp.experts.{key}"]
        lo, hi = info["data_offsets"]
        require(
            info["dtype"] == dtype and info["shape"] == shape and hi - lo == size, key
        )
        return len(st) + lo

    def gguf(key, dtype, shape):
        dims, kind, offset = tensors[f"blk.6.ffn_{key}"]
        require(kind == dtype and dims == shape, key)
        return gt + offset

    result = {}
    for key, (name, width) in PROJECTIONS.items():
        stem = key + "_weight"
        projection = name + "_exps."
        begin = original(stem + "_amax", "F32", [128], 512)
        denom = original(stem + "_outer_scale_denominator", "F32", [1], 4)
        offset = begin - 691264
        require(denom == begin + 512 and offset == (516 if key == "w2" else 0), key)
        scales = take(f"gg-{key}-outer", gguf(projection + "scale", 0, (128,)), 512)
        outer(st_outer[offset : offset + 516], scales)
        count = ROWS * (width // 16)
        code_base = original(stem, "U8", [128, ROWS, width // 2], 128 * 8 * count)
        scale_base = original(
            stem + "_scale", "F8_E4M3", [128, ROWS, width // 16], 128 * count
        )
        gg_base = gguf(projection + "weight", 40, (width, ROWS, 128))
        for expert in EXPERTS:
            codes = take(
                f"st-{key}-code-{expert}", code_base + 8 * expert * count, 8 * count
            )
            levels = take(
                f"st-{key}-scale-{expert}", scale_base + expert * count, count
            )
            packed = take(f"gg-{key}-{expert}", gg_base + 9 * expert * count, 9 * count)
            compare(codes, levels, packed, ROWS, width, key == "w13")
            result[key, expert] = codes, levels
    require(not todo, "unused regions")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--files", type=Path, help="directory containing both original files"
    )
    mode.add_argument(
        "--slices", type=Path, help="directory containing the exact named slices"
    )
    mode.add_argument(
        "--plan",
        action="store_true",
        help="print names, inclusive ranges, URLs and hashes",
    )
    args = parser.parse_args()
    if args.plan:
        for name, (file, pos, n, sha) in plan().items():
            repo, revision, filename, _ = FILES[file]
            print(
                name,
                f"{pos}-{pos + n - 1}",
                f"https://huggingface.co/{repo}/resolve/{revision}/{filename}",
                sha,
            )
        return
    matrices = verify(args.files or args.slices, bool(args.files))
    for (key, e), (codes, levels) in matrices.items():
        print(
            f"layer=6 expert={e} {key} codes={len(codes) * 2} block_scales={len(levels)}"
        )
    print("All selected codes, block scales and 256 outer scales agree")


if __name__ == "__main__":
    main()
