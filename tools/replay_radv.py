"""Offline checks of a RADV capture. No driver or Vulkan calls.

The retained words are the 664-byte fixed header with two padding
dwords cleared, and the code section. Reconstruct dispatch records
and data streams independently. Compare to the recorded SHA-256s.
"""

import argparse
import json
import re
import struct
import tempfile
from copy import deepcopy
from pathlib import Path

from check_radv import (
    BUILD,
    COUNT,
    GROUPS,
    HEADER,
    ISA,
    MASK,
    RECORD,
    SHADER,
    SPV,
    check_active,
    flip,
    launches,
    llvm,
    normalized,
    output,
    proof,
    properties,
    reject,
    require,
    sha,
    trace,
)

ARCHIVE = Path("benchmarks/evidence/radv.json")
PIN = "99cccbb4c42b0335d788cdb34ea6d6e60c134e0d3dff233b8f07b0ce37ecab62"
PREFIX = "438c4caa9f035a26b450fc24bfbe56879b447c3de360ec7602c97f133f56e103"
STREAMS = (
    "ada46352b257d7efe29181a796ad229502b8dd96d2f03df37759a7b492f829b4",
    "e1068c41e1ff3e3eac98ce2d9b01bb7acde96ac1006012600663e9c257d73a31",
)


def submission(props):
    base, stride, addr = (int(props[k]) for k in ("buffer_va", "stride", "table_va"))
    buf = bytearray()
    for n, start, full in launches(True):
        desc = struct.pack(
            "<8I",
            base & 0xFFFFFFFF,
            base >> 32 & 65535,
            n * 4,
            0x31016FAC,
            (base + 4 * stride) & 0xFFFFFFFF,
            (base + 4 * stride) >> 32 & 65535,
            stride * 4,
            0x31016FAC,
        )
        buf.extend(RECORD.pack(n, (n - 1) // 64 + 2, start, full, addr, desc))
    return buf


def boundary():
    src = bytearray()
    dst = bytearray()
    for upper in range(65536):
        for lower in (0, 1, 32767, 32768, 32769, 65535):
            x = upper * 65536 + lower
            y = (
                upper | 64
                if (x & 0x7FFFFFFF) > 0x7F800000
                else (x + 32767 + (upper & 1)) >> 16
            )
            src.extend(struct.pack("<I", x))
            dst.extend(struct.pack("<I", y))
    src.extend(struct.pack("<I", 65536))
    dst.extend(struct.pack("<I", 1))
    src.extend(struct.pack("<I", 0xBADABBAD) * (GROUPS * 64 - COUNT))
    dst.extend(struct.pack("<I", 0xDEADBEEF) * (GROUPS * 64 - COUNT))
    return src, dst


def record(data):
    raw = struct.pack("<204I", *data["words"])
    require(
        raw == normalized(raw) and sha(raw) == data["prefix"] == PREFIX,
        "header or padding",
    )
    layout = data["legacy"]
    code = raw[HEADER : HEADER + 132]
    require(sha(code) == data["executable"] == ISA, "ISA pin")
    require(
        struct.unpack_from("<6I", raw, 640)
        == (
            layout["code_size"],
            layout["exec_size"],
            layout["ir_size"],
            layout["assembly_size"],
            layout["stats"],
            layout["debug"],
        ),
        "sizes",
    )
    require(
        layout
        == {
            "header": 664,
            "alignment_pad": 3,
            "stats": 0,
            "start": 664,
            "exec_size": 132,
            "code_size": 152,
            "code_tail": "00009fbf" * 5,
            "ir_size": 2147,
            "assembly_size": 1758,
            "debug": 0,
            "total": 4721,
            "shader_attachment": 956,
            "nir_size": 2739,
            "args_size": 1,
            "blob": 8424,
        },
        "pinned RADV layout",
    )
    require(
        raw[-20:].hex() == layout["code_tail"]
        and data["words"][158] == layout["total"],
        "code padding and section boundary",
    )
    return raw, code


def corruptions(data, raw, log, props):
    # Exercise the parser below the archive digest. Updating the recorded
    # prefix hash too must not permit changes to unobserved header fields.
    offsets = (0, 60, 112, 325, 327, 484, 632, 636, 640, 664, 795, 796, 815)
    for i in offsets:
        bad = deepcopy(data)
        bad["words"][i // 4] ^= 1 << (8 * (i % 4))
        reject(record, bad)
        bad["prefix"] = sha(flip(raw, i))
        reject(record, bad)
    # Change every field of the first dispatch, the transition to the
    # exhaustive sweep, and the very last descriptor.
    for i in [*range(0, 56, 4), 56 * 129 + 8, 56 * 130 + 8, len(log) - 1]:
        reject(trace, flip(log, i), props, True)
    reject(trace, log[:-1], props, True)
    reject(trace, log + log[-56:], props, True)


def replay(data, xml=None, record_only=False):
    raw, code = record(data)
    props = properties(
        "\n".join(f"{k}={v}" for k, v in data["properties"].items()), True
    )
    f = data["files"]
    require(
        all(re.fullmatch(r"[0-9a-f]{64}", d) for d in [*f.values(), data["runner"]]),
        "digests",
    )
    require(f["argument.spv"] == SHADER, "shader input")
    for name in ("first", "replay"):
        require(
            (props[name + "_input"], props[name + "_output"]) == STREAMS,
            "active stream hashes",
        )
    for kind in ("dis", "aco", "nir"):
        require(f["first." + kind] == f["replay." + kind], "representation")
    require(
        f["first.dis"]
        == "04822a9347a4ccd26907898daef0d7dd9bfab38d0e7bfdb731407cc64eb2ee61",
        "assembly pin",
    )
    log = submission(props)
    require(sha(log) == f["first.trace"] == f["replay.trace"], "command trace")
    tables = trace(log, props, True)
    require(
        len(log) // RECORD.size == data["launches"] == 4225
        and len(tables) == data["tables"] == 130,
        "dispatch counts",
    )
    require(
        sha(tables[COUNT]) == f["table.bin"]
        and int(props["table_va"]) & MASK == 0x800000800200,
        "table",
    )
    corruptions(data, raw, log, props)
    src, dst = boundary()
    output(src, dst, dst)
    require(
        sha(src) == f["input.bin"] and sha(dst) == f["output.bin"] == f["replay.bin"],
        "test vector hashes",
    )
    if xml:
        from check_rdna import check

        check(xml.read_bytes(), code)
    if record_only:
        print(
            "RADV record: header, executable, 4,225 launches, 130 tables, boundary words "
            "and recorded stream hashes checked"
        )
        return
    require(sha(SPV.read_bytes()) == SHADER, "rebuilt SPIR-V")
    with tempfile.TemporaryDirectory(dir=BUILD) as path:
        llvm(code, Path(path))
    proof(SPV.read_bytes(), code, tables[COUNT], props, raw, tables, "CheckArchive")
    check_active(props, src, dst, True)
    print(
        "RADV archive: cleared header, ISA, 4,225 launches, 130 tables and both streams checked"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--xml", type=Path)
    parser.add_argument(
        "--record-only",
        action="store_true",
        help="skip rebuilding the shader, LLVM, Lean and the two exhaustive streams",
    )
    args = parser.parse_args()
    raw = args.archive.read_bytes()
    if args.archive.resolve() == ARCHIVE.resolve():
        require(sha(raw) == PIN, "changed retained capture")
    replay(json.loads(raw), args.xml, args.record_only)
