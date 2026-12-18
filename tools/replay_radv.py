"""Offline checks of a RADV capture. No driver or Vulkan calls.

The retained words are the 664-byte fixed header with two padding
dwords cleared, and the code section. Reconstruct dispatch records
and data streams independently. Compare to the recorded SHA-256s.
"""

import argparse
import json
from pathlib import Path
import re
import struct
import tempfile

from check_radv import (BUILD, COUNT, GROUPS, HEADER, ISA, MASK, RECORD, SHADER, SPV,
                        check_active, launches, llvm, normalized, output, proof,
                        properties, require, sha, trace)

ARCHIVE = Path("benchmarks/evidence/radv.json")


def submission(props):
    base, stride, addr = (int(props[k]) for k in ("buffer_va", "stride", "table_va"))
    buf = bytearray()
    for n, start, full in launches(True):
        desc = struct.pack("<8I", base & 0xffffffff, base >> 32 & 65535, n*4, 0x31016fac,
                           (base+4*stride) & 0xffffffff, (base+4*stride) >> 32 & 65535,
                           stride*4, 0x31016fac)
        buf.extend(RECORD.pack(n, (n-1)//64+2, start, full, addr, desc))
    return buf


def boundary():
    src = bytearray()
    dst = bytearray()
    for upper in range(65536):
        for lower in (0, 1, 32767, 32768, 32769, 65535):
            x = upper*65536 + lower
            y = (upper | 64 if (x & 0x7fffffff) > 0x7f800000
                 else (x + 32767 + (upper & 1)) >> 16)
            src.extend(struct.pack("<I", x))
            dst.extend(struct.pack("<I", y))
    src.extend(struct.pack("<I", 65536))
    dst.extend(struct.pack("<I", 1))
    src.extend(struct.pack("<I", 0xbadabbad) * (GROUPS*64-COUNT))
    dst.extend(struct.pack("<I", 0xdeadbeef) * (GROUPS*64-COUNT))
    return src, dst


def record(data):
    raw = struct.pack("<204I", *data["words"])
    require(raw == normalized(raw) and sha(raw) == data["prefix"], "header or padding")
    layout = data["legacy"]
    code = raw[HEADER:HEADER+132]
    require(sha(code) == data["executable"] == ISA, "ISA pin")
    require(struct.unpack_from("<6I", raw, 640) ==
            (layout["code_size"], layout["exec_size"], layout["ir_size"],
             layout["assembly_size"], layout["stats"], layout["debug"]), "sizes")
    require(layout == {
        "header": 664, "alignment_pad": 3, "stats": 0, "start": 664, "exec_size": 132,
        "code_size": 152, "code_tail": "00009fbf"*5, "ir_size": 2147, "assembly_size": 1758,
        "debug": 0, "total": 4721, "shader_attachment": 956, "nir_size": 2739,
        "args_size": 1, "blob": 8424,
    }, "pinned RADV layout")
    require(raw[-20:].hex() == layout["code_tail"] and data["words"][158] == layout["total"],
            "code padding and section boundary")
    return raw, code


def replay(data, xml=None):
    raw, code = record(data)
    props = properties("\n".join(f"{k}={v}" for k, v in data["properties"].items()), True)
    f = data["files"]
    require(all(re.fullmatch(r"[0-9a-f]{64}", d) for d in [*f.values(), data["runner"]]), "digests")
    require(sha(SPV.read_bytes()) == f["argument.spv"] == SHADER, "shader input")
    for kind in ("dis", "aco", "nir"):
        require(f["first."+kind] == f["replay."+kind], "representation")
    require(f["first.dis"] == "04822a9347a4ccd26907898daef0d7dd9bfab38d0e7bfdb731407cc64eb2ee61",
            "assembly pin")
    log = submission(props)
    require(sha(log) == f["first.trace"] == f["replay.trace"], "command trace")
    tables = trace(log, props, True)
    require(len(log)//RECORD.size == data["launches"] == 4225 and
            len(tables) == data["tables"] == 130, "dispatch counts")
    require(sha(tables[COUNT]) == f["table.bin"] and
            int(props["table_va"]) & MASK == 0x800000800200, "table")
    src, dst = boundary()
    output(src, dst, dst)
    require(sha(src) == f["input.bin"] and sha(dst) == f["output.bin"] == f["replay.bin"],
            "test vector hashes")
    with tempfile.TemporaryDirectory(dir=BUILD) as path:
        llvm(code, Path(path))
    if xml:
        from check_rdna import check
        check(xml.read_bytes(), code)
    proof(SPV.read_bytes(), code, tables[COUNT], props, raw, tables, "CheckArchive")
    check_active(props, src, dst, True)
    print("RADV archive: cleared header, ISA, 4,225 launches, 130 tables and both streams checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--xml", type=Path)
    args = parser.parse_args()
    replay(json.loads(args.archive.read_text()), args.xml)
