"""Cross-check a specific wave64 program with AMD's public RDNA 2 XML.

The expected operand fields below are a manual reading of the assembly.
Read field locations, opcode numbers and instruction sizes from the XML.
This deliberately covers only the forms used by the BF16 shader.
"""

import argparse
import xml.etree.ElementTree as ET
from pathlib import Path

from check_radv import ISA, require, sha

XML = "d671ecbc36543674ab59e9b2feffd56718fd2137e7ad913c314f2e2508b9f4f7"

# Zero operands and disabled modifiers are implicit. All unspecified
# fields and all bits outside the named fields and encoding must be zero.
PROGRAM = (
    ("S_MOV_B32", "ENC_SOP1", {"SSRC0": 3}),
    ("S_MOVK_I32", "ENC_SOPK", {"SDST": 3, "SIMM16": 0x8000}),
    ("S_LOAD_DWORDX4", "ENC_SMEM", {"SBASE": 1, "SDATA": 4, "SOFFSET": 125}),
    ("V_LSHL_ADD_U32", "ENC_VOP3", {"SRC1": 134, "SRC2": 256}),
    ("S_WAITCNT", "ENC_SOPP", {"SIMM16": 0xC07F}),
    ("S_LSHR_B32", "ENC_SOP2", {"SDST": 1, "SSRC0": 6, "SSRC1": 130}),
    ("V_CMPX_GT_U32", "ENC_VOPC", {"SRC0": 1}),
    ("S_CBRANCH_EXECZ", "ENC_SOPP", {"SIMM16": 22}),
    ("S_LOAD_DWORDX4", "ENC_SMEM", {"SBASE": 1, "SOFFSET": 125, "OFFSET": 16}),
    ("V_LSHLREV_B32", "ENC_VOP2", {"SRC0": 130}),
    (
        "BUFFER_LOAD_DWORD",
        "ENC_MUBUF",
        {"OFFEN": 1, "SOFFSET": 128, "SRSRC": 1, "VDATA": 1},
    ),
    ("S_WAITCNT", "ENC_SOPP", {"SIMM16": 0x3F70}),
    (
        "V_AND_B32",
        "VOP2_VOP_SDWA",
        {
            "DST_SEL": 6,
            "S0": 1,
            "SRC0": 249,
            "SRC0_SEL": 6,
            "SRC1_SEL": 5,
            "VDST": 2,
            "VSRC0": 129,
            "VSRC1": 1,
        },
    ),
    (
        "V_OR_B32",
        "VOP2_VOP_SDWA",
        {
            "DST_SEL": 6,
            "S0": 1,
            "SRC0": 249,
            "SRC0_SEL": 6,
            "SRC1_SEL": 5,
            "VDST": 3,
            "VSRC0": 192,
            "VSRC1": 1,
        },
    ),
    (
        "V_ADD3_U32",
        "VOP3_INST_LITERAL",
        {"SRC0": 258, "SRC1": 255, "SRC2": 257, "VDST": 2, "LITERAL": 0x7FFF},
    ),
    (
        "V_AND_B32",
        "VOP2_INST_LITERAL",
        {"SRC0": 255, "VDST": 1, "VSRC1": 1, "LITERAL": 0x7FFFFFFF},
    ),
    (
        "V_CMP_LT_U32",
        "VOPC_INST_LITERAL",
        {"SRC0": 255, "VSRC1": 1, "LITERAL": 0x7F800000},
    ),
    (
        "V_CNDMASK_B32",
        "VOP2_VOP_SDWA",
        {
            "DST_SEL": 6,
            "SRC0": 249,
            "SRC0_SEL": 5,
            "SRC1_SEL": 6,
            "VDST": 2,
            "VSRC0": 2,
            "VSRC1": 3,
        },
    ),
    ("S_WAITCNT", "ENC_SOPP", {"SIMM16": 0xC07F}),
    ("BUFFER_STORE_DWORD", "ENC_MUBUF", {"OFFEN": 1, "SOFFSET": 128, "VDATA": 2}),
    ("S_ENDPGM", "ENC_SOPP", {}),
)


def fields(enc, raw):
    bits = 0
    result = {}
    for field in enc.findall("MicrocodeFormat/BitMap/Field"):
        name = field.findtext("FieldName")
        value = length = 0
        for index, part in enumerate(field.findall("BitLayout/Range")):
            require(int(part.attrib["Order"]) == index, "field order")
            start = int(part.findtext("BitOffset"))
            size = int(part.findtext("BitCount"))
            mask = (1 << size) - 1
            require(not bits & (mask << start), "overlapping field")
            bits |= mask << start
            value |= ((raw >> start) & mask) << length
            length += size
        result[name] = value
    require(raw & ~bits == 0, "reserved bits")
    return result


def check(xml, code):
    require(sha(xml) == XML, "AMD XML pin")
    isa = ET.fromstring(xml).find("ISA")
    assert isa is not None
    require(
        isa.findtext("Architecture/ArchitectureName") == "AMD RDNA 2", "architecture"
    )
    enc_root = isa.find("Encodings")
    inst_root = isa.find("Instructions")
    assert enc_root is not None and inst_root is not None
    encodings = {e.findtext("EncodingName"): e for e in enc_root}
    instructions = {i.findtext("InstructionName"): i for i in inst_root}
    pos = count = 0
    for name, kind, want in PROGRAM:
        enc = encodings[kind]
        bit_count = enc.findtext("BitCount")
        assert bit_count is not None
        size = int(bit_count) // 8
        require(pos + size <= len(code), "truncated instruction")
        raw = int.from_bytes(code[pos : pos + size], "little")
        mask_text = enc.findtext("EncodingIdentifierMask")
        ident_root = enc.find("EncodingIdentifiers")
        assert mask_text is not None and ident_root is not None
        mask = int(mask_text, 2)
        require(
            raw & mask in {int(v.text, 2) for v in ident_root if v.text is not None},
            name,
        )
        f = fields(enc, raw)
        count += len(f)
        inst_encs = instructions[name].find("InstructionEncodings")
        assert inst_encs is not None
        opcodes = {
            int(op_text)
            for e in inst_encs
            if e.findtext("EncodingName") == kind
            and (op_text := e.findtext("Opcode")) is not None
        }
        require(opcodes == {f.pop("OP")}, f"opcode {name}")
        f.pop("ENCODING")
        require({k: v for k, v in f.items() if v} == want, f"operands {name}: {f}")
        if name == "S_CBRANCH_EXECZ":
            require(pos + size + 4 * f["SIMM16"] == len(code) - 4, "EXECZ destination")
        pos += size
    require(pos == len(code) and sha(code) == ISA, "wrong executable")
    print(f"AMD RDNA 2 XML: {len(PROGRAM)} instructions, {count} fields, {pos} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("xml", type=Path)
    parser.add_argument("native", type=Path)
    args = parser.parse_args()
    check(args.xml.read_bytes(), args.native.read_bytes())
