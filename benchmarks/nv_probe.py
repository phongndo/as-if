"""Build named, equal-length controls for the prefetch timing on z."""

import re
import struct
import subprocess
import sys
from pathlib import Path

import pin_merge as pm
from record import digest, require

BUILD = Path("build")
STOCK = BUILD / "nvh-g_stream.o"
IMAGE = "1eb567bb85e4c087711e1ce343a82e9d6c2b857cc225cc9919e07830450a31be"
CMOV = bytes.fromhex("49 0f 43 ff")
TWO = bytes.fromhex("0f 18 0f  0f 18 4f 40")
NOP = bytes.fromhex("0f 1f 07  0f 1f 47 40")
SOURCE = 0x216
HINTS = 0x272
WRAPPER = 0x4C0
DELTAS = (0, 16, 32, 48, 80, 96, 112, 127)
EDITS = {
    "g_here": (SOURCE, b"\x48"),  # cmovae rdi,rdi after xor edi,edi
    "g_nop": (HINTS, NOP),
    "g_first": (HINTS + 3, NOP[3:]),
    **{f"g_d{k}": (HINTS + 6, bytes([k])) for k in DELTAS},
}


def manual(path):
    """The same packed loop with an explicit permutation intrinsic."""
    require(path == BUILD / "manual/x86_64/nv_q8.h", "manual destination")
    src = Path("kernels/x86_64/nv_q8.h").read_text()
    old = (
        "    __m512i ids = _mm512_and_si512(w, _mm512_set1_epi32(0x0f0f0f0f));\n"
        "    __m512i u = _mm512_shuffle_epi8(_mm512_broadcast_i32x4(table), ids);"
    )
    new = "    __m512i u = _mm512_permutexvar_epi8(w, _mm512_broadcast_i32x4(table));"
    require(src.count(old) == 1 and src.count('"../nv_q8.h"') == 1, "packed baseline")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(src.replace(old, new).replace('"../nv_q8.h"', "<nv_q8.h>"))


def original():
    text = pm.pin.section(STOCK)
    require(
        digest(text) == IMAGE
        and text[SOURCE : SOURCE + 4] == CMOV
        and text[HINTS : HINTS + 7] == TWO,
        "pinned prefetch loop",
    )
    return text


def expected(text, name):
    if name == "g_stream":
        return text
    k, b = EDITS[name]
    return text[:k] + b + text[k + len(b) :]


def emit(path):
    name = path.stem.removeprefix("nvh-")
    require(name in EDITS and path == BUILD / f"nvh-{name}.o", "control destination")
    old = original()
    subprocess.run(
        [
            "llvm-objcopy",
            "--redefine-sym",
            f"g_stream={name}",
            "--redefine-sym",
            f"g_stream.cold={name}.cold",
            STOCK,
            path,
        ],
        check=True,
    )
    data = path.read_bytes()
    require(data.count(old) == 1, "unique text")
    replacement = expected(old, name)
    path.write_bytes(data.replace(old, replacement))
    require(pm.pin.section(path) == replacement, "changed object")


def checked_code(name, code):
    """A separate description of every permitted byte difference."""
    reference = original()
    changes = {
        i: (a, b)
        for i, (a, b) in enumerate(zip(reference, code, strict=True))
        if a != b
    }
    changed_nop = {0x276: (0x18, 0x1F), 0x277: (0x4F, 0x47)}
    if name == "g_stream":
        allowed = {}
    elif name == "g_here":
        allowed = {0x216: (0x49, 0x48)}
    elif name == "g_first":
        allowed = changed_nop
    elif name == "g_nop":
        allowed = changed_nop | {0x273: (0x18, 0x1F), 0x274: (0x0F, 0x07)}
    else:
        require(name in EDITS and name.startswith("g_d"), ("unknown loop", name))
        allowed = {0x278: (64, int(name[3:]))}
    require(changes == allowed, ("wrong loop", name, changes))


def linked(path):
    """Compare all linked bytes of wrapper and helper after resolving
    PC-relative data and the two failure edges. None of the timed
    controls changes the wrapper call displacement."""
    labels = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
    symbols = {
        r[2]: int(r[0], 16)
        for line in labels.splitlines()
        if len(r := line.split()) == 3 and r[1] == "T"
    }
    start = pm.address(path, ".text")
    text = pm.pin.section(path)
    base = pm.address(path, ".rodata")
    data = pm.data(path, ".rodata")
    pool = pm.data(STOCK, ".rodata")
    loads = {
        0x108: pm.data(STOCK, ".rodata.cst4"),
        0x1E7: pm.data(STOCK, ".rodata.cst16"),
    }
    require(
        len(pool) == 320 and len(loads[0x108]) == 4 and len(loads[0x1E7]) == 16,
        "pool sizes",
    )
    for i, k in enumerate((0x1AA, 0x1B8, 0x1C2, 0x1CC, 0x1DD)):
        loads[k] = pool[64 * i : 64 * (i + 1)]
    # Calls to a private failure stub and the stack protector edge.
    dis = subprocess.check_output(
        ["objdump", "-d", "-Mintel", "--no-show-raw-insn", path], text=True
    )

    def label(target):
        (name,) = re.findall(rf"^{target:016x} <([^>]+)>:", dis, re.MULTILINE)
        return name

    length = len(original())
    for name in ("g_stream", *EDITS):
        addr = symbols[name] - WRAPPER
        offset = addr - start
        require(addr % 64 == 0 and 0 <= offset <= len(text) - length, ("wrapper", name))
        code = bytearray(text[offset : offset + length])
        for k in (*loads, 0x484, 0x529):
            target = addr + k + 4 + struct.unpack_from("<i", code, k)[0]
            code[k : k + 4] = bytes(4)
            if k in loads:
                pos = target - base
                require(
                    pos >= 0 and data[pos : pos + len(loads[k])] == loads[k],
                    ("load", name, k),
                )
            else:
                expected_symbol = (
                    "__stack_chk_fail@plt" if k == 0x484 else name + ".cold"
                )
                require(label(target) == expected_symbol, ("failure edge", name, k))
        checked_code(name, code)


def faults():
    sample = original()
    for name, index in (
        ("g_d0", 0x278),
        ("g_stream", 0x274),
        ("g_here", 0x216),
        ("g_first", 0x276),
        ("g_nop", 0x274),
        ("g_d80", 0x520),
    ):
        bad = bytearray(expected(sample, name))
        bad[index] ^= 1
        try:
            checked_code(name, bad)
        except ValueError as exc:
            require(exc.args[0][0] == "wrong loop", str(exc))
        else:
            raise ValueError(("undetected byte change", name, index))


if __name__ == "__main__":
    action, dest = sys.argv[1:]
    require(action in ("emit", "manual"), "operation")
    (emit if action == "emit" else manual)(Path(dest))
