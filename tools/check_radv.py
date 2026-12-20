"""Cross-check a local RADV export, in-process re-import and two dispatches.

The Vulkan binary format belongs to the driver. Never submit a blob from
this script to any API. Check the legacy Mesa 26.3.1 representation
offline, along with its independently queried text and the shader input.
"""

import argparse
import json
import os
import re
import struct
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path

from check_shader import BUILD, SHADER, SPV, audit, certificate, check_shader, replay

ISA = "7e1fbd299cd9bdbf40d1c28a546404d6627a9793a21871d30b47f16cad221ff8"
RUN = BUILD / "test-radv"
COUNT = 6 * 65536 + 1
GROUPS = (COUNT + 63) // 64 + 1
CHUNK = 1 << 20
MASK = 2**48 - 1
HEADER = 664
RECORD = struct.Struct("<4IQ32s")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return sha256(data).hexdigest()


def properties(log, all_words):
    result = {}
    for line in log.splitlines():
        if line.startswith("GPU: "):
            continue
        k, sep, v = line.partition("=")
        require(sep and k not in result and v, f"invalid property {line!r}")
        result[k] = v
    for key, want in {
        "vendor_id": 0x1002,
        "device_id": 0x13C0,
        "driver_id": 3,
        "first_subgroup": 64,
        "replay_subgroup": 64,
        "groups": GROUPS,
        "count": COUNT,
        "stride": (CHUNK + 64 if all_words else GROUPS * 64),
        "memory_flags": 14,
        "memory_heap": 0,
        "queue_family": 0,
        "first_checked": COUNT + 8256 + (2**32 if all_words else 0),
        "replay_checked": COUNT + 8256 + (2**32 if all_words else 0),
    }.items():
        require(int(result[key]) == want, key)
    for k in ("loader_api", "device_api"):
        require(int(result[k]) >= (1 << 22) + (4 << 12), k)
    for k in (
        "VK_KHR_pipeline_binary",
        "VK_KHR_pipeline_executable_properties",
        "VK_EXT_descriptor_buffer",
    ):
        require(int(result[k]) > 0, k)
    require(
        result["driver_name"] == "radv"
        and result["driver_info"] == "Mesa 26.3.1"
        and "RAPHAEL_MENDOCINO" in result["device"],
        "expected the pinned RADV device",
    )
    for p in ("first", "replay"):
        require(
            result[p + "_executable"] == "compute"
            and [result[p + f"_representation_{i}"] for i in range(3)]
            == ["NIR Shader(s)", "ACO IR", "Assembly"],
            f"{p} representations",
        )
    return result


def descriptors(data, props, n=COUNT):
    require(
        all(int(props[k]) >> 32 == 0xFFFF8000 for k in ("buffer_va", "table_va")),
        "unexpected high address bits",
    )
    base = int(props["buffer_va"]) & MASK
    dest = base + 4 * int(props["stride"])
    address = int(props["table_va"]) & MASK
    require(
        address == dest + 4 * int(props["stride"]) and address >> 32 == 0x8000,
        "descriptor buffer address",
    )
    require(
        address + 32 <= 0x800100000000 and address % 256 == 0, "descriptor alignment"
    )
    expected = b"".join(
        struct.pack("<QII", va, size * 4, 0x31016FAC)
        for va, size in [(base, n), (dest, int(props["stride"]))]
    )
    require(data == expected, "wrong descriptor bytes")
    return base, dest, address % 2**32


def launches(all_words):
    for n in [*range(1, 129), COUNT]:
        yield n, 0, 0
    if all_words:
        for start in range(0, 1 << 32, CHUNK):
            yield CHUNK, start, 1


def trace(data, props, all_words):
    seen = {}
    offset = elements = 0
    for n, start, full in launches(all_words):
        require(offset + RECORD.size <= len(data), "truncated trace")
        *fields, desc = RECORD.unpack_from(data, offset)
        groups = (n + 63) // 64 + 1
        require(
            fields == [n, groups, start, full, int(props["table_va"])],
            "dispatch parameters",
        )
        require(n + 64 <= groups * 64 <= int(props["stride"]), "dispatch size")
        descriptors(desc, props, n)
        require(seen.setdefault(n, desc) == desc, "descriptor differs across chunks")
        offset += RECORD.size
        elements += n
    require(
        offset == len(data) and elements == int(props["first_checked"]),
        "trace coverage",
    )
    return seen


def digests(src, dst, all_words):
    """Rebuild both SHA-256 streams without issuing Vulkan commands.

    For a fixed high half, the output stream consists of *two runs*.
    An even retained half owns the tie. Infinity owns one encoding and
    the remaining nonzero low halves quiet to the same NaN.
    """
    x, y = sha256(), sha256()
    for n in [*range(1, 129), COUNT]:
        x.update(src[: 4 * n])
        y.update(dst[: 4 * n])
    if all_words:
        row = bytearray(4 * 65536)
        row[::4] = bytes(range(256)) * 256
        row[1::4] = b"".join(bytes([b]) * 256 for b in range(256))
        for hi in range(65536):
            row[2::4] = bytes([hi & 255]) * 65536
            row[3::4] = bytes([hi >> 8]) * 65536
            x.update(row)
            if hi & 0x7FFF >= 0x7F80:
                split, other = int(hi & 0x7FFF == 0x7F80), hi | 64
            else:
                split, other = 32769 - (hi & 1), hi + 1
            y.update(struct.pack("<I", hi) * split)
            y.update(struct.pack("<I", other) * (65536 - split))
    return x.hexdigest(), y.hexdigest()


def output(src, dst, again):
    require(
        len(src) == len(dst) == GROUPS * 256 and dst == again, "output length or replay"
    )
    for i, ((x,), (y,)) in enumerate(
        zip(struct.iter_unpack("<I", src), struct.iter_unpack("<I", dst))
    ):
        if i >= COUNT:
            require((x, y) == (0xBADABBAD, 0xDEADBEEF), "padded output")
            continue
        expected = (i // 6 << 16) | (0, 1, 32767, 32768, 32769, 65535)[i % 6]
        require(x == (0x10000 if i == COUNT - 1 else expected), "different input")
        high, low = divmod(x, 65536)
        if x & 0x7FFFFFFF > 0x7F800000:
            want = high | 64
        else:
            want = high + (low > 32768 or (low == 32768 and high % 2))
        require(y == want, "different conversion")


def listing(data):
    words = []
    footer = b"MEM_ORDERED = 0\n\0"
    require(data.endswith(footer) and b"\0" not in data[:-1], "assembly termination")
    for raw in data[: -len(footer)].decode("ascii").splitlines():
        line = raw.strip()
        if not line or re.fullmatch(r"(?:BB[0-9]+|disasm):", line):
            continue
        inst, sep, hexwords = line.partition(";")
        require(
            sep
            and inst
            and re.fullmatch(r"[0-9a-f]{8}( [0-9a-f]{8}){0,2}", hexwords.strip()),
            f"unrecognized assembly line: {line!r}",
        )
        words.extend(int(h, 16) for h in hexwords.split())
    code = struct.pack(f"<{len(words)}I", *words)
    require(
        len(code) == 132 and sha(code) == ISA,
        "driver listing differs from expected image",
    )
    return code


def legacy(blob, ir, assembly, shader, nir):
    # Mesa 26.3.1, x86_64 host layout only. radv_shader_binary_legacy
    # embeds the base struct, including its four trailing padding bytes.
    # Do not locate the code by searching for the expected instructions.
    require(len(blob) >= HEADER and blob[:4] == bytes(4), "not RADV_BINARY_TYPE_LEGACY")

    def u32(offset):
        return struct.unpack_from("<I", blob, offset)[0]

    # ac_shader_config, radv_shader_info, radv_userdata_locations. RSRC2
    # selects three user SGPRs, group X only and one local ID component.
    require(
        struct.unpack_from("<6I", blob, 4) == (108, 8, 0, 0, 0, 0) and u32(40) == 0,
        "changed register or scratch allocation",
    )
    require(
        blob[44:46] == bytes([1, 0])
        and struct.unpack_from("<3I", blob, 48) == (0x202C0001, 0x86, 0),
        "unexpected resource configuration",
    )
    require(
        u32(64) == 64
        and u32(84) == 1
        and u32(88) == 0xB900
        and blob[112:114] == bytes([2, 1])
        and blob[180:182] == bytes([0, 2])
        and u32(240) == 1,
        "unexpected user SGPR layout",
    )
    require(
        blob[325] == 64
        and blob[327] == 5
        and struct.unpack_from("<3I6B", blob, 472) == (64, 1, 1, 1, 0, 0, 1, 0, 0),
        "unexpected wave, stage or workgroup IDs",
    )
    end = u32(632)
    size, exec_size, ir_size, dis_size, stats, debug = struct.unpack_from(
        "<6I", blob, 640
    )
    require(
        (size, exec_size, ir_size, dis_size, stats, debug)
        == (152, 132, len(ir), len(assembly), 0, 0),
        "unexpected legacy section sizes",
    )
    start = HEADER + stats
    require(
        end == start + size + ir_size + dis_size + debug and end <= len(blob),
        "bad total size",
    )
    code = blob[start : start + exec_size]
    require(sha(code) == ISA, "different native code field")
    require(
        blob[start + exec_size : start + size] == struct.pack("<I", 0xBF9F0000) * 5,
        "code padding",
    )
    require(
        blob[start + size : end - debug] == ir + assembly,
        "different debug representations",
    )
    # blob_write_uint32 first zero-aligns the stream; both subsequent
    # strings include the NUL. The final args_string is empty on this pin.
    pad = -end % 4
    require(
        blob[end:]
        == bytes(pad) + struct.pack("<I", len(shader)) + shader + nir + b"\0",
        "different shader, NIR, argument or alignment attachment",
    )
    return code, {
        "header": HEADER,
        "alignment_pad": pad,
        "stats": stats,
        "start": start,
        "exec_size": exec_size,
        "code_size": size,
        "code_tail": blob[start + exec_size : start + size].hex(),
        "ir_size": len(ir),
        "assembly_size": len(assembly),
        "debug": debug,
        "total": end,
        "shader_attachment": len(shader),
        "nir_size": len(nir),
        "args_size": 1,
        "blob": len(blob),
    }


def llvm(code, where):
    common = [
        "llvm-mc",
        "--triple=amdgcn-amd-amdhsa",
        "--mcpu=gfx1036",
        "--mattr=+wavefrontsize64,-wavefrontsize32",
    ]
    raw = " ".join(f"0x{b:02x}" for b in code) + "\n"
    r = subprocess.run(
        [*common, "--disassemble"],
        input=raw,
        text=True,
        capture_output=True,
        check=True,
    )
    require(
        not r.stderr and "s_endpgm" in r.stdout and "s_cbranch_execz" in r.stdout,
        "LLVM decode",
    )
    (where / "llvm.s").write_text(r.stdout)
    subprocess.run(
        [*common, "--filetype=obj", "-o", where / "llvm.o", where / "llvm.s"],
        check=True,
    )
    subprocess.run(
        [
            "llvm-objcopy",
            "--dump-section",
            ".text=" + str(where / "llvm.bin"),
            where / "llvm.o",
            "/dev/null",
        ],
        check=True,
    )
    require(code == (where / "llvm.bin").read_bytes(), "LLVM reassembly")


def proof(shader, code, table, props, blob, tables, module="CheckExport"):
    base, dest, low = descriptors(table, props)
    stride = int(props["stride"])
    lines = certificate("AMD", code) + [
        f"def shader : List X86.Byte := {list(shader)}",
        f"def desc : List X86.Byte := {list(table)}",
        f"def record : List X86.Byte := {list(blob[: HEADER + 152])}",
        f"def low : Word := {low}",
        f"def layout : Layout := ⟨{base}, {dest}, {COUNT * 4}, {stride * 4}, {GROUPS}⟩",
        "theorem shaderSeen : wordsLE shader = some SPIRV.image := by decide +kernel",
        "theorem layoutOK : Valid layout := by constructor <;> decide +kernel",
        "theorem tableOK : Bound layout (table layout low) := by constructor <;> decide +kernel",
        "theorem capturedTable : readTable low desc = some (table layout low) := by decide +kernel",
        "theorem sizeOK : record.length = 816 := by decide +kernel",
        "theorem fieldOK : fragment record = some captured := by decide +kernel",
        "theorem checked (m : X86.Memory) (debug : List X86.Byte) {xs ys : List Nat}",
        "    (p : xs.Perm (plan layout)) (q : ys.Perm (plan layout)) :",
        "    RaceFree layout (SPIRV.binary shader layout) ∧",
        "    RaceFree layout (exported (record ++ debug) desc low) ∧",
        "    ∃ s u, run ⟨m, SPIRV.binary shader layout⟩ xs = some s ∧",
        "      run ⟨m, exported (record ++ debug) desc low⟩ ys = some u ∧",
        "      Post layout m s ∧ Post layout m u ∧ s.mem = u.mem ∧",
        "      ∀ j, (table layout low).base ≤ j → j < (table layout low).base+32 → u.mem j = m j :=",
        "  equivalent shaderSeen sizeOK fieldOK seen capturedTable layoutOK tableOK debug m p q",
        *audit(),
        "theorem retained {m : X86.Memory} (placed : slots m low = desc) {xs ys : List Nat}",
        "    (p : (xs ++ ys).Perm (plan layout)) :",
        "    ∃ s, run ⟨m, supplied captured desc low⟩ xs = some s ∧",
        "      slots s.mem low = desc ∧ readTable low (slots s.mem low) = some (table layout low) :=",
        "  stable seen capturedTable layoutOK tableOK placed p",
        *audit("retained"),
        f"def allocation : Allocation := ⟨{base}, {stride}⟩",
        "theorem fits : allocation.Fits := by constructor <;> decide +kernel",
        "theorem placement : allocation.low = low := by decide +kernel",
        "theorem submissions (n : Nat) (positive : 0 < n) (room : n + 64 ≤ allocation.stride)",
        "    (tail : List X86.Byte) {m : X86.Memory}",
        "    (init : slots m low = (allocation.descriptors n).pack)",
        "    {xs ys : List Nat} (p : xs.Perm (plan (allocation.launch n)))",
        "    (q : ys.Perm (plan (allocation.launch n))) :",
        "    let d := allocation.launch n",
        "    let native := exported (record ++ tail) (slots m low) low",
        "    RaceFree d (SPIRV.binary shader d) ∧ RaceFree d native ∧",
        "    (∀ i j, (i ++ j).Perm (plan d) → ∃ s, run ⟨m, native⟩ i = some s ∧",
        "      readTable low (slots s.mem low) = some (allocation.descriptors n)) ∧",
        "    ∃ s u, run ⟨m, SPIRV.binary shader d⟩ xs = some s ∧ run ⟨m, native⟩ ys = some u ∧",
        "      Post d m s ∧ Post d m u ∧ s.mem = u.mem := by",
        "  rw [← placement] at init ⊢",
        "  exact Allocation.submitted shaderSeen sizeOK fieldOK seen fits positive room tail init p q",
        *audit("submissions"),
    ]
    for n, data in sorted(tables.items()):
        lines.extend(
            [
                f"example : 0 < {n} ∧ {n}+64 ≤ allocation.stride ∧",
                f"    (allocation.launch {n}).groups = {(n + 63) // 64 + 1} ∧",
                f"    (allocation.descriptors {n}).pack = {list(data)} := by decide +kernel",
            ]
        )
    if CHUNK in tables:
        lines.extend(
            [
                "theorem sweep (x : Word) (tail : List X86.Byte) {m : X86.Memory}",
                "    (init : slots m low = (allocation.descriptors Sweep.width).pack)",
                "    (inputs : ∀ i, i < Sweep.width →",
                "      X86.readD m ((allocation.launch Sweep.width).input i) =",
                "        BitVec.ofNat 32 (Sweep.chunk x*Sweep.width+i))",
                "    {ys : List Nat} (q : ys.Perm (plan (allocation.launch Sweep.width))) :",
                "    ∃ u, run ⟨m, exported (record ++ tail) (slots m low) low⟩ ys = some u ∧",
                "      X86.readLE u.mem ((allocation.launch Sweep.width).output (Sweep.offset x)) 4 =",
                "        BF16.spec x := by",
                "  obtain ⟨_, _, _, _, u, _, run, _, post, _⟩ := submissions Sweep.width",
                "    (by decide +kernel) (by decide +kernel) tail init q q",
                "  exact ⟨u, run, Sweep.observed allocation x inputs post⟩",
                *audit("sweep"),
            ]
        )
    for i, (w,) in enumerate(struct.iter_unpack("<I", code)):
        lines.append(
            f"example : decode (image.set {i} {w ^ 1}) ≠ some program := by decide +kernel"
        )
    for i in range(8):
        lines.append(
            f"example : readTable low (desc.set {4 * i} {table[4 * i] ^ 1}) ≠ "
            "some (table layout low) := by decide +kernel"
        )
    for i in (52, 112, 325, 472, 632, 640, 644, 656, 664, 796):
        lines.append(
            f"example : fragment (record.set {i} {blob[i] ^ 1}) ≠ some captured := by decide +kernel"
        )
    lines.extend(
        [
            "example : decode image.dropLast = none := by decide +kernel",
            "example : decode (image ++ [0xbf810000]) = none := by decide +kernel",
            "def tiny : Layout := ⟨0, 64, 4, 8, 2⟩",
            "def test (words : List Nat) (i : Nat) := invoke words (table tiny 0) i",
            "def observe (words : List Nat) (i : Nat) (x : Word) : Option Nat :=",
            "  match test words i with",
            "  | .load 0 resume => match resume x with",
            "    | .store 64 y .done => some y.toNat",
            "    | _ => none",
            "  | _ => none",
            "def idle : GPU.Task → Bool | .done => true | _ => false",
            "example : observe image 0 0x00018000 = some 2 := by decide +kernel",
            "example : observe (image.set 22 0x7ffe) 0 0x00018000 = some 1 := by decide +kernel",
            "example : idle (test image 1) = true := by decide +kernel",
            "example : idle (test image 64) = true := by decide +kernel",
            "example : observe (image.set 6 0xbf8c3f70) 0 1 = none := by decide +kernel",
            "example : observe (image.set 15 0xbf8cc07f) 0 1 = none := by decide +kernel",
            "example : observe (image.set 29 0xbf8c3f70) 0 1 = none := by decide +kernel",
            # With a bad second descriptor offset, even a masked lane of a
            # mixed wave encounters that scalar access, but a padded wave skips it.
            "example : idle (test (image.set 11 0xfa000014) 1) = false := by decide +kernel",
            "example : idle (test (image.set 11 0xfa000014) 64) = true := by decide +kernel",
        ]
    )
    replay(module, lines)


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ValueError("failed to reject a corrupt capture")


def flip(data, i):
    return data[:i] + bytes([data[i] ^ 1]) + data[i + 1 :]


def check_active(props, src, dst, all_words):
    want = digests(src, dst, all_words)
    for name in ("first", "replay"):
        require(
            (props[name + "_input"], props[name + "_output"]) == want,
            name + " active row digests",
        )
    print(
        f"Active words per pipeline: {props['first_checked']}, input {want[0]}, output {want[1]}"
    )


def normalized(blob):
    # Struct padding in the host binary varies between runs. Preserve
    # the SHA of the actual export locally. Retain only a cleared prefix.
    record = bytearray(blob[: HEADER + 152])
    record[60:64] = record[636:640] = bytes(4)
    return bytes(record)


def inspect(where, log, all_words):
    p = properties(log, all_words)
    files = {f.name: f.read_bytes() for f in where.iterdir() if f.is_file()}
    shader = files["argument.spv"]
    require(
        sha(shader) == SHADER and shader == SPV.read_bytes(), "wrong shader argument"
    )
    for name in ("global.key", "pipeline.key", "shader.key"):
        require(len(files[name]) == 32 and any(files[name]), name)
    table = files["table.bin"]
    descriptors(table, p)
    output(files["input.bin"], files["output.bin"], files["replay.bin"])
    for ext in ("dis", "aco", "nir", "trace"):
        require(
            files[f"first.{ext}"] == files[f"replay.{ext}"],
            f"changed {ext} after binary import",
        )
    log_bytes = files["first.trace"]
    tables = trace(log_bytes, p, all_words)
    require(tables[COUNT] == table, "standalone table differs from dispatch")
    check_active(p, files["input.bin"], files["output.bin"], all_words)
    require(
        (BUILD / "bf16-amd.dis").read_bytes()
        == b"disasm:\n" + files["first.dis"][:-1] + b"\n",
        "ordinary and diagnostic driver listings differ",
    )
    listed = listing(files["first.dis"])
    blob = files["pipeline.bin"]
    rep = (files["first.aco"], files["first.dis"], shader, files["first.nir"])
    code, layout = legacy(blob, *rep)
    require(listed == code, "native export disagrees with RADV listing")
    (where / "native.bin").write_bytes(code)
    llvm(code, where)
    corrupt = (
        0,
        4,
        8,
        12,
        16,
        20,
        24,
        40,
        44,
        45,
        48,
        52,
        56,
        64,
        84,
        88,
        112,
        180,
        240,
        325,
        327,
        472,
        484,
        487,
        632,
        *range(640, 664, 4),
        HEADER,
        HEADER + 131,
        HEADER + 132,
        HEADER + 152,
        HEADER + 152 + len(rep[0]),
        layout["total"],
        layout["total"] + layout["alignment_pad"],
        layout["total"] + layout["alignment_pad"] + 4,
        len(blob) - 2,
        len(blob) - 1,
    )
    for i in corrupt:
        reject(legacy, flip(blob, i), *rep)
    for bad in (blob[: HEADER - 1], blob[:-1], blob + b"\0"):
        reject(legacy, bad, *rep)
    for i in range(8):
        reject(descriptors, flip(table, i * 4), p)
    for bad in [
        log_bytes[:-1],
        log_bytes + bytes(1),
        *(flip(log_bytes, i) for i in (0, 4, 8, 12, 16, 24, len(log_bytes) - 1)),
    ]:
        reject(trace, bad, p, all_words)
    prefix = normalized(blob)
    require(
        legacy(prefix + blob[len(prefix) :], *rep) == (code, layout),
        "padding affected results",
    )
    summary = {
        "properties": p,
        "legacy": layout,
        "executable": sha(code),
        "runner": sha(RUN.read_bytes()),
        "prefix": sha(prefix),
        "launches": len(log_bytes) // RECORD.size,
        "tables": len(tables),
        "files": {k: sha(v) for k, v in files.items()},
    }
    (where / "manifest.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n"
    )
    print(
        f"{summary['launches']} dispatches per pipeline, {summary['tables']} distinct descriptor "
        f"tables, normalized prefix SHA-256 {summary['prefix']}",
        flush=True,
    )
    check_shader(where / "argument.spv")
    proof(shader, code, table, p, blob, tables)
    # Self-contained evidence for the fixed header and code projection.
    # No driver IR, opaque binary, uninitialized padding or keys included.
    archive = dict(summary, words=list(struct.unpack("<204I", prefix)))
    (where / "archive.json").write_text(
        json.dumps(archive, indent=2, sort_keys=True) + "\n"
    )
    print(
        "RADV executable: 132 bytes; SPIR-V, Vulkan argument, descriptor table, "
        "legacy export, both listings and LLVM round trip checked; "
        f"33 code, 8 table, 10 record, 9 trace and {len(corrupt) + 3 + 8} offline capture mutations"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--all", action="store_true")
    args = p.parse_args()
    where = Path(tempfile.mkdtemp(prefix="capture-", dir=BUILD))
    print(where, flush=True)
    cmd = [RUN.resolve(), SPV.resolve()] + (["--all"] if args.all else [])
    env = dict(os.environ, MESA_SHADER_CACHE_DISABLE="true")
    r = subprocess.run(
        cmd, check=False, cwd=where, env=env, capture_output=True, text=True
    )
    (where / "run.log").write_text(r.stdout)
    print(r.stdout, flush=True)
    if r.stderr:
        (where / "diagnostics.log").write_text(r.stderr)
        print(r.stderr, flush=True)
    r.check_returncode()
    require(not r.stderr, "unexpected Vulkan diagnostics")
    inspect(where, r.stdout, args.all)


if __name__ == "__main__":
    main()
