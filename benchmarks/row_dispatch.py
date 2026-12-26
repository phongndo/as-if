"""Tie each measured row batch to its selected entry in a checked ELF image.

Image and Timer are Linux x86-64 host checks. The two check_* functions replay
normalized records without loading code. The caller pins the study's complete
image evidence as well as the DSO hashes. A symbol slice cannot authenticate
the rest of an ELF file.
"""

import ctypes as ct
import hashlib
import json
import os
import re
import subprocess
from copy import deepcopy
from itertools import pairwise
from pathlib import Path
from typing import Any, NamedTuple, TypedDict

ROW = "as_if_bf16_row"
CODE = "dbdde472aec78b02ead9645ca3e6275cdf6537b0c99730cce258f2eb8483fea9"
MASKED = "as_if_bf16_masked"
MASKED_CODE = "3cda4a07688eccbf0df103b9062f1cee75c50b370d0d354192979bae259a352a"
MEASURE = "as_if_measure_checked"
REPEAT = "as_if_repeat_checked"
SCHEDULES = (
    "pair32",
    "pair64",
    "pair128",
    "pair256",
    "single64",
    "single128",
    "probe32",
    "probe64",
    "probe128",
)
EXACT = (
    "as_if_row",
    "packed_integer",
    "packed_lift",
    "packed_single",
    "packed_adaptive",
    *SCHEDULES,
)
ARMS = (ROW, MASKED, *EXACT, "packed_flush")
SYMBOLS = (MEASURE, REPEAT, "inputs", *ARMS)
CONTROLS = (
    "row-byte",
    "masked-byte",
    "timer-edge",
    "alternate-exact",
    "row-as-masked",
    "masked-as-row",
    "short-batch",
    "length",
    "return-slot",
    "return-pc",
    "mxcsr",
)

# The entire relocation-free row_dispatch.S loop. The only indirect call is
# 41 ff d4 at +75. Its continuation increments RBP and decrements RBX. The
# backedge at +148 leads to the same call only after the operand comparisons.
DISPATCH = bytes.fromhex(
    "5341544155415641575541514989fc4989f54989d64989cf"
    "4c89c331ed4d89214d8969084d8971104d89791849895920"
    "488d4424f849894138488d050e00000049894140410fae59"
    "48eb1841ffd448ffc548ffcb488b0424488b5424f8483b50"
    "40753c488b04244c89ef4c89f64c89fa4c3b20752a483b78"
    "087524483b7010751e483b50187518488d0c2b483b482075"
    "0e4885db75b5c7405000000000eb07c74050010000004889"
    "6828488958300fae584c4883c4085d415f415e415d415c5b"
    "c3"
)
# The study's two link orders have the same 204-byte timer apart from
# these five E8 displacements. Check each edge before masking it. The
# other four destinations are PLT slots relative to the executable load,
# also checked by name at instruction boundaries in _check_calls.
TIMER_CALLS = (58, 96, 110, 194, 199)
TIMER_CODE = "71e5f922853493df6d6733187aeec705afc5778c40ca803d70835a9693b978d7"
Record = dict[str, Any]


class Receipt(TypedDict):
    name: str
    image: str
    target: int
    n: int
    requested: int
    completed: int
    remaining: int
    src_mod64: int
    dst_mod64: int
    source_tag: str
    slot_mod16: int
    return_pc: int
    mxcsr_before: int
    mxcsr_after: int
    elapsed_ns: int


class _Batch(ct.Structure):
    _fields_ = [
        ("target", ct.c_uint64), ("source", ct.c_uint64), ("dest", ct.c_uint64),
        ("n", ct.c_uint64), ("requested", ct.c_uint64), ("completed", ct.c_uint64),
        ("remaining", ct.c_uint64), ("slot", ct.c_uint64), ("pc", ct.c_uint64),
        ("before", ct.c_uint32), ("after", ct.c_uint32), ("status", ct.c_uint32),
    ]  # fmt: skip


def _require(ok, why):
    if not ok:
        raise ValueError(why)


def _digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _natural(value):
    return type(value) is int and 0 <= value < 2**64


def _check_range(item, *, code):
    fields = {"vaddr", "offset", "size", "sha256", "segment"}
    if code:
        fields.add("bytes")
    _require(isinstance(item, dict) and item.keys() == fields, "ELF range fields")
    segment = item["segment"]
    _require(isinstance(segment, list) and len(segment) == 4, "ELF segment")
    addr, off, n = item["vaddr"], item["offset"], item["size"]
    _require(all(map(_natural, (addr, off, n, *segment))), "ELF bounds")
    va, fileoff, filesz, memsz = segment
    _require(
        0 < n
        and (va - fileoff) % 4096 == 0
        and addr - va == off - fileoff >= 0
        and addr - va + n <= filesz <= memsz
        and va + memsz < 2**64
        and fileoff + filesz < 2**64,
        "ELF load does not cover file range",
    )
    sha = item["sha256"]
    _require(isinstance(sha, str) and re.fullmatch("[0-9a-f]{64}", sha), "ELF digest")
    if code:
        raw = item["bytes"]
        _require(isinstance(raw, str) and len(raw) == n * 2, "code length")
        data = bytes.fromhex(raw)
        _require(data.hex() == raw and _digest(data) == sha, "code digest mismatch")


def _check_image(image, sha, symbols):
    _require(
        isinstance(image, dict) and image.keys() == {"sha256", "symbols", "rodata"},
        "image fields",
    )
    _require(
        isinstance(sha, str)
        and image["sha256"] == sha
        and re.fullmatch("[0-9a-f]{64}", sha),
        "wrong image",
    )
    entries = image["symbols"]
    _require(
        isinstance(entries, dict) and entries.keys() == set(symbols), "image symbols"
    )
    _check_range(image["rodata"], code=False)
    for s in entries.values():
        _check_range(s, code=True)
    # In the study DSOs all selected entries share one executable PT_LOAD.
    # Reject contradictory file mappings even when virtual ranges are disjoint.
    loads = {tuple(s["segment"]) for s in entries.values()}
    _require(len(loads) == 1, "inconsistent executable segment")
    [(va, off, filesz, memsz)] = loads
    rva, roff, rfilesz, rmemsz = image["rodata"]["segment"]
    _require(
        _disjoint(va, memsz, rva, rmemsz) and _disjoint(off, filesz, roff, rfilesz),
        "overlapping code and constants segments",
    )
    order = sorted(entries.values(), key=lambda s: s["vaddr"])
    for a, b in pairwise(order):
        _require(a["vaddr"] + a["size"] <= b["vaddr"], "overlapping symbols")


def _rel32(code: bytes, start: int, at: int) -> int:
    return start + at + 5 + int.from_bytes(code[at + 1 : at + 5], "little", signed=True)


def _edges(symbols: Record) -> dict[str, int]:
    row = symbols[ROW]
    _require(row["size"] == 316 and row["sha256"] == CODE, "different BF16 row bytes")
    masked = symbols[MASKED]
    _require(
        masked["size"] == 434 and masked["sha256"] == MASKED_CODE,
        "different BF16 masked bytes",
    )
    # The two row objects are adjacent in both link orders. Their unequal
    # padded lengths distinguish a swap even when the ranges stay disjoint.
    first, second = sorted((row, masked), key=lambda s: s["vaddr"])
    _require(
        first["vaddr"] % 64 == 0
        and second["vaddr"] == first["vaddr"] + (first["size"] + 63) // 64 * 64,
        "unexpected BF16 row placement",
    )
    loop = symbols[REPEAT]
    _require(loop["bytes"] == DISPATCH.hex(), "different dispatcher bytes")
    timer = symbols[MEASURE]
    code = bytes.fromhex(timer["bytes"])
    _require(
        len(code) == 204 and all(code[i] == 0xE8 for i in TIMER_CALLS),
        "unexpected timer calls",
    )
    begin, dispatch, end, abort, fail = [
        _rel32(code, timer["vaddr"], i) for i in TIMER_CALLS
    ]
    _require(dispatch == loop["vaddr"], "timer does not call the checked dispatcher")
    base = timer["segment"][0]
    _require(
        begin == end == base + 64 and abort == base + 48 and fail == base + 80,
        "different timer PLT targets",
    )
    shape = bytearray(code)
    for i in TIMER_CALLS:
        shape[i + 1 : i + 5] = bytes(4)
    _require(_digest(bytes(shape)) == TIMER_CODE, "different timer instructions")
    for name in SCHEDULES:
        probe = symbols[name]
        tail = bytes.fromhex(probe["bytes"])
        _require(
            len(tail) >= 5
            and tail[-5] == 0xE9
            and _rel32(tail, probe["vaddr"], len(tail) - 5)
            == symbols["packed_lift"]["vaddr"],
            f"{name} tail is not locally bound to packed_lift",
        )
    site = loop["vaddr"] + DISPATCH.index(bytes.fromhex("41ffd4"))
    return {
        "timer_call": timer["vaddr"] + TIMER_CALLS[1],
        "row_call": site,
        "return_pc": site + 3,
    }


def check_evidence(
    evidence: Record, sha256: str, external: dict[str, str] | None = None
) -> None:
    """Check symbol identities and the two dispatch edges, without native tools."""
    if external is None:
        external = {}
    _require(
        isinstance(evidence, dict)
        and evidence.keys()
        == {"image", "external", "timer_call", "row_call", "return_pc"},
        "dispatch evidence fields",
    )
    _check_image(evidence["image"], sha256, SYMBOLS)
    others = evidence["external"]
    _require(
        isinstance(others, dict)
        and isinstance(external, dict)
        and others.keys() == external.keys()
        and all(isinstance(name, str) and name for name in others)
        and not others.keys() & set(SYMBOLS),
        "external arm selection",
    )
    for name, sha in external.items():
        _check_image(others[name], sha, (name,))
    for field, value in _edges(evidence["image"]["symbols"]).items():
        _require(
            type(evidence[field]) is int and evidence[field] == value,
            "dispatch edge mismatch",
        )


def check_receipt(
    receipt: Receipt,
    evidence: Record,
    name: str,
    n: int,
    reps: int,
    elapsed_ns: int,
    offset: int = 0,
    *,
    source_tag: str,
) -> None:
    """Replay a single batch against already checked evidence and the trial row."""
    _require(
        isinstance(name, str) and (name in ARMS or name in evidence["external"]),
        "unknown row implementation",
    )
    _require(
        all(_natural(v) and v for v in (n, reps, elapsed_ns))
        and 4 * n < 2**64
        and _natural(offset),
        "invalid batch extent or time",
    )
    _require(
        isinstance(source_tag, str) and re.fullmatch("[0-9a-f]{24}", source_tag),
        "invalid expected source tag",
    )
    image = evidence["external"].get(name, evidence["image"])
    expected: Receipt = {
        "name": name,
        "image": image["sha256"],
        "target": image["symbols"][name]["vaddr"],
        "n": n,
        "requested": reps,
        "completed": reps,
        "remaining": 0,
        "src_mod64": 4 * offset % 64,
        "dst_mod64": 2 * offset % 64,
        "source_tag": source_tag,
        "slot_mod16": 8,
        "return_pc": evidence["return_pc"],
        "mxcsr_before": 0x1F80,
        "mxcsr_after": 0x1F80,
        "elapsed_ns": elapsed_ns,
    }
    _require(
        isinstance(receipt, dict) and receipt.keys() == expected.keys(),
        "receipt fields",
    )
    for key, value in expected.items():
        _require(
            type(receipt.get(key)) is type(value) and receipt.get(key) == value,
            f"receipt mismatch in {key}",
        )


def _elf(path: Path, sha: str, names: tuple[str, ...]) -> Record:
    """Apply the linked .text checks of tools/check_text.py to all slices at once."""
    raw = path.read_bytes()
    _require(_digest(raw) == sha, "different library file")
    [info] = json.loads(
        subprocess.check_output(
            [
                "llvm-readobj",
                "--elf-output-style=JSON",
                "--file-header",
                "--program-headers",
                "--symbols",
                "--sections",
                "--relocations",
                "--expand-relocs",
                path,
            ]
        )
    )
    _require(
        info["FileSummary"]["Format"] == "elf64-x86-64"
        and info["ElfHeader"]["Type"] == "SharedObject (0x3)",
        "expected x86-64 shared object",
    )
    sections = [s["Section"] for s in info["Sections"]]
    loads = [
        h["ProgramHeader"]
        for h in info["ProgramHeaders"]
        if h["ProgramHeader"]["Type"]["Name"] == "PT_LOAD"
    ]

    def extract(section, address, size, code):
        begin, end = section["Address"], section["Address"] + section["Size"]
        _require(
            section["Name"]["Name"] == (".text" if code else ".rodata")
            and section["Type"]["Name"] == "SHT_PROGBITS"
            and section["Flags"]["Value"] == (6 if code else 2)
            and begin <= address < address + size <= end,
            "invalid symbol or constants section",
        )
        for group in info["Relocations"]:
            target = sections[group["SectionIndex"]]["Info"]
            _require(
                target != section["Index"]
                and not any(
                    begin <= r["Relocation"]["Offset"] < end for r in group["Relocs"]
                ),
                "relocation in executable code or constants",
            )
        [load] = [
            p
            for p in loads
            if p["VirtualAddress"] < address + size
            and address < p["VirtualAddress"] + p["MemSize"]
        ]
        _require(
            load["Flags"]["Value"] == (5 if code else 4), "invalid ELF permissions"
        )
        offset = section["Offset"] + address - begin
        data = raw[offset : offset + size]
        _require(len(data) == size, "short ELF range")
        item = {
            "vaddr": address,
            "offset": offset,
            "size": size,
            "sha256": _digest(data),
            "segment": [
                load[k] for k in ("VirtualAddress", "Offset", "FileSize", "MemSize")
            ],
        }
        if code:
            item["bytes"] = data.hex()
        _check_range(item, code=code)
        return item

    [rodata] = [s for s in sections if s["Name"]["Name"] == ".rodata"]
    symbols = {}
    for name in names:
        [s] = [
            item["Symbol"]
            for item in info["Symbols"]
            if item["Symbol"]["Name"]["Name"] == name
        ]
        _require(s["Type"]["Name"] == "Function", "ELF entry is not a function")
        symbols[name] = extract(
            sections[s["Section"]["Value"]], s["Value"], s["Size"], True
        )
    image = {
        "sha256": sha,
        "symbols": symbols,
        "rodata": extract(rodata, rodata["Address"], rodata["Size"], False),
    }
    _check_image(image, sha, names)
    return image


def _check_calls(path: Path, edges: dict[str, int]) -> None:
    """Use instruction boundaries in addition to the relative displacement check."""
    text = subprocess.check_output(
        [
            "llvm-objdump",
            "-d",
            "--no-show-raw-insn",
            f"--disassemble-symbols={MEASURE},{REPEAT}",
            path,
        ],
        text=True,
    )
    calls = [
        (int(pc, 16), dst.strip())
        for pc, dst in re.findall(
            r"^\s*([0-9a-f]+):\s+callq?\s+(.+)$", text, re.MULTILINE
        )
    ]
    direct = [(pc, dst) for pc, dst in calls if not dst.startswith("*")]
    _require(
        [(pc, dst) for pc, dst in calls if dst.startswith("*")]
        == [(edges["row_call"], "*%r12")]
        and [pc for pc, _ in direct]
        == [edges["timer_call"] + i - TIMER_CALLS[1] for i in TIMER_CALLS]
        and direct[0][1].endswith("<clock_gettime@plt>")
        and direct[1][0] == edges["timer_call"]
        and direct[1][1].endswith(f"<{REPEAT}>")
        and direct[2][1].endswith("<clock_gettime@plt>")
        and direct[3][1].endswith("<abort@plt>")
        and direct[4][1].endswith("<__stack_chk_fail@plt>"),
        "unexpected calls in timer or dispatcher",
    )


class _Map(NamedTuple):
    start: int
    end: int
    perms: str
    offset: int
    device: int
    inode: int
    stack: bool


def _maps() -> list[_Map]:
    result = []
    for line in Path("/proc/self/maps").read_text().splitlines():
        span, perms, offset, device, inode, *label = line.split(maxsplit=5)
        start, end = (int(x, 16) for x in span.split("-"))
        major, minor = (int(x, 16) for x in device.split(":"))
        result.append(
            _Map(
                start,
                end,
                perms,
                int(offset, 16),
                os.makedev(major, minor),
                int(inode),
                label == ["[stack]"],
            )
        )
    return result


def _mapping(maps, start, length):
    _require(0 < start < start + length < 2**64, "nonwrapping range required")
    for m in maps:
        if m.start <= start and start + length <= m.end:
            return m
    raise ValueError("no single mapping covers range")


def _backing(mapping: _Map, stat: os.stat_result) -> None:
    # Btrfs can expose the superblock device in maps but a subvolume
    # device in stat. Resolve the kernel's link for this exact mapping.
    span = f"{mapping.start:x}-{mapping.end:x}"
    try:
        target = os.readlink(f"/proc/self/map_files/{span}")
        _require(
            os.path.isabs(target) and not target.endswith(" (deleted)"),
            "unlinked library mapping",
        )
        match = os.path.samestat(os.stat(target), stat)
    except OSError:
        raise ValueError("cannot identify mapped library file") from None
    _require(
        match and mapping.inode == stat.st_ino, "mapping is backed by a different file"
    )


def _bias(lib: ct.CDLL) -> int:
    # Linux/glibc RTLD_DI_LINKMAP. The first field of link_map is l_addr.
    dlinfo = ct.CDLL(None).dlinfo
    dlinfo.argtypes = [ct.c_void_p, ct.c_int, ct.c_void_p]
    dlinfo.restype = ct.c_int
    link_map = ct.POINTER(ct.c_size_t)()
    _require(
        dlinfo(lib._handle, 2, ct.byref(link_map)) == 0 and link_map, "missing link map"
    )
    return int(link_map[0])


class Image:
    """One fresh library. Raw process addresses are used only by the live checks."""

    def __init__(self, path: Path, sha256: str, symbols: tuple[str, ...]):
        self.path = Path(path).resolve(strict=True)
        self._data = _elf(self.path, sha256, symbols)
        self.lib = ct.CDLL(str(self.path), mode=os.RTLD_LOCAL | os.RTLD_NOW)
        self._base = _bias(self.lib)
        self.evidence()

    def address(self, symbol: str) -> int:
        return self._base + self._data["symbols"][symbol]["vaddr"]

    def copy_id(self) -> str:
        """Distinguish the staged files without exporting process addresses."""
        stat = self.path.stat()
        return _digest(f"{stat.st_dev}:{stat.st_ino}:{stat.st_ctime_ns}".encode())

    def evidence(self) -> Record:
        stat = self.path.stat()
        _require(
            _digest(self.path.read_bytes()) == self._data["sha256"],
            "library changed after loading",
        )
        maps = _maps()
        seen = set()
        symbols = self._data["symbols"]
        for name, item in [*symbols.items(), (".rodata", self._data["rodata"])]:
            address = self._base + item["vaddr"]
            if name != ".rodata" and name != REPEAT:
                pointer = ct.cast(getattr(self.lib, name), ct.c_void_p).value
                _require(pointer == address, "resolved symbol is in a different image")
            mapping = _mapping(maps, address, item["size"])
            if mapping not in seen:
                _backing(mapping, stat)
                _require(
                    all(m.device == mapping.device for m in seen),
                    "inconsistent mapping devices",
                )
                seen.add(mapping)
            _require(
                mapping.perms == ("r--p" if name == ".rodata" else "r-xp")
                and mapping.offset + address - mapping.start == item["offset"],
                "incorrect file backing or mapping permissions",
            )
            _require(
                not any(
                    m.device == mapping.device
                    and m.inode == mapping.inode
                    and "w" in m.perms
                    and m.offset < item["offset"] + item["size"]
                    and item["offset"] < m.offset + m.end - m.start
                    for m in maps
                ),
                "writable alias of code or constants",
            )
            _require(
                _digest(ct.string_at(address, item["size"])) == item["sha256"],
                "mapped bytes differ",
            )
        return deepcopy(self._data)


def _ptr(p: ct.c_void_p | int) -> int:
    address = p.value if isinstance(p, ct.c_void_p) else p
    if type(address) is not int or address <= 0:
        raise ValueError("missing buffer pointer")
    return address


def _disjoint(a, size, b, length):
    return a + size <= b or b + length <= a


class Timer:
    """One linked timer and the explicit external row entries it may invoke.

    The owner keeps the disjoint ctypes allocations live and large enough.
    Mapping checks do not certify allocation sizes or prevent concurrent writes.
    """

    def __init__(
        self, path: Path, sha256: str, external: dict[str, Image] | None = None
    ):
        self.image = Image(path, sha256, SYMBOLS)
        self.lib = self.image.lib
        self.external = dict(external or {})
        self._sha = sha256
        self._other_sha = {
            name: image._data["sha256"] for name, image in self.external.items()
        }
        self._evidence = self.evidence()
        _check_calls(self.image.path, _edges(self._evidence["image"]["symbols"]))
        self._timer = getattr(self.lib, MEASURE)
        self._timer.argtypes = [ct.c_void_p] * 3 + [
            ct.c_size_t,
            ct.c_size_t,
            ct.POINTER(_Batch),
        ]
        self._timer.restype = ct.c_uint64
        self.lib.inputs.argtypes = [
            ct.c_void_p,
            ct.c_void_p,
            ct.c_size_t,
            ct.c_uint,
            ct.c_uint,
        ]
        self.lib.inputs.restype = None

    def evidence(self) -> Record:
        local = self.image.evidence()
        evidence = {
            "image": local,
            "external": {name: img.evidence() for name, img in self.external.items()},
            **_edges(local["symbols"]),
        }
        check_evidence(evidence, self._sha, self._other_sha)
        return evidence

    def _arm(self, name: str) -> Image:
        _require(name in ARMS or name in self.external, "unknown row implementation")
        return self.external.get(name, self.image)

    def copies(self, name: str) -> tuple[str, str]:
        return self.image.copy_id(), self._arm(name).copy_id()

    def _invoke(
        self, name: str, src: int, dst: int, n: int, reps: int
    ) -> tuple[int, _Batch, list[_Map]]:
        image = self._arm(name)
        _require(
            _natural(n) and 0 < 4 * n < 2**64 and _natural(reps) and reps > 0,
            "invalid row extent",
        )
        _require(src % 4 == dst % 2 == 0 and src % 64 == 2 * dst % 64, "row alignment")
        batch = _Batch()
        ct.memset(ct.addressof(batch), 0xA5, ct.sizeof(batch))
        maps = _maps()
        buffers = [(src, 4 * n), (dst, 2 * n), (ct.addressof(batch), ct.sizeof(batch))]
        for i, (p, size) in enumerate(buffers):
            mapping = _mapping(maps, p, size)
            _require(
                mapping.perms == "rw-p" and not mapping.inode and not mapping.stack,
                "private row storage required",
            )
            _require(
                all(_disjoint(p, size, q, length) for q, length in buffers[:i]),
                "overlapping row buffers",
            )
        elapsed = self._timer(image.address(name), src, dst, n, reps, ct.byref(batch))
        return elapsed, batch, maps

    def _receipt(
        self,
        name: str,
        src: int,
        dst: int,
        n: int,
        reps: int,
        elapsed: int,
        batch: _Batch,
        maps: list[_Map],
        *,
        source_tag: str,
    ) -> Receipt:
        image = self._arm(name)
        _require(batch.status == 0, "dispatcher operand or return check failed")
        _require(batch.target == image.address(name), "different selected row target")
        _require(
            (batch.source, batch.dest, batch.n) == (src, dst, n),
            "different row arguments",
        )
        _require(
            batch.requested == batch.completed == reps and batch.remaining == 0,
            "incomplete row batch",
        )
        _require(
            batch.slot % 16 == 8
            and _disjoint(batch.slot, 8, src, 4 * n)
            and _disjoint(batch.slot, 8, dst, 2 * n)
            and _disjoint(batch.slot, 8, ct.addressof(batch), ct.sizeof(batch)),
            "invalid row return slot",
        )
        stack = _mapping(maps, batch.slot, 8)
        _require(
            stack.perms == "rw-p" and not stack.inode and stack.stack,
            "return slot outside stack",
        )
        pc = batch.pc - self.image._base
        _require(pc == self._evidence["return_pc"], "different row return PC")
        # Sticky exception flags are outside the modeled control register.
        before, after = batch.before & ~63, batch.after & ~63
        _require(before == after == 0x1F80, "unexpected MXCSR controls")
        # Read through the returned pointer only after checking it against the
        # caller's live view. The independent workload generator supplies the
        # expected words. Both this sample and the full hashes are untimed.
        words = (
            ct.string_at(batch.source + 4 * min(i, n - 1), 4) for i in (0, 1, 4032)
        )
        observed = "".join(f"{int.from_bytes(w, 'little'):08x}" for w in words)
        receipt: Receipt = {
            "name": name,
            "image": image._data["sha256"],
            "target": batch.target - image._base,
            "n": batch.n,
            "requested": batch.requested,
            "completed": batch.completed,
            "remaining": batch.remaining,
            "src_mod64": batch.source % 64,
            "dst_mod64": batch.dest % 64,
            "source_tag": observed,
            "slot_mod16": batch.slot % 16,
            "return_pc": pc,
            "mxcsr_before": before,
            "mxcsr_after": after,
            "elapsed_ns": elapsed,
        }
        check_receipt(
            receipt,
            self._evidence,
            name,
            n,
            reps,
            elapsed,
            dst % 64 // 2,
            source_tag=source_tag,
        )
        return receipt

    def measure(
        self,
        name: str,
        src: ct.c_void_p | int,
        dst: ct.c_void_p | int,
        n: int,
        reps: int,
        *,
        source_tag: str,
    ) -> tuple[int, Receipt]:
        """Return time from the same invocation as the verified receipt."""
        args = name, _ptr(src), _ptr(dst), n, reps
        observation = self._invoke(*args)
        receipt = self._receipt(*args, *observation, source_tag=source_tag)
        return observation[0], receipt

    def selftest(self, peer: "Timer | None" = None) -> list[str]:
        """Distinguish the wrong path and wrong count even with exact output.

        Corrupt only copies of evidence and receipts for unsafe faults. The
        alternative executions use valid inputs and valid row entries.
        """
        passed = []

        def reject(label, reason, attempt):
            try:
                attempt()
            except ValueError as error:
                if str(error) != reason:
                    raise
                passed.append(label)
            else:
                raise ValueError(f"{label} escaped the dispatch check")

        def flip(label, symbol, at, reason):
            evidence = deepcopy(self._evidence)
            item = evidence["image"]["symbols"][symbol]
            code = bytearray.fromhex(item["bytes"])
            code[at] ^= 1
            item.update(bytes=code.hex(), sha256=_digest(bytes(code)))
            reject(
                label,
                reason,
                lambda: check_evidence(evidence, self._sha, self._other_sha),
            )

        flip("row-byte", ROW, 7, "different BF16 row bytes")
        # Change the lift immediate in .Lretry, past the shared short-row path.
        flip("masked-byte", MASKED, 0x141, "different BF16 masked bytes")
        displacement = (
            self._evidence["timer_call"]
            - self._evidence["image"]["symbols"][MEASURE]["vaddr"]
            + 1
        )
        flip(
            "timer-edge",
            MEASURE,
            displacement,
            "timer does not call the checked dispatcher",
        )

        words = [
            0x10000,
            0xFF810001,
            0x80000000,
            0x3F808000,
            0x3F818000,
            0x7F7FFFFF,
            0x7F800000,
            0xFF800000,
        ] * 8 + [0x80010000]
        n = len(words)
        tag = f"{words[0]:08x}{words[1]:08x}{words[-1]:08x}"
        source, dest = (
            ct.create_string_buffer(4 * n + 63),
            ct.create_string_buffer(2 * n + 63),
        )
        src, dst = ((ct.addressof(buf) + 63) & -64 for buf in (source, dest))
        data = b"".join(w.to_bytes(4, "little") for w in words)
        ct.memmove(src, data, len(data))
        expected = bytearray()
        for word in words:
            hi, lo = divmod(word, 65536)
            if word & 0x7FFFFFFF > 0x7F800000:
                hi |= 64
            elif lo > 32768 or (lo == 32768 and hi & 1):
                hi += 1
            expected += hi.to_bytes(2, "little")

        def run(name, reps):
            ct.memset(dst, 0xA5, 2 * n)
            observation = self._invoke(name, src, dst, n, reps)
            self._receipt(name, src, dst, n, reps, *observation, source_tag=tag)
            _require(
                ct.string_at(src, 4 * n) == data
                and ct.string_at(dst, 2 * n) == expected,
                "control row output",
            )
            return observation

        def claim(observation, name=ROW):
            self._receipt(name, src, dst, n, 3, *observation, source_tag=tag)

        original = run(ROW, 3)
        elapsed, clean, maps = original
        wrong = run("packed_integer", 3)
        masked = run(MASKED, 3)
        target = "different selected row target"
        reject("alternate-exact", target, lambda: claim(wrong))
        reject("row-as-masked", target, lambda: claim(original, MASKED))
        reject("masked-as-row", target, lambda: claim(masked))
        short = run(ROW, 2)
        reject("short-batch", "incomplete row batch", lambda: claim(short))

        def corrupt(label, field, value, reason):
            altered = _Batch.from_buffer_copy(clean)
            setattr(altered, field, value)
            reject(label, reason, lambda: claim((elapsed, altered, maps)))

        corrupt("length", "n", n - 1, "different row arguments")
        corrupt("return-slot", "slot", dst + 8, "invalid row return slot")
        corrupt("return-pc", "pc", clean.pc + 1, "different row return PC")
        corrupt("mxcsr", "after", clean.after ^ 0x8000, "unexpected MXCSR controls")
        _require(passed == list(CONTROLS), "missing dispatch control")
        if peer is not None:
            _require(
                peer._evidence == self._evidence
                and peer.image.copy_id() != self.image.copy_id(),
                "expected a different copy of this link",
            )
            ct.memset(dst, 0xA5, 2 * n)
            observed = peer._invoke(MASKED, src, dst, n, 3)
            peer._receipt(MASKED, src, dst, n, 3, *observed, source_tag=tag)
            _require(ct.string_at(dst, 2 * n) == expected, "peer output")
            reject("foreign-copy", target, lambda: claim(observed, MASKED))
        return passed
