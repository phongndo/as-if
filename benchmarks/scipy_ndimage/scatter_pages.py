"""Probe vertical SciPy write order with one duplicated destination page.

Run with PYTHONPATH=benchmarks in the linked study's environment. Inputs
are disjoint from outputs. Each column is a small, exactly preserved
integer label. Two physical writes can disagree even if every computed
line is correct. SciPy need not guarantee a result for repeated storage.
"""

import ctypes as ct
import mmap
import multiprocessing as mp
import platform
import struct
import sys
from importlib import import_module
from tempfile import TemporaryFile
from typing import NamedTuple

from record import require

P = 1024  # binary32 words per Linux x86-64 page


class Case(NamedTuple):
    height: int
    width: int
    gap: int
    row: int

    @property
    def capacity(self):
        return min(self.width, 32000 // (self.height + 4))

    @property
    def offset(self):
        # Row zero, column gap aliases row d, column zero.
        return self.row * self.width - self.gap


CASES = (
    Case(32, 1025, 1, 1),
    Case(32, 1028, 4, 1),
    Case(32, 1537, 2, 2),  # gcd is one, but no gap of one at this height
    Case(128, 1280, 256, 1),  # capacity 242 limits every strip
)


def labels(case: Case) -> bytes:
    """Column j has label j+1. Its five-term sum and division are exact."""
    return struct.pack(f"={case.width}f", *range(1, case.width + 1)) * case.height


def expected(case: Case, strip: int = 1, *, clip: bool = True) -> bytes:
    """Rank the two writes to each shared word. Width one is stock order."""
    cap = case.capacity if clip else case.width

    def rank(i):
        row, col = divmod(i, case.width)
        visit, local = divmod(col, cap)
        return visit, local // strip, row, col

    words = memoryview(bytearray(labels(case))).cast("I")
    for i in range(P):
        j = i + case.offset
        words[i] = words[j] = words[max(i, j, key=rank)]
    return words.tobytes()


def _repeat(mapping: mmap.mmap, fd: int, offset: int) -> None:
    """Replace one page inside this child's own fresh mapping with page zero."""
    require(
        mp.parent_process() is not None
        and sys.platform == "linux"
        and platform.machine() == "x86_64"
        and ct.sizeof(ct.c_void_p) == 8
        and mmap.PAGESIZE == 4 * P
        and offset % P == 0
        and 0 < 4 * offset <= len(mapping) - mmap.PAGESIZE,
        "requires child process, Linux x86-64 and a full interior page",
    )
    start = ct.addressof(ct.c_char.from_buffer(mapping))
    require(start > 0 and start % mmap.PAGESIZE == 0, "unaligned mapping")
    remap = ct.CDLL(None, use_errno=True).mmap
    remap.argtypes = (ct.c_void_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_long)
    remap.restype = ct.c_void_p
    target = start + 4 * offset
    flags = mmap.MAP_SHARED | 0x10  # MAP_FIXED on Linux x86-64
    prot = mmap.PROT_READ | mmap.PROT_WRITE
    if remap(target, mmap.PAGESIZE, prot, flags, fd, 0) != target:
        raise OSError(ct.get_errno(), "mapping destination page")


def probe(fn, case: Case, *, repeated: bool) -> bytes:
    """Call a selected uniform_filter1d in a spawned child. Return every word."""
    np = import_module("numpy")
    shape = (case.height, case.width)
    raw = labels(case)
    source = np.frombuffer(raw, np.float32).reshape(shape).copy()
    with TemporaryFile() as file:
        file.truncate(len(raw))
        with mmap.mmap(file.fileno(), len(raw), flags=mmap.MAP_SHARED) as mapping:
            if repeated:
                _repeat(mapping, file.fileno(), case.offset)
            out = np.ndarray(shape, np.float32, mapping)
            out[0, case.gap] = -1
            require(out[case.row, 0] == -int(repeated), "wrong page sharing")
            result = fn(source, 5, axis=0, mode="reflect", output=out)
            require(result is out and source.tobytes() == raw, "array contract")
            actual = out.tobytes()
            del result, out
            return actual


def check(fn, cases=CASES):
    """Require stock behavior in the real caller, including the sharp witness."""
    for c in cases:
        for repeated in (False, True):
            got = probe(fn, c, repeated=repeated)
            want = expected(c) if repeated else labels(c)
            actual, reference = (memoryview(b).cast("I")[c.gap] for b in (got, want))
            require(
                actual == reference,
                f"{c} {repeated=} scatter at (0,{c.gap}) got {actual:08x} expected {reference:08x}",
            )
            require(got == want, f"{c} {repeated=} other scatter words")


def _control(c: Case, *, clip: bool = True) -> int:
    """Replay physical writes independently of the rank comparison in expected."""
    gap, row = min((1 + (d * c.width - 1) % P, d) for d in range(1, c.height))
    require((gap, row) == (c.gap, c.row), "incorrect first gap")
    stock = expected(c)

    def replay(strip):
        def scatter(source, size, *, axis, mode, output):
            cap = c.capacity if clip else c.width
            for start in range(0, c.width, cap):
                end = min(start + cap, c.width)
                for col in range(start, end, strip):
                    s = slice(col, min(col + strip, end))
                    for r in range(c.height):
                        output[r, s] = source[r, s]
            return output

        got = probe(scatter, c, repeated=True)
        require(got == expected(c, strip, clip=clip), "wrong last writer")
        return got

    require(replay(gap) == stock, "inverted at the safe gap")
    trial = replay(gap + 1)
    if clip and c.capacity <= gap:
        require(trial == stock, "inverted across clipped visits")
        return 0
    require(
        struct.unpack_from("=f", stock, 4 * gap) == (gap + 1,)
        and struct.unpack_from("=f", trial, 4 * gap) == (1,),
        "missing reversal at the first unsafe strip",
    )
    # Count only page zero. Its two virtual views show the same changes.
    before, after = (memoryview(raw).cast("I")[:P] for raw in (stock, trial))
    return sum(a != b for a, b in zip(before, after, strict=True))


def _run():
    from ndimage_linked import artifacts
    from ndimage_linked_evidence import IDENTITY
    from paired_evidence import checksum
    from study_series import read_identity

    from scipy_ndimage import bindings, plan
    from scipy_ndimage.linked_build import module_paths

    data = plan.fixture()
    build = bindings.build_record()
    require(
        build == data["build"]
        and bindings.software() == data["python"]
        and checksum(artifacts()) == read_identity(IDENTITY)["artifacts"],
        "linked study identity",
    )
    clipped = tuple(_control(c) for c in CASES)
    # Even a strip of 257 fits only 242 columns in the last shape's
    # first visit. Deliberately ignore that cut for a separate control.
    crossing = _control(CASES[-1], clip=False)
    require(clipped == (512, 204, 341, 0) and crossing == 3, "changed shared words")
    fn = import_module("scipy.ndimage").uniform_filter1d
    paths = module_paths()
    stock = ("wheel", "clang-main", "clang-reverse", "gcc-main", "gcc-reverse")
    for name in stock:
        link = bindings.Binding(paths[name], name, build)
        identity = link.verify(data)
        link.select()
        check(fn)
        link.check()
        require(link.verify(data) == identity, f"{name} changed binding")
    print(
        f"Vertical scatter stock={len(stock)} shapes={len(CASES)} calls={2 * len(stock) * len(CASES)} "
        f"changed physical words clipped={clipped} crossing={crossing}"
    )


if __name__ == "__main__":
    process = mp.get_context("spawn").Process(target=_run)
    process.start()
    process.join()
    require(process.exitcode == 0, "vertical scatter experiment failed")
