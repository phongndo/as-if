"""A same-base SciPy counterexample outside the distinct-destination model.

Run in the linked study's environment with PYTHONPATH=benchmarks, both
thread counts set to one and the original build/ndimage-linked images.
Linux x86-64, 4 KiB pages. This checks observed behavior of those images.
It assumes no public guarantee about outputs with repeated storage.
"""

import ctypes as ct
import mmap
import multiprocessing as mp
import platform
import struct
import sys
from fractions import Fraction
from importlib import import_module
from tempfile import TemporaryFile

from record import require

PAGE = 4096
ROWS = 32
COLUMN = 10


def expected(twice: bool) -> bytes:
    """Exact impulse response, including rounding between the two visits.

    Each rolling sum here is an exact multiple of 1 or binary32(1/5) by
    an integer in [0,5]. Only division and output conversion need rounding.
    """

    def average(value: Fraction) -> Fraction:
        # All nonzero quotients lie in one of these three binades.
        q = value / 5
        e = next(e for e in (-3, -4, -5) if q >= Fraction(2) ** e)
        wide = round(q * (1 << (52 - e)))
        return Fraction(round(Fraction(wide, 1 << 29)), 1 << (23 - e))

    one = average(Fraction(1))
    row = bytearray(PAGE)
    for j in range(-4, 5):
        value = average((5 - abs(j)) * one) if twice else one * (abs(j) <= 2)
        struct.pack_into("=f", row, 4 * (COLUMN + j), float(value))
    return bytes(row) + bytes(PAGE * (ROWS - 2)) + bytes(row)


def _repeat_last(mapping: mmap.mmap, fd: int) -> None:
    """Replace only the final page of this child's fresh shared mapping."""
    require(
        mp.parent_process() is not None
        and sys.platform == "linux"
        and platform.machine() == "x86_64"
        and ct.sizeof(ct.c_void_p) == 8
        and mmap.PAGESIZE == PAGE
        and len(mapping) == PAGE * ROWS,
        "requires isolated child and Linux x86-64 page layout",
    )
    base = ct.addressof(ct.c_char.from_buffer(mapping))
    require(base > 0 and base % PAGE == 0, "unaligned mapping")
    last = base + len(mapping) - PAGE
    remap = ct.CDLL(None, use_errno=True).mmap
    remap.argtypes = (ct.c_void_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_long)
    remap.restype = ct.c_void_p
    fixed = 0x10  # Linux x86-64 MAP_FIXED
    prot = mmap.PROT_READ | mmap.PROT_WRITE
    if remap(last, PAGE, prot, mmap.MAP_SHARED | fixed, fd, 0) != last:
        raise OSError(ct.get_errno(), "mapping final row to page zero")


def probe(fn, *, repeated: bool) -> bytes:
    """Call from a spawned child with a selected uniform_filter1d. Return all words."""
    np = import_module("numpy")
    with TemporaryFile() as file:
        file.truncate(ROWS * PAGE)
        with mmap.mmap(file.fileno(), ROWS * PAGE, flags=mmap.MAP_SHARED) as mapping:
            if repeated:
                _repeat_last(mapping, file.fileno())
            image = np.ndarray((ROWS, PAGE // 4), np.float32, mapping)
            # Establish actual sharing with a write in each direction.
            image[0, COLUMN] = 1
            require(image[-1, COLUMN] == int(repeated), "first to last")
            image[-1, COLUMN] = 2
            require(image[0, COLUMN] == 1 + int(repeated), "last to first")
            image[-1, COLUMN] = 1
            result = fn(image, 5, axis=1, mode="reflect", output=image)
            require(result is image, "lost in-place output")
            raw = image.tobytes()
            del image, result
            return raw


def _run():
    from ndimage_linked import artifacts
    from ndimage_linked_evidence import IDENTITY
    from paired_evidence import checksum
    from study_series import read_identity

    from scipy_ndimage import bindings, plan
    from scipy_ndimage.linked_build import module_paths
    from scipy_ndimage.visits import Trace, Visit

    data = plan.fixture()
    build = bindings.build_record()
    require(
        build == data["build"]
        and bindings.software() == data["python"]
        and checksum(artifacts()) == read_identity(IDENTITY)["artifacts"],
        "linked study identity",
    )
    fn = import_module("scipy.ndimage").uniform_filter1d
    once, twice = expected(False), expected(True)
    changed = sum(
        a != b
        for a, b in zip(
            memoryview(once).cast("I"), memoryview(twice).cast("I"), strict=True
        )
    )
    require(changed == 16, "expected eight differences per impulse row")
    # Stock reads 32000 // (1024 + 4) = 31 rows before committing,
    # so the last row reads the first row's already-filtered pixels.
    # The checked specialization admits same-base arrays and reads all 32.
    visit = Visit(1, 1024, 5, 32, 32, 0, 32, 1, 32, 1)
    stock = {"wheel", "clang-main", "clang-reverse", "gcc-main", "gcc-reverse"}
    paths = module_paths()
    for name, path in paths.items():
        link = bindings.Binding(path, name, build)
        identity = link.verify(data)
        link.select()
        trace = Trace(link.lib, (visit,)) if link.checked else None
        for repeated in (False, True):
            if trace:
                trace.reset()
            actual = probe(fn, repeated=repeated)
            link.check()
            if trace:
                trace.finish(1)
            want = twice if repeated and name in stock else once
            require(actual == want, f"{name} unexpected words for {repeated=}")
        require(link.verify(data) == identity, f"{name} changed binding")
    print(
        f"Uniform in-place unique pages={len(paths)} once, repeated page={len(stock)} twice, "
        f"{len(paths) - len(stock)} once, differing logical words={changed}"
    )


if __name__ == "__main__":
    process = mp.get_context("spawn").Process(target=_run)
    process.start()
    process.join()
    require(process.exitcode == 0, "repeated-page experiment failed")
