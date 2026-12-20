"""Exercise compiled filters at protected boundaries and check code generation."""

import ctypes as ct
import math
import mmap
import re
import struct
from contextlib import ExitStack, contextmanager
from pathlib import Path

from quotient import (
    BUILDS,
    DELTAS,
    LITERALS,
    PASSES,
    Buffer,
    api,
    function,
    threshold,
    words,
)


def disassembly():
    def functions(name):
        dis = Path(f"build/quotient-{name}.o.dis").read_text()
        return re.findall(
            r"^\w+ <(\w+)>:\n(.*?)(?=^\w+ <|\Z)", dis, re.MULTILINE | re.DOTALL
        )

    for name in PASSES:
        bodies = functions(name)
        expected = {
            f"{name}_filter{w}_{key}"
            for w in (32, 64)
            for key in LITERALS
            if w == 32 or key not in ("ext", "rpn", "dext")
        }
        if {fn for fn, _ in bodies} != expected or len(bodies) != len(expected):
            raise ValueError(f"{name}: wrong set of loops")
        for fn, body in bodies:
            match = re.fullmatch(name + r"_filter(32|64)_(\w+)", fn)
            if not match:
                raise ValueError(fn)
            width, key = match[1], match[2]
            arithmetic = key in ("decimal3", "ext", "rpn")
            delta = key in DELTAS
            expected_div = (
                name == "stock"
                or (name == "fused" and not delta)
                or (name == "wide" and width == "64" and arithmetic)
            )
            expected_fma = (name in ("mixed", "split") and arithmetic) or (
                name == "fused" and delta
            )
            if (
                ("vdiv" in body) != expected_div
                or ("vfm" in body or "vfnm" in body) != expected_fma
                or "callq" in body
                or (expected_div and not re.search(r"\bvdivp[sd]\b", body))
                or (name == "fused" and delta and re.search(r"\bvsub[ps][sd]\b", body))
            ):
                raise ValueError(f"{fn}: inspect generated code")
        dis = "\n".join(body for _, body in bodies)
        print(
            f"{name}: {len(bodies)} loops, {dis.count('vdiv')} divisions, "
            f"{dis.count('vfm') + dis.count('vfnm')} fused instructions"
        )
    for obj, common, single in (
        ("runtime", ("stock", "split", "mixed", "checked"), ("wide", "floor")),
        ("simd", ("simd", "group"), ("floored",)),
    ):
        bodies = functions(obj)
        expected = {
            f"{name}_row{w}"
            for w in (32, 64)
            for name in (common + single if w == 32 else common)
        }
        if {fn for fn, _ in bodies} != expected or len(bodies) != len(expected):
            raise ValueError(f"{obj}: wrong set of runtime loops")
        for fn, body in bodies:
            name, width = fn.split("_row")
            suffix = "ps" if width == "32" else "pd"
            fma = re.search(r"\bvf(?:n?madd|n?msub)\d+" + suffix + r"\b", body)
            if (
                "vdiv" + suffix not in body
                or "callq" in body
                or bool(fma) != (name in ("split", "mixed", "checked", "group"))
            ):
                raise ValueError(f"{fn}: missing vector divide, unexpected FMA or call")
            if obj == "simd" and not (
                "{%k" in body and "%zmm" in body and "vmovdqu8" in body
            ):
                raise ValueError(f"{fn}: inspect mask and tail")


LIBC = ct.CDLL(None, use_errno=True)
LIBC.mprotect.argtypes = (ct.c_void_p, ct.c_size_t, ct.c_int)
LIBC.mprotect.restype = ct.c_int
PAGE = mmap.PAGESIZE


def protect(ptr, mode):
    if LIBC.mprotect(ptr, PAGE, mode) != 0:
        raise OSError(ct.get_errno(), "mprotect")


@contextmanager
def guarded(size, tail):
    if size < 0 or size > PAGE:
        raise ValueError("too large for guard test")
    with mmap.mmap(-1, 3 * PAGE, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS) as buf:
        start = ct.addressof(ct.c_char.from_buffer(buf))
        protect(start, 0)
        protect(start + 2 * PAGE, 0)
        yield start + PAGE, start + PAGE + (PAGE - size if tail else 0)


def test(lib, w, n, tail, key, t, methods, seed, kind=2):
    size = w // 8 * n
    bits, cut = words(w, t)
    wanted = Buffer(n)
    with ExitStack() as stack:
        px, x = stack.enter_context(guarded(size, tail))
        py, y = stack.enter_context(guarded(size, tail))
        pd, dest = stack.enter_context(guarded(n, tail))
        lib.quotient_inputs(
            w, x, y, wanted.ptr, n, bits, cut, seed, kind, key in DELTAS
        )
        protect(px, mmap.PROT_READ)
        protect(py, mmap.PROT_READ)
        expected = (
            b"\xa5" * (dest - pd)
            + bytes(wanted.view)
            + b"\xa5" * (PAGE - n - dest + pd)
        )
        for name in methods:
            ct.memset(pd, 0xA5, PAGE)
            fn = function(lib, w, key, name)
            fn.argtypes = [ct.c_void_p] * 3 + [ct.c_size_t, ct.c_double]
            fn.restype = None
            fn(x, y, dest, n, t)
            if ct.string_at(pd, PAGE) != expected:
                raise ValueError(
                    f"{w} {n} {tail} {key} {t} {name} output or canary changed"
                )
    return len(methods)


def thresholds(w):
    yield from (
        0.0,
        -0.0,
        -math.inf,
        math.inf,
        math.nan,
        -0.3,
        0.3,
        0.7,
        struct.unpack("<d", struct.pack("<Q", 0x7FF0000000000001))[0],
    )
    # Extremes, lower and upper boundaries of the narrow and residual
    # methods, and powers that switch to the exact scaling rule.
    for e in (-1074, -1022, -969, -149, -126, -102, -1, 0, 1, 25, 54, 128, 1023):
        t = 2.0**e
        yield from (math.nextafter(t, 0), t, math.nextafter(t, math.inf))


def check(lib, w):
    methods = ["stock", "split", "mixed", "checked", "simd", "group"]
    if w == 32:
        methods += ["floor", "wide", "floored"]
    total = 0
    for tail in (False, True):
        for n in [*range(66), 127, 128, 129, 257, 511]:
            for key in LITERALS:
                if w == 64 and key in ("ext", "rpn", "dext"):
                    continue
                total += test(lib, w, n, tail, key, threshold(w, key), PASSES, 123 + n)
            for t in (0.5, 0.3, 0.7, 2.0**-1074):
                total += test(lib, w, n, tail, "row", t, methods, 42 + n)
        for i, t in enumerate(thresholds(w)):
            total += test(lib, w, 257, tail, "row", t, methods, 257 + i)
        for e in range(-102 if w == 32 else -969, 25 if w == 32 else 54):
            t = 1.5625 * 2.0**e
            for kind in (2, 4):
                total += test(lib, w, 257, tail, "row", t, methods, 1024 + e, kind)
    return total


if __name__ == "__main__":
    disassembly()
    for path in BUILDS:
        lib = api(ct.CDLL(str(path.resolve())))
        for w in (32, 64):
            print(f"quotient: {path.stem} f{w}: {check(lib, w)} protected calls")
