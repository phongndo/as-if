"""Identify the extension Python will actually call. Linux and CPython only."""

import ctypes as ct
import json
import os
import platform
import sys
from contextlib import ExitStack, contextmanager
from importlib import import_module
from importlib.metadata import version
from pathlib import Path
from types import BuiltinFunctionType

import row_dispatch as elf
from fresh import fresh_libraries, load_module
from record import require, unique_fields
from trial import digest

from scipy_ndimage import plan
from scipy_ndimage.helper_image import inspect_helper
from scipy_ndimage.linked_build import ROOT, WHEEL, module_paths
from scipy_ndimage.scenes import SEEDS


def filters():
    return import_module("scipy.ndimage._filters")


def software():
    require(
        platform.python_implementation() == "CPython"
        and platform.python_version() == "3.14.6"
        and all(
            os.environ.get(k) == "1"
            for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS")
        ),
        "linked Python environment",
    )
    paths = {}
    for name in (
        "scipy.ndimage._filters",
        "scipy.ndimage._ni_support",
        "scipy.ndimage._measurements",
        "scipy.ndimage._ni_label",
        "skimage.metrics._structural_similarity",
        "numpy._core._multiarray_umath",
    ):
        path = import_module(name).__file__
        require(path, f"no source or binary for {name}")
        paths[name] = digest(Path(str(path)).read_bytes())
    return {
        "version": platform.python_version(),
        "executable": digest(Path(sys.executable).read_bytes()),
        "packages": {k: version(k) for k in plan.PACKAGES},
        "modules": paths,
    }


def build_record(root=ROOT):
    data = json.loads(
        (root / "build.json").read_bytes(), object_pairs_hook=unique_fields
    )
    plan.verify_build(data)
    for name, path in module_paths(root).items():
        require(digest(path.read_bytes()) == data["images"][name], "changed extension")
    for filename, sha in data["patches"].items():
        require(digest((root / filename).read_bytes()) == sha, "changed patch")
    for obj, d in data["objects"].items():
        require(
            digest((root / f"obj-{obj}.o").read_bytes()) == d["object"],
            "changed object",
        )
    require(
        digest((root / "pad.o").read_bytes()) == data["pad"], "changed link padding"
    )
    path = filters()._nd_image.__file__
    require(path and digest(Path(path).read_bytes()) == WHEEL, "wrong installed wheel")
    return data


def builtin(fn):
    """Address of the method behind the Python object, independent of dlsym."""
    require(isinstance(fn, BuiltinFunctionType), "expected a built-in extension method")
    get = ct.pythonapi.PyCFunction_GetFunction
    get.restype = ct.c_void_p
    get.argtypes = (ct.py_object,)
    return get(fn)


def entries(path, lib, module, symbols):
    """Check the actual bound functions, even for the stripped release wheel."""
    raw = path.read_bytes()
    stat = path.stat()
    base = elf._bias(lib)
    ptrs = (
        ct.cast(lib.PyInit__nd_image, ct.c_void_p).value,
        builtin(module.uniform_filter1d),
        builtin(module.min_or_max_filter1d),
    )
    result = {}
    maps = elf._maps()
    with open("/proc/self/mem", "rb", buffering=0) as mem:
        for name, pc in zip(plan.ENTRIES, ptrs, strict=True):
            if type(pc) is not int or pc <= 0 or base <= 0:
                raise ValueError("invalid native method address")
            # The wheel is stripped. Bind the first instruction bytes and
            # entire DSO there, the full named ranges in all local builds.
            va, size = symbols.get(name, (pc - base, 8))
            require(pc == base + va and va > 0 and size > 0, "foreign Python method")
            m = elf._mapping(maps, pc, size)
            elf._backing(m, stat)
            off = m.offset + pc - m.start
            require(m.perms == "r-xp" and 0 < off <= len(raw) - size, "method mapping")
            loaded = os.pread(mem.fileno(), size, pc)
            require(loaded == raw[off : off + size], "mapped Python method bytes")
            result[name] = [va, off, size, digest(loaded)]
    return result


class Binding:
    """One Python module and loader handle for one verified staged copy."""

    def __init__(self, path, name, build):
        self.path = path.resolve(strict=True)
        self.name = plan.original(name)
        self.sha = build["images"][self.name]
        self.symbols = build["symbols"].get(self.name, {})
        require(digest(self.path.read_bytes()) == self.sha, "staged image mismatch")
        self.module = load_module("scipy.ndimage._nd_image", self.path, extension=True)
        self.lib = ct.CDLL(str(self.path))
        self.functions = (self.module.uniform_filter1d, self.module.min_or_max_filter1d)
        self.checked = self.name.startswith("checked-")

    def verify(self, data, *, prepare=False):
        require(
            Path(str(self.module.__file__)).resolve() == self.path
            and digest(self.path.read_bytes()) == self.sha,
            "changed staged extension",
        )
        actual = entries(self.path, self.lib, self.module, self.symbols)
        if prepare:
            data["entries"].setdefault(self.name, actual)
        require(actual == data["entries"][self.name], "changed Python methods")
        if self.checked:
            record = inspect_helper(self.path, self.lib)
            if prepare:
                data["helpers"].setdefault(self.name, record)
            require(record == data["helpers"][self.name], "changed linked helper")
        return self.copy_id()

    def copy_id(self):
        s = self.path.stat()
        return digest(f"{s.st_dev}:{s.st_ino}:{s.st_ctime_ns}".encode())

    def select(self):
        filters()._nd_image = self.module
        self.check()

    def check(self):
        m = filters()._nd_image
        require(
            m is self.module
            and m.uniform_filter1d is self.functions[0]
            and m.min_or_max_filter1d is self.functions[1],
            "wrong active module",
        )


@contextmanager
def staged(names, build, root=ROOT):
    """Use a separate staging set for the byte-identical placebo arm."""
    old = filters()._nd_image
    try:
        with ExitStack() as stack:
            links = {}
            for placebo in (False, True):
                sources = {
                    k: module_paths(root)[plan.original(k)]
                    for k in names
                    if k.startswith("repeat-") == placebo
                }
                if not sources:
                    continue
                copies = stack.enter_context(fresh_libraries(sources.values(), SEEDS))
                for k, path in sources.items():
                    for seed in SEEDS:
                        links[f"{k}-s{seed}"] = Binding(
                            copies.path(path, seed), k, build
                        )
            yield links
    finally:
        filters()._nd_image = old


def verify(links, data, *, prepare=False):
    ids = {k: b.verify(data, prepare=prepare) for k, b in links.items()}
    require(len(set(ids.values())) == len(links), "reused staged file")
    return ids
