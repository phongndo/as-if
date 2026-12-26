"""Can the native checks distinguish a good helper with a broken caller?

Build each replacement in isolation, retain the real linked helper, then
run one valid public call. A compile, load or inspection failure never counts
as rejecting the observed result.
"""

import ctypes as ct
import shutil
import subprocess
from importlib import import_module
from pathlib import Path
from tempfile import TemporaryDirectory

from fresh import load_module
from record import require
from trial import digest

from scipy_ndimage import linked_build, visit_controls
from scipy_ndimage.bindings import filters
from scipy_ndimage.helper_image import inspect_helper
from scipy_ndimage.scenes import Scene
from scipy_ndimage.uniform_patch import replace
from scipy_ndimage.visits import Trace, predict

CHANGES = {
    "short": (
        "ni_filters",
        "if (grouped) {",
        # Avoid specializing the helper on a known lower bound for lines.
        # Read the planned count so the helper body itself stays unchanged.
        "if (grouped && _trace.expected[_trace.index].completed) {",
    ),
    "alias": ("ni_filters", "!PyArray_CHKFLAGS(output, NPY_ARRAY_OWNDATA) ||", ""),
    "reflect": ("ni_support", "= data[i * lanes + k];", "= data[(i+1) * lanes + k];"),
    "slice": ("ni_support", " + j % inner);", " + (store ? j : j+1) % inner);"),
}


def build(root, directory, change):
    unit, old, new = CHANGES[change]
    wrapper = shutil.which("clang")
    if wrapper is None:
        raise ValueError("expected flake Clang")
    commands = dict(
        linked_build.commands(*linked_build.compiler(Path(wrapper)), root, "checked")
    )
    source = directory / f"{unit}.c"
    text = Path(commands[unit][-1]).read_text()
    source.write_text(replace(text, old, new))
    obj = source.with_suffix(".o")
    subprocess.run([*commands[unit][:-1], source, "-o", obj], check=True)
    objects = [
        obj if unit == k else root / f"obj-checked/{k}.o" for k in linked_build.ORDER
    ]
    path = directory / f"{change}.so"
    subprocess.run(
        [
            wrapper,
            "-shared",
            *objects,
            "-lm",
            "-Wl,-Bsymbolic-functions,-z,now,-z,relro",
            "-Wl,-T," + str(linked_build.HERE / "uniform.ld"),
            "-o",
            path,
        ],
        check=True,
    )
    return path, digest(source.read_bytes())


def exercise(name, lib):
    np = import_module("numpy")
    fn = import_module("scipy.ndimage").uniform_filter1d
    if name == "short":
        trace = Trace(lib, predict(Scene((15, 100), (1,), 5, 1, "line")))
        trace.reset()
        try:
            fn(np.zeros((15, 100), dtype=np.float32), 5)
        except RuntimeError as exc:
            if str(exc) == "invalid uniform helper call":
                visit_controls.reject(lambda: trace.finish(1), "native visit mismatch")
                return "missing short helper call"
            raise
        raise ValueError("unobserved short visit")
    if name == "alias":
        trace = Trace(lib, predict(Scene((16, 2000), (1,), 5, 1, "line")))
        trace.reset()
        visit_controls.reject(
            lambda: visit_controls.alias(np, fn, True),
            "changed overlap iteration order",
        )
        trace.finish(1)
        return "changed overlap iteration order"

    x = np.arange(3 * 5 * 7, dtype=np.float32).reshape(3, 5, 7)
    trace = Trace(lib, predict(Scene(x.shape, (1,), 3, 1, "line")))
    trace.reset()
    got = fn(x, 3, axis=1, mode="reflect")
    trace.finish(1)
    padded = np.pad(x, ((0, 0), (1, 1), (0, 0)), mode="symmetric")
    want = sum(padded[:, i : i + 5, :] for i in range(3)) / 3
    mismatches = int(np.count_nonzero(want != got))
    require(mismatches > 0, f"wrong {name} copy survived")
    return f"{mismatches} changed elements"


def check(root, helper_sha):
    records = {}
    old = filters()._nd_image
    try:
        for name in CHANGES:
            with TemporaryDirectory(dir=root) as tmp:
                path, source = build(root, Path(tmp), name)
                module = load_module("scipy.ndimage._nd_image", path, extension=True)
                lib = ct.CDLL(str(path.resolve()))
                record = inspect_helper(path, lib)
                require(
                    record["ranges"]["_uniform_filter_groups"]["sha256"] == helper_sha,
                    "mutant helper changed",
                )
                filters()._nd_image = module
                records[name] = {"source": source, "effect": exercise(name, lib)}
    finally:
        filters()._nd_image = old
    return records
