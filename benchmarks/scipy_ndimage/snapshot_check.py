"""Live functional and native-trace verification for the snapshot filter.

Run in the linked study's Python environment with PYTHONPATH=benchmarks,
OPENBLAS_NUM_THREADS=1 and OMP_NUM_THREADS=1, pointing --dir at a directory
built by scipy_ndimage.snapshot_build (default: build/ndimage-snapshot).

Checks outputs against the pinned SciPy 1.18.1 reference on two-mapping
overlaps, repeated physical pages, vertical scatter witnesses, all 1,977
boundary cases, all 14 benchmark scenes on seed 11, overflow/overshoot
witnesses, and native fast/fallback visit traces including nearest-mode
in-place (32, 1024) across both visits. Records no timings.
"""

import argparse
import json
import multiprocessing as mp
from importlib import import_module
from pathlib import Path

from record import require

from scipy_ndimage import (
    bindings,
    boundaries,
    plan,
    repeated_pages,
    scatter_pages,
    visit_controls,
)
from scipy_ndimage.preflight import compare
from scipy_ndimage.scenes import SCENES, Scene, make
from scipy_ndimage.snapshot_build import ROOT, images
from scipy_ndimage.snapshot_visits import Trace, predict


def _check_traces(np, fn, wheel, filters, name, link):
    img_ref = np.arange(32 * 1024, dtype=np.float32).reshape(32, 1024)

    # 1. Nearest-mode in-place (32, 1024) across both stock visits (same_base=1).
    filters._nd_image = wheel
    want_near = img_ref.copy()
    fn(want_near, 5, axis=1, mode="nearest", output=want_near)

    link.select()
    near_scene = Scene((32, 1024), (1,), 5, 1, "line")
    steps_near = predict(near_scene, fallback=True, inplace=True)
    require(len(steps_near) == 2, f"{name} expected 2 visits, got {steps_near}")
    got_near = img_ref.copy()
    trace = Trace(link.lib, steps_near)
    trace.reset()
    out = fn(got_near, 5, axis=1, mode="nearest", output=got_near)
    require(
        out is got_near and got_near.tobytes() == want_near.tobytes(),
        f"{name} nearest in-place output mismatch",
    )
    require(trace.finish(1) == (2, 0, 32 * 1024, 0, 0), f"{name} nearest counts")

    # Out-of-place nearest (32, 1024) keeps same_base=0 on both visits.
    trace = Trace(link.lib, predict(near_scene, fallback=True, inplace=False))
    trace.reset()
    out_oop = fn(img_ref, 5, axis=1, mode="nearest")
    trace.finish(1)
    require(out_oop.tobytes() == want_near.tobytes(), f"{name} nearest oop mismatch")

    # 2. Fast-path reflect in-place (32, 1024) across both visits (same_base=1).
    filters._nd_image = wheel
    want_ref = img_ref.copy()
    fn(want_ref, 5, axis=1, mode="reflect", output=want_ref)
    link.select()
    got_ref = img_ref.copy()
    trace = Trace(link.lib, predict(near_scene, fallback=False, inplace=True))
    trace.reset()
    fn(got_ref, 5, axis=1, mode="reflect", output=got_ref)
    trace.finish(1)
    require(got_ref.tobytes() == want_ref.tobytes(), f"{name} reflect in-place")

    # 3. Non-finite fallback (NaN) on both axes, in-place and out-of-place.
    for axis in (0, 1):
        for inplace in (False, True):
            sc_nf = Scene((32, 1024), (axis,), 5, 1, "line")
            arr = img_ref.copy()
            arr[0, 0] = np.float32("nan")
            filters._nd_image = wheel
            if inplace:
                want_nf = arr.copy()
                fn(want_nf, 5, axis=axis, mode="reflect", output=want_nf)
            else:
                want_nf = fn(arr, 5, axis=axis, mode="reflect")
            link.select()
            trace = Trace(link.lib, predict(sc_nf, fallback=True, inplace=inplace))
            trace.reset()
            if inplace:
                got_nf = arr.copy()
                fn(got_nf, 5, axis=axis, mode="reflect", output=got_nf)
            else:
                got_nf = fn(arr, 5, axis=axis, mode="reflect")
            trace.finish(1)
            require(
                got_nf.tobytes() == want_nf.tobytes(),
                f"{name} nan fallback axis={axis} inplace={inplace}",
            )

    # 4. Fortran-order fallback.
    arr_f = np.asfortranarray(img_ref)
    trace = Trace(link.lib, predict(near_scene, fallback=True, inplace=False))
    trace.reset()
    fn(arr_f, 5, axis=1, mode="reflect")
    trace.finish(1)

    # 5. All 13 uniform_filter1d benchmark scenes with native visit traces.
    for case, sc in SCENES.items():
        if sc.kind == "minimum":
            continue
        work = make(case, 11)
        trace = Trace(link.lib, predict(sc))
        trace.reset()
        work.call()
        require(trace.finish(1).invalid == 0, f"{name} {case} invalid trace")

    # 6. Overflow [-FLT_MAX, 0, 0, FLT_MAX] (size 3) and overshoot (size 5).
    flt_max = np.float32(3.4028234663852886e38)
    w1 = np.array([[-flt_max, 0.0, 0.0, flt_max]], dtype=np.float32)
    filters._nd_image = wheel
    want_w1 = fn(w1, 3, axis=1, mode="reflect")
    link.select()
    trace = Trace(link.lib, predict(Scene((1, 4), (1,), 3, 1, "line")))
    trace.reset()
    got_w1 = fn(w1, 3, axis=1, mode="reflect")
    trace.finish(1)
    require(got_w1.tobytes() == want_w1.tobytes(), f"{name} size-3 overflow witness")

    row_over = np.array(
        [[0x65300000, 0x65D80000, 0x7F7FFFFF, 0x7F7FFFFF, 0x7F7FFFFF]],
        dtype=np.uint32,
    )
    for sign in (0, 0x80000000):
        w2 = (row_over ^ sign).view(np.float32)
        filters._nd_image = wheel
        want_w2 = fn(w2, 5, axis=1, mode="reflect")
        link.select()
        trace = Trace(link.lib, predict(Scene((1, 5), (1,), 5, 1, "line")))
        trace.reset()
        got_w2 = fn(w2, 5, axis=1, mode="reflect")
        trace.finish(1)
        require(
            got_w2.tobytes() == want_w2.tobytes(),
            f"{name} size-5 overshoot sign={sign:#x}",
        )

    # 7. Negative trace controls: wrong in-place bit and wrong strip must fail.
    for label, bad in (
        ("wrong-inplace", tuple(v._replace(inplace=0) for v in steps_near)),
        ("wrong-strip", tuple(v._replace(strip=1) for v in steps_near)),
    ):
        trace = Trace(link.lib, bad)
        trace.reset()
        got_bad = img_ref.copy()
        fn(got_bad, 5, axis=1, mode="nearest", output=got_bad)
        try:
            trace.finish(1)
        except ValueError as error:
            require("snapshot visit mismatch" in str(error), f"{name} {label} {error}")
        else:
            raise ValueError(f"{name} negative control {label} escaped")


def _run(root: Path):
    np = import_module("numpy")
    fn = import_module("scipy.ndimage").uniform_filter1d
    wheel = import_module("scipy.ndimage._nd_image")
    filters = bindings.filters()

    data = {"build": json.loads((root / "build.json").read_bytes()), "entries": {}}
    links = {
        f"{k}-s11": bindings.Binding(path, k, data["build"])
        for k, path in images(root).items()
    }
    before = bindings.verify(links, data, prepare=True)

    for name, link in links.items():
        link.select()
        for flag in (True, False):
            visit_controls.alias(np, fn, flag)
            require(
                repeated_pages.probe(fn, repeated=flag)
                == repeated_pages.expected(flag),
                f"{name} shared page {flag=}",
            )
        scatter_pages.check(fn)
        _check_traces(np, fn, wheel, filters, name, link)
        link.check()

    out = boundaries.check(links, sorted(data["build"]["images"]), 11)
    require(
        out["output_sha256"] == plan.fixture()["boundaries"]["output_sha256"],
        "snapshot boundary digest mismatch",
    )
    for case in SCENES:
        work = make(case, 11)
        for name, link in links.items():
            obs, _ = compare(case, 11, work, link)
            require(obs == plan.fixture()["inputs"][f"{case}-s11"], f"{name} {case}")

    require(bindings.verify(links, data) == before, "snapshot bindings changed")
    print(
        f"Snapshot check passed arms={len(links)} boundaries={sum(out['cases'].values())} "
        f"scenes={len(SCENES)} scatter={len(scatter_pages.CASES)} "
        f"digest={out['output_sha256']}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=ROOT)
    args = parser.parse_args()
    process = mp.get_context("spawn").Process(target=_run, args=(args.dir,))
    process.start()
    process.join()
    require(process.exitcode == 0, "snapshot check failed")


if __name__ == "__main__":
    main()
