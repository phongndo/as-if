"""Workloads for the linked SciPy uniform-filter study.

The plan and word encodings need only Python's standard library. Only make()
and verify() require the study environment. The driver selects the extension
used by scipy.ndimage._filters before invoking call().
"""

import sys
from collections.abc import Callable
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
from importlib import import_module
from importlib.resources import files
from io import BytesIO
from math import prod
from types import MappingProxyType
from typing import Any

SEEDS = (11, 29, 47)


@dataclass(frozen=True, slots=True)
class Scene:
    """Axes name only uniform-filter calls. A pass visits each axis in order."""

    shape: tuple[int, ...]
    axes: tuple[int, ...]
    size: int
    passes: int
    kind: str

    @property
    def units(self) -> int:
        return prod(self.shape)


SCENES = MappingProxyType(
    {
        "chart": Scene((1080, 1920), (0, 1), 5, 1, "uniform"),
        "spots": Scene((2000, 2000), (0, 1), 5, 1, "uniform"),
        "label": Scene((2000, 2000), (0, 1), 5, 1, "label"),
        "short15": Scene((15, 100), (1,), 5, 1, "line"),
        "tail17": Scene((17, 100), (1,), 5, 1, "line"),
        "fit": Scene((16, 31996), (1,), 5, 1, "line"),
        "fallback": Scene((16, 31997), (1,), 5, 1, "line"),
        "small64": Scene((64, 64), (1,), 3, 1, "line"),
        "rgb": Scene((300, 300, 3), (1,), 3, 1, "line"),
        "minimum": Scene((64, 64), (), 3, 1, "minimum"),
        "camera": Scene((512, 512), (0, 1), 5, 1, "uniform"),
        "coins": Scene((303, 384), (0, 1), 5, 1, "uniform"),
        "ssimcamera": Scene((512, 512), (0, 1), 7, 5, "ssim"),
        "ssimcoins": Scene((303, 384), (0, 1), 7, 5, "ssim"),
    }
)

# scikit-image 0.26.0. Camera by Lav Varshney (CC0). Coins from the
# Brooklyn Museum (no known restrictions). Check PNG and decoded pixels.
_PHOTOS = {
    "camera": (
        "b0793d2adda0fa6ae899c03989482bff9a42d3d5690fc7e3648f2795d730c23a",
        "5cb24482a53416f99052258be2b1ee38cd31c559a70c8a8b321cba231b332e21",
    ),
    "coins": (
        "f8d773fc9cfa6f4d8e5942dc34d0a0788fcaed2a4fefbbed0aef5398d7ef4cba",
        "e080cc03805f1fa70516c3cb84883d4633bda2a1b51841da7c22f3d14c072451",
    ),
}


def _photo(name, np):
    # No skimage.data fetcher or user cache. Decode only the verified bytes.
    encoded, decoded = _PHOTOS[name]
    data = files("skimage").joinpath("data", name + ".png").read_bytes()
    if sha256(data).hexdigest() != encoded:
        raise ValueError(f"unexpected packaged {name}.png")
    image = import_module("PIL.Image")
    with image.open(BytesIO(data), formats=("PNG",)) as png:
        if png.mode != "L" or png.size[::-1] != SCENES[name].shape:
            raise ValueError(f"unexpected dimensions or mode in {name}.png")
        pixels = png.tobytes()
    if sha256(pixels).hexdigest() != decoded:
        raise ValueError(f"wrong pixels in {name}.png")
    return np.frombuffer(pixels, dtype=np.uint8).reshape(SCENES[name].shape)


def _synthetic(name, shape, rng, np):
    if name not in ("chart", "spots", "label"):
        x = rng.integers(-1024, 1025, shape, dtype=np.int16)
        return x.astype(np.float32) / 1024
    height, width = shape
    j = np.arange(width, dtype=np.int32)
    x = rng.integers(-3, 4, shape, dtype=np.int16)
    x += 48 + 96 * j // width
    if name == "chart":
        for i, bar_width in enumerate((1, 4, 16)):
            x[i * height // 3 : (i + 1) * height // 3] += 72 * ((j // bar_width) % 2)
    else:
        i = np.arange(height, dtype=np.int32)[:, None]
        x += 96 * ((i % 64 - 32) ** 2 + (j % 64 - 32) ** 2 <= 49)
    return x.astype(np.float32) / 256


def _words(value, shape, code) -> memoryview:
    """Require the original little-endian result without a cast or reshape."""
    try:
        view = memoryview(value)
    except TypeError as error:
        raise ValueError("missing output buffer") from error
    if (
        sys.byteorder != "little"
        or view.format != code
        or view.itemsize != (8 if code == "d" else 4)
        or view.shape != shape
        or not view.c_contiguous
    ):
        raise ValueError(f"expected contiguous {code} words of shape {shape}")
    return view


def _reference(x, spec, np):
    """Recompute each reflected window directly, without the rolling recurrence.

    These fixtures have enough common binary digits for every short window
    to sum exactly in binary64. Round to binary32 between the two axes.
    """
    radius = spec.size // 2
    for axis in spec.axes or (1,):
        pads = [(0, 0)] * x.ndim
        pads[axis] = (radius, radius)
        data = np.pad(x, pads, mode="symmetric").swapaxes(0, axis)
        length = x.shape[axis]
        if spec.kind == "minimum":
            result = data[:length].copy()
            for k in range(1, spec.size):
                np.minimum(result, data[k : k + length], out=result)
        else:
            acc = np.zeros(data[:length].shape, dtype=np.float64)
            for k in range(spec.size):
                acc += data[k : k + length]
            result = (acc / spec.size).astype(np.float32)
        x = result.swapaxes(0, axis)
    return x


@dataclass(frozen=True, slots=True)
class Workload:
    spec: Scene
    images: tuple[Any, ...]
    call: Callable[..., Any]

    def digest(self) -> str:
        """Hash current binary32 image bytes in argument order, including SSIM noise."""
        h = sha256()
        for image in self.images:
            h.update(_words(image, self.spec.shape, "f"))
        return h.hexdigest()

    def encode(self, value) -> bytes:
        """Raw binary32 pixels, int32 labels then uint64 count, or binary64 SSIM."""
        if self.spec.kind == "ssim":
            return _words(value, (), "d").tobytes()
        if self.spec.kind == "label":
            if not isinstance(value, tuple) or len(value) != 2:
                raise ValueError("expected labels and count")
            labels, count = value
            if type(count) is not int or not 0 <= count <= self.spec.units:
                raise ValueError("invalid component count")
            return _words(labels, self.spec.shape, "i").tobytes() + count.to_bytes(
                8, "little"
            )
        return _words(value, self.spec.shape, "f").tobytes()

    def verify(self) -> str:
        """Untimed checks. Hash the entire SSIM map or the encoded public result."""
        np = import_module("numpy")
        initial = self.digest()
        x = self.images[0]
        if any(not np.isfinite(a).all() or a.min() == a.max() for a in self.images):
            raise ValueError("expected finite, varying pixels")
        value = self.call()
        raw = self.encode(value)
        if self.spec.kind == "ssim":
            scalar, full = self.call(full=True)
            radius = self.spec.size // 2
            inner = full[radius:-radius, radius:-radius]
            if (
                np.array_equal(*self.images)
                or any(a.min() < 0 or a.max() > 1 for a in self.images)
                or not 0 < scalar < 1
                or not np.isfinite(full).all()
                or self.encode(scalar) != raw
                or self.encode(inner.mean(dtype=np.float64)) != raw
            ):
                raise ValueError("SSIM scalar, crop or inputs disagree")
            raw = _words(full, self.spec.shape, "f").tobytes()
        else:
            reference = _reference(x, self.spec, np)
            if self.spec.kind == "label":
                labels, count = value
                mask = x > reference + np.float32(12 / 256)
                # One four-connected rim per complete 64×64 tile. The
                # final 16 rows and columns contain no disks. Check every
                # foreground ID in raster order as well as the background.
                i, j = np.nonzero(mask)
                ids = 1 + (i // 64) * 31 + j // 64
                if (
                    count != 31**2
                    or not np.array_equal(np.unique(ids), np.arange(1, count + 1))
                    or np.count_nonzero(labels) != len(ids)
                    or not np.array_equal(labels[i, j], ids)
                ):
                    raise ValueError("wrong foreground or component labels")
            elif raw != reference.tobytes():
                raise ValueError("output differs from direct windows")
        if initial != self.digest():
            raise ValueError("a public call changed its input")
        return sha256(raw).hexdigest()


def make(name: str, seed: int) -> Workload:
    if name not in SCENES or type(seed) is not int or seed not in SEEDS:
        raise ValueError(f"unplanned scene or seed {name, seed}")
    spec = SCENES[name]
    np = import_module("numpy")
    ndi = import_module("scipy.ndimage")
    rng = np.random.default_rng([seed, *spec.shape])
    photo = name.removeprefix("ssim")
    if photo in _PHOTOS:
        pixels = _photo(photo, np)
        x = pixels.astype(np.float32) / 255
        if spec.kind == "ssim":
            noise = rng.integers(-8, 9, spec.shape, dtype=np.int16)
            y = (pixels + noise).clip(0, 255).astype(np.float32) / 255
            metrics = import_module("skimage.metrics")
            score = partial(
                metrics.structural_similarity,
                x,
                y,
                win_size=spec.size,
                gaussian_weights=False,
                channel_axis=None,
                data_range=1.0,
            )
            return Workload(spec, (x, y), score)
    else:
        x = _synthetic(name, spec.shape, rng, np)
    if spec.kind in ("line", "minimum"):
        fn = ndi.uniform_filter1d if spec.kind == "line" else ndi.minimum_filter1d
        return Workload(
            spec, (x,), partial(fn, x, spec.size, axis=1, mode="reflect", origin=0)
        )
    uniform = partial(
        ndi.uniform_filter, x, spec.size, mode="reflect", origin=0, axes=spec.axes
    )
    if spec.kind == "label":
        structure = ndi.generate_binary_structure(2, 1)
        structure.flags.writeable = False
        offset = np.float32(12 / 256)

        def label():
            return ndi.label(x > uniform() + offset, structure=structure)

        return Workload(spec, (x,), label)
    return Workload(spec, (x,), uniform)
