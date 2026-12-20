"""Run the pinned torchvision CPU NMS operator through LibTorch."""

import argparse
import ctypes as ct
import json
import struct
from dataclasses import dataclass
from pathlib import Path

from trial import Buffer, digest

DIRECTORY = Path("build/detector")
CAPTURE = "4fe672aa45b6380d85cc15fec03ce61907bcfffac3ecc767576baa1c25e6d3c8"
ORIGINAL = Path("build/nms-original.so")
IMAGES = {11: "astronaut", 29: "chelsea", 47: "coffee"}
STOCK = "torchvision::nms"
VARIANTS = tuple(
    f"{scan}_{policy}"
    for scan in ("scalar", "forward", "reverse", "sorted_forward", "sorted_reverse")
    for policy in ("stock", "floor", "twice", "fma")
)
LAYOUTS = ("main", "alt")


def operator(layout, variant):
    if variant == "stock":
        return STOCK
    if layout not in (*LAYOUTS, "trace") or variant not in VARIANTS:
        raise ValueError("unknown NMS variant")
    return f"asif_nms_{layout}::{variant}"


@dataclass(frozen=True)
class Request:
    boxes: bytes
    scores: bytes
    threshold: float
    width: int = 4
    strided: bool = False

    def __post_init__(self):
        if (
            self.width not in (4, 8)
            or len(self.scores) % self.width
            or len(self.boxes) != 4 * len(self.scores)
        ):
            raise ValueError("invalid boxes or scores")

    def __len__(self):
        return len(self.scores) // self.width

    def serialize(self):
        return struct.pack("<Qd", len(self), self.threshold) + self.boxes + self.scores


def captures():
    raw = (DIRECTORY / "inputs.json").read_bytes()
    if digest(raw) != CAPTURE:
        raise ValueError(
            "unexpected detector capture; compare CPU, model and input digests"
        )
    return json.loads(raw)


def captured(name, strided=False):
    record = captures()[name]
    data = (DIRECTORY / f"{name}.requests").read_bytes()
    want = (DIRECTORY / f"{name}.indices").read_bytes()
    if digest(data) != record["requests"] or digest(want) != record["indices"]:
        raise ValueError(f"damaged capture: {name}")
    requests = []
    i = j = 0
    for n, threshold, kept in record["calls"]:
        if struct.unpack_from("<Qd", data, i) != (n, threshold) or struct.unpack_from(
            "<q", want, j
        ) != (kept,):
            raise ValueError("bad length or threshold")
        i += 16
        requests.append(
            Request(
                data[i : i + 16 * n],
                data[i + 16 * n : i + 20 * n],
                threshold,
                4,
                strided,
            )
        )
        i += 20 * n
        j += 8 * (kept + 1)
    if i != len(data) or j != len(want):
        raise ValueError("bad capture length")
    return requests, want


def load(path):
    lib = ct.CDLL(str(path.resolve()))
    lib.nms_new.argtypes = (
        ct.c_int64,
        ct.c_uint,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_double,
        ct.c_bool,
    )
    lib.nms_new.restype = ct.c_void_p
    lib.nms_delete.argtypes = (ct.c_void_p,)
    lib.nms_delete.restype = None
    lib.nms_intact.argtypes = (
        ct.c_void_p,
        ct.c_int64,
        ct.c_uint,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_bool,
    )
    lib.nms_intact.restype = ct.c_bool
    lib.nms_measure.argtypes = (
        ct.c_char_p,
        ct.POINTER(ct.c_void_p),
        ct.c_size_t,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    )
    lib.nms_measure.restype = ct.c_uint64
    if path != ORIGINAL:
        lib.nms_control.argtypes = (ct.c_char_p, ct.c_void_p, ct.c_uint)
        lib.nms_control.restype = ct.c_bool
    return lib


class Batch:
    def __init__(self, lib, requests):
        self.lib = lib
        self.requests = requests
        self.args = (ct.c_void_p * len(requests))()
        self.capacity = sum(len(r) + 1 for r in requests)
        self.lengths = [len(r) for r in requests]
        self.dst = Buffer(self.capacity * 8)
        for i, r in enumerate(requests):
            self.args[i] = lib.nms_new(
                len(r), r.width, r.boxes, r.scores, r.threshold, r.strided
            )

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        try:
            for ptr, r in zip(self.args, self.requests, strict=True):
                if not self.lib.nms_intact(
                    ptr, len(r), r.width, r.boxes, r.scores, r.strided
                ):
                    raise ValueError("NMS input or stride padding changed")
        finally:
            for ptr in self.args:
                self.lib.nms_delete(ptr)

    def measure(self, name, reps):
        return self.lib.nms_measure(
            name.encode(), self.args, len(self.args), self.dst.ptr, self.capacity, reps
        )

    def check(self, name, expected):
        self.dst.clear(0xA5)
        self.measure(name, 1)
        count = 0
        words = self.dst.view.cast("q")
        for length in self.lengths:
            if not 0 <= words[count] <= length:
                raise ValueError("bad keep count")
            ids = words[count + 1 : count + 1 + words[count]]
            if len(set(ids)) != len(ids) or any(i < 0 or i >= length for i in ids):
                raise ValueError("invalid kept index")
            count += words[count] + 1
        if any(x != -1 for x in words[count:]):
            raise ValueError("bad output suffix")
        data = bytes(self.dst.view[: 8 * count])
        if expected is not None and data != expected:
            raise ValueError(
                f"{name}: indices changed: {digest(data)} != {digest(expected)}"
            )
        return data


def original():
    lib = load(ORIGINAL)
    for name in IMAGES.values():
        for strided in (False, True):
            requests, expected = captured(name, strided)
            with Batch(lib, requests) as batch:
                batch.check("torchvision::nms", expected)
        print(
            f"nms: {name} {len(requests)} calls, {sum(map(len, requests))} boxes, "
            f"wheel indices matched via contiguous and strided tensors"
        )
    # Both sides of the promoted threshold, using exactly representable
    # integer widths. The smaller box is wholly inside the first.
    for w, t in [(4, "f"), (8, "d")]:
        boxes = struct.pack("<8" + t, 0, 0, 10, 1, 0, 0, 3, 1)
        scores = struct.pack("<2" + t, 2, 1)
        for threshold in (0.3, struct.unpack("<f", struct.pack("<f", 0.3))[0]):
            want = (1, 0) if w == 4 and threshold == 0.3 else (2, 0, 1)
            with Batch(lib, [Request(boxes, scores, threshold, w)]) as batch:
                batch.check("torchvision::nms", struct.pack(f"<{len(want)}q", *want))
    print(
        "nms: float 3/10 versus double 0.3 suppresses; nearest float and double division do not"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", action="store_true", required=True)
    parser.parse_args()
    original()


if __name__ == "__main__":
    main()
