"""Offline controls for hidden-state and decision measurements."""

import hashlib
import struct
from pathlib import Path
from tempfile import TemporaryDirectory

import capture
import layers
import study
from state import VISITS, require
from test_state import rejects


def measurements():
    a = struct.pack("<5I", 0x80000000, 1, 0x80000001, 0, 0)
    b = struct.pack("<5I", 0, 0, 0x80000000, 0, 0)
    r = capture.compare(a, b, 5)
    require(
        (r["top1"], r["changed"], r["max_steps"], r["max_abs"], r["max_rel"])
        == ([1, 0], 3, 1, 2.0**-149, 1.0),
        "subnormal and signed-zero changes",
    )
    require(capture.compare(a, a, 5)["changed"] == 0, "identity")
    row = "output base count=5 finite=5 top=0 value=0x0p+0"
    require(capture.logits(b, row, 5) == ("base", 0), "lowest tie")
    for field in ("top=0", "count=5", "finite=5", "value=0x0p+0"):
        rejects(capture.logits, b, row.replace(field, field.split("=")[0] + "=1"), 5)
    rejects(capture.logits, b, row.replace("0x0", "-0x0"), 5)
    rejects(capture.logits, b + b, row, 5)
    for u in (0x7F800000, 0x7FC00123, 0xFF800001):
        rejects(capture.logits, b[:-4] + struct.pack("<I", u), row, 5)
    x = struct.pack("<6f", 10000, 2, 3, 4, 5, 6)
    y = struct.pack("<6f", 1, 10000, 3, 4, 5, 6)
    r = capture.compare(x, y, 6)
    require(r["top1"] == [0, 1] and r["tv"] == 1 and r["top5_common"] == 4, "softmax")


def consumed():
    # No sort trace on the non-perturbing Metal run. A permutation and a
    # replacement are different events. Physical visit 24 precedes 18.
    def pack(*ids):
        return struct.pack("<8i", *ids)

    a = {(slot, layers.ROUTE): pack(*range(8)) for slot in VISITS}
    b = dict(a)
    b[18, layers.ROUTE] = pack(1, 0, 2, 3, 4, 5, 6, 7)
    b[24, layers.ROUTE] = pack(0, 1, 2, 3, 4, 5, 6, 72)
    r = study.routes(a, b)
    require(
        r["first"][0] == 24
        and r["set"] == [[24, [7], [72]]]
        and r["order_only"] == [18],
        "consumed IDs without argsort",
    )
    del a[24, layers.ROUTE], b[24, layers.ROUTE]
    rejects(study.routes, a, b)


def bracket():
    # Nonmonotone across the full path, with predicate true also at 4.
    steps = [0, 6, 3, 1, 2, 3, 2]
    labels = [f"probe{i}" for i in range(5)] + ["right", "left"]
    rows = [f"step {k} {s} of 6" for k, s in zip(labels, steps, strict=True)]
    top = {k + "-d0": 22 for k in labels}
    top.update(
        {
            k + "-d1": 198 if s in (0, 1, 2, 4) else 68014
            for k, s in zip(labels, steps, strict=True)
        }
    )
    require(study.search(rows, top, 6)[0] == 2, "bracket")
    for bad in (
        rows[:-1],
        rows + rows[:1],
        rows[:3] + rows[4:],
        rows[:3] + rows[4:5] + rows[3:4] + rows[5:],
        rows[:-2] + rows[-2:][::-1],
    ):
        rejects(study.search, bad, top, 6)
    for key, value in (
        ("probe3-d0", 21),
        ("probe4-d1", 3),
        ("probe2-d1", 198),
        ("right-d1", 198),
    ):
        rejects(study.search, rows, {**top, key: value}, 6)


def transport(path):
    names = ["tokens.i32", "trace.log", "init.log", "x.f32"]
    for k in names:
        (path / k).write_bytes(k.encode())

    def seal(order):
        (path / "manifest").write_text(
            "".join(
                f"{hashlib.sha256((path / k).read_bytes()).hexdigest()}  {k}\n"
                for k in order
            )
        )

    seal(names)
    pin = capture.manifest(path)
    seal(reversed(names))
    require(capture.manifest(path) == pin, "manifest order")
    for bad in (names + names[-1:], names[:-1]):
        seal(bad)
        rejects(capture.manifest, path)
    seal(names)
    (path / "x.f32").write_bytes(b"substitute")
    rejects(capture.manifest, path)
    seal(names)
    require(capture.manifest(path) != pin, "resealed replacement")
    (path / "extra").write_bytes(b"")
    rejects(capture.manifest, path)


if __name__ == "__main__":
    measurements()
    consumed()
    bracket()
    with TemporaryDirectory() as tmp:
        transport(Path(tmp))
    print(
        "Inkling measurement controls checked logit bits, consumed IDs, bracket and capture pins"
    )
