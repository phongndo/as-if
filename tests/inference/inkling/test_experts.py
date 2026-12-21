"""Negative controls for the expert replay. No model or backend involved."""

import struct
from pathlib import Path
from tempfile import TemporaryDirectory

import experts as e
from layers import ROUTE
from state import require
from test_state import fixture, rejects


def mismatch(d):
    (d / "tokens.i32").write_bytes(e.TOKENS)
    for name, n in (
        ("reload.state", 16),
        ("d0.state", 17),
        ("d1.state", 18),
        ("d0.f32", 0),
        ("d1.f32", 0),
    ):
        data = fixture(n, 1) if n else bytes(200058 * 4)
        (d / ("a-" + name)).write_bytes(data)
        (d / ("b-" + name)).write_bytes(data)
    e.agree(d, "a", d, "b")
    # Same observed outputs do not excuse a different initial state.
    (d / "b-reload.state").write_bytes(fixture(16, 2))
    rejects(e.agree, d, "a", d, "b")
    (d / "b-reload.state").write_bytes(fixture(16, 1))
    (d / "tokens.i32").write_bytes(e.TOKENS[:-4])
    rejects(e.agree, d, "a", d, "b")


def capture(d):
    def path(role):
        return d / f"x-{role}.f32"

    route = d / "x-route.i32"
    expected = (73, 78, 17, 47, 60, 91, 10, 7)
    prior = {ROUTE: struct.pack("<8i", *expected)}
    route.write_bytes(prior[ROUTE])
    path("norm").write_bytes(bytes(2304 * 4))
    for role, n in (
        ("ffn_moe_situ", 1152),
        ("ffn_moe_gate_up", 2304),
        ("ffn_moe_down", 2304),
    ):
        data = b"".join(struct.pack("<f", i + 1.0) * n for i in range(8))
        prior[role] = data
        path(role).write_bytes(data)
    ids, projections = e.frame(d, "x", prior)
    require(
        ids == expected and projections["w2"][0] == struct.pack("<f", 4) * 1152,
        "route index",
    )
    for bad in (
        b"",
        struct.pack("<8i", *reversed(expected)),
        struct.pack("<8i", *range(8)),
        struct.pack("<8i", *([47] * 8)),
    ):
        route.write_bytes(bad)
        rejects(e.frame, d, "x", prior)
    route.write_bytes(prior[ROUTE])
    name = "ffn_moe_down"
    # Check all lanes, including unselected experts and zero signs.
    path(name).write_bytes(bytes([1]) + prior[name][1:])
    rejects(e.frame, d, "x", prior)
    prior[name] = bytes(4) + prior[name][4:]
    path(name).write_bytes(struct.pack("<f", -0.0) + prior[name][4:])
    rejects(e.frame, d, "x", prior)
    path(name).write_bytes(prior[name])
    e.frame(d, "x", prior)
    path("norm").write_bytes(struct.pack("<f", float("nan")) + bytes(2303 * 4))
    rejects(e.frame, d, "x", prior)


def rerank(d):
    route = d / "donor-d1-36-route.i32"
    ids = (73, 78, 17, 47, 60, 91, 10, 7)
    route.write_bytes(e.IDS.pack(*ids))
    prior = {ROUTE: route.read_bytes()}
    roles = []
    for role, n in e.ROLES.items():
        path = d / f"donor-d1-36-{role}.f32"
        if role == "norm":
            path.write_bytes(bytes(4 * n))
            continue
        prior[role] = b"".join(struct.pack("<f", i) * (n // 8) for i in range(8))
        path.write_bytes(prior[role])
        roles.append((path, n // 2))
    e.frame(d, "donor-d1-36", prior)
    # Exchange rank 1 and 4 in both the IDs and associated tensors.
    # All selected inputs, outputs and therefore the earlier batch digest survive.
    for path, width in [(route, 4), *roles]:
        raw = path.read_bytes()
        path.write_bytes(
            b"".join(raw[i * width : (i + 1) * width] for i in (3, 1, 2, 0, 4, 5, 6, 7))
        )
    rejects(e.frame, d, "donor-d1-36", prior)
    rejects(e.frame, d, "donor-d1-36", None)


def reordered(d):
    import hashlib
    from unittest.mock import patch

    from ggml_probe import write_inputs

    labels = [
        f"{k}-d{s}-{l}"
        for k in ("left", "right", "donor")
        for s in range(2)
        for l in (6, 24, 36)
    ]
    labels[-1], labels[-2] = labels[-2], labels[-1]
    records = {
        key: (
            (73, 78, 17, 47, 60, 91, 10, 7),
            {"w13": (bytes(2304 * 4), b""), "w2": (bytes(1152 * 4), b"")},
        )
        for key in labels
    }
    with (
        patch.object(
            e.weights, "plan", return_value={"gg-w13-47": None, "gg-w2-47": None}
        ),
        patch.object(e.weights, "region", return_value=b"w"),
    ):
        rejects(write_inputs, d / "batch", d, records)
    require(not (d / "batch").exists(), "partial export")

    # Isolate the two guards with a known-good identity digest. Insertion
    # order and the other seven IDs are invisible in the exported bytes.
    labels[-1], labels[-2] = labels[-2], labels[-1]
    original = {key: records[key] for key in labels}
    raw = b"".join(
        k.encode("ascii") + b"\x00" + struct.pack("<8i", *v[0])
        for k, v in original.items()
    )
    with patch.dict(e.ROUTES, {"CPU": hashlib.sha256(raw).hexdigest()}):
        e.pinned_routes(original, "CPU")
        rejects(e.pinned_routes, records, "CPU")
        ids, tensors = original[labels[-1]]
        original[labels[-1]] = ((*ids[:-1], 99), tensors)
        rejects(e.pinned_routes, original, "CPU")


def arithmetic():
    require(
        e.row([1 << 24, 1, -(1 << 24), 1], 0.5) == 2**-35, "pair reduction at midpoint"
    )
    rejects(e.decode, bytes(8), b"\x7f")
    rejects(e.decode, bytes(7), b"\x38")
    # Independent even and odd rows. Unit activation and weight scales.
    x = struct.pack("<3f", 127, -127, 1) + bytes((2304 - 3) * 4)
    a = b"\x81\x07" + bytes(1150)
    b = b"\x39\x0f" + bytes(1150)
    matrix = e.decode((a + b) * 1152, bytes([56]) * (144 * 2304))
    y = e.apple(matrix, x, 0.5, True)
    require(
        y == struct.pack("<f", 34.75) * 1152 + struct.pack("<f", -130.0) * 1152,
        "activation, row order and outer scale",
    )


if __name__ == "__main__":
    with TemporaryDirectory() as path:
        mismatch(Path(path))
        capture(Path(path))
        rerank(Path(path))
        reordered(Path(path))
    arithmetic()
    print(
        "Inkling expert controls checked inputs, routes, pair reduction and final scale"
    )
