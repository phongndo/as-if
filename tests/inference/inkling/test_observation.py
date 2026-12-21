"""Synthetic corruptions of Inkling visit, route and counterfactual records."""

import struct
from pathlib import Path
from tempfile import TemporaryDirectory

import controls
import layers
import state
from state import require
from test_state import fixture, rejects

LABEL = "left-d0"
GATE = "ffn_moe_gate_up"


def check_paths():
    a, b = fixture(16, 1), fixture(16, 2)
    keys = [("V", 10)]
    selected = state.splice(a, b, 16, keys)
    require(
        selected != a and selected == state.splice(a, b, 16, iter(keys)), "iterator"
    )
    rejects(state.splice, a, b, 16, keys * 2)
    offsets = (2150648, 2228728)
    end = state.mix(a, b, 2)
    # An increasing one-step change is possible at each chosen cell.
    # Every earlier V cell must already equal the target at that step.
    pairs = []
    for i in offsets:
        left = end[:i] + a[i:]
        pairs.append((left, controls.edit(left, i)))
    require(len(list(controls.controls((a, b), pairs))) == 8, "control coverage")

    def generate(p):
        list(controls.controls((a, b), p))

    rejects(generate, [(a, controls.edit(a, i)) for i in offsets])
    rejects(generate, pairs[:1])
    rejects(generate, pairs * 2)
    rejects(generate, [pairs[0]] * 2)
    # A later half-word from the target and an edit outside the two
    # endpoints both preserve location() but invalidate the walk.
    i = offsets[0]
    for left in (
        end[:i] + a[i : i + 2] + end[i + 2 :],
        end[:i] + struct.pack("<H", 0x3C00) + a[i + 2 :],
    ):
        rejects(generate, [(left, controls.edit(left, i)), pairs[1]])


def check_layers(directory):
    chosen = (layers.BIASED, layers.ORDER, GATE)
    mask = sum(1 << i for i, role in enumerate(layers.ROLES) if role in chosen)
    rows = [f"observe {LABEL} mask={mask} read=1"]
    raw = bytearray()
    for slot in state.VISITS:
        scores = list(range(128, 0, -1))
        scores[-1] = scores[-2]
        for name in chosen:
            op, x, y, z = layers.ROLES[name]
            kind = "i32" if name == layers.ORDER else "f32"
            if name == layers.BIASED:
                raw += struct.pack("<128f", *scores)
            elif name == layers.ORDER:
                raw += struct.pack("<128i", *range(128))
            else:
                rows.append(f"route {LABEL} {slot} 0 1 2 3 4 5 6 7")
                raw += bytes(4 * x * y * z)
            rows.append(f"layer {LABEL} {name}-{slot} {op} {kind} {x} {y} {z} 1 CPU")
    file = directory / (LABEL + ".layers")
    file.write_bytes(raw)

    def read(lines):
        return layers.read(directory, lines, LABEL, "CPU", mask)

    base = read(rows)
    for ids in ("8 1 2 3 4 5 6 7", "1 0 2 3 4 5 6 7", "0 0 2 3 4 5 6 7", "128"):
        rejects(read, rows[:3] + [f"route {LABEL} 0 {ids}"] + rows[4:])
    rejects(read, rows[:3] + rows[4:])
    rejects(read, rows[:4] + rows[3:])
    rejects(read, rows[:1] + rows[5:9] + rows[1:5] + rows[9:])
    rejects(read, rows[1:])
    rejects(read, rows[:1] + rows)
    rejects(read, [rows[0].replace("read=1", "read=0")] + rows[1:])
    rejects(read, [f"observe {LABEL} mask=0 read=1"] + rows[1:])
    for a, b in ((1, 1), (1, 0)):
        struct.pack_into("<ii", raw, 512, a, b)
        file.write_bytes(raw)
        rejects(read, rows)
    struct.pack_into("<ii", raw, 512, 0, 1)
    struct.pack_into("<ii", raw, 512 + 4 * 126, 127, 126)
    file.write_bytes(raw)
    diff = layers.changed(base, read(rows))
    require(len(diff) == 1 and diff[0][:3] == (0, layers.ORDER, 2), "tied tail")
    struct.pack_into("<ii", raw, 512 + 4 * 126, 126, 127)
    struct.pack_into("<I", raw, 1024, 0x80000000)
    file.write_bytes(raw)
    require(layers.changed(base, read(rows)) == [(0, GATE, 1, 0.0)], "negative zero")
    struct.pack_into("<I", raw, 1024, 0x7F800000)
    file.write_bytes(raw)
    rejects(read, rows)


def main():
    check_paths()
    with TemporaryDirectory() as tmp:
        check_layers(Path(tmp))
    print("Inkling observer, consumed routes, bit differences and walk controls passed")


if __name__ == "__main__":
    main()
