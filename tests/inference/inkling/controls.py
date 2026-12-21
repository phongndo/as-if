"""Replay both synthetic pairs and try the same +1 rank edits on donor states."""

import argparse
import struct
from pathlib import Path

from state import layout, mix, require


def coordinate(data, offset):
    for (group, slot), span in layout(data, 16).items():
        if span.start <= offset < span.stop:
            require(group == "V" and offset % 2 == 0, "outside V")
            lane, pos = divmod((offset - span.start) // 2, 16)
            return slot, lane, pos
    raise ValueError("state metadata")


def successor(raw):
    # Total order with -0 immediately preceding +0.
    require(raw & 32767 < 0x7C00 and raw != 0x7BFF, "no finite successor")
    if raw == 0x8000:
        return 0
    return raw - 1 if raw > 0x8000 else raw + 1


def edit(data, offset):
    coordinate(data, offset)
    v = struct.unpack_from("<H", data, offset)[0]
    return data[:offset] + struct.pack("<H", successor(v)) + data[offset + 2 :]


def location(a, b):
    require(a != b and len(a) == len(b), "pair length or identity")
    i = next(i for i in range(len(a)) if a[i] != b[i]) & ~1
    require(edit(a, i) == b, "expected one increasing binary16 step")
    return i


def rank(raw):
    require(raw & 32767 < 0x7C00, "nonfinite binary16")
    return 32768 + raw if raw < 32768 else 65535 - raw


def walk(prefixes, pair):
    """Certify an increasing edge on the CPU to Metal-V path.

    Other cells may move either way. Earlier cells must already be at
    their destination and later cells must still be at their source.
    Return the byte offset, left step and total path length.
    """
    cpu, metal = prefixes
    left, right = pair
    offset = location(left, right)
    end = mix(cpu, metal, 2)
    require(len(cpu) == len(left), "incompatible state lengths")
    require(left[:offset] == end[:offset], "unreplaced earlier cells")
    require(left[offset + 2 :] == cpu[offset + 2 :], "prematurely replaced later cells")

    def at(data):
        return rank(struct.unpack_from("<H", data, offset)[0])

    require(at(cpu) <= at(left) < at(right) <= at(end), "off-path step")
    step, total = at(left) - at(cpu), 0
    for (group, _), span in layout(cpu, 16).items():
        if group == "V":
            for i, ((a,), (b,)) in enumerate(
                zip(
                    struct.iter_unpack("<H", cpu[span]),
                    struct.iter_unpack("<H", end[span]),
                    strict=True,
                )
            ):
                delta = abs(rank(a) - rank(b))
                total += delta
                if span.start + 2 * i < offset:
                    step += delta
    require(0 <= step < total, "path length")
    return offset, step, total


def controls(prefixes, pairs):
    """Two distinct walk sites and the same rank increments on each donor."""
    require(len(prefixes) == len(pairs) == 2, "two donors and two pairs")
    offsets = [walk(prefixes, p)[0] for p in pairs]
    require(len(set(offsets)) == 2, "repeated control site")
    for pair in pairs:
        yield from pair
    for data in prefixes:
        for i in offsets:
            yield edit(data, i)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cpu", "metal", "cpu_walk", "metal_walk", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    prefixes = [p.read_bytes() for p in [args.cpu, args.metal]]
    pairs = [
        [(d / f"{side}-reload.state").read_bytes() for side in ("left", "right")]
        for d in (args.cpu_walk, args.metal_walk)
    ]
    args.out.mkdir()
    for index, data in enumerate(controls(prefixes, pairs)):
        (args.out / f"mix{index}.state").write_bytes(data)


if __name__ == "__main__":
    main()
