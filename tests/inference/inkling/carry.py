"""Split a one-cell intervention from changes written on the following step."""

import argparse
import struct
from pathlib import Path

from controls import coordinate, location
from state import GROUPS, layout, require, splice


def verify_update(before, after):
    """Independently drop the last position from every new K and V payload."""
    source = layout(before, 16)
    for key, span in layout(after, 17).items():
        kind, _ = key
        if kind == "R":
            continue
        block = after[span]
        if kind == "K":
            old = block[:-2048]
        else:
            old = b"".join(row[:32] for (row,) in struct.iter_unpack("34s", block))
        require(old == before[source[key]], ("prior K/V changed", key))


def experiments(prefixes, states):
    """Bit 0 takes right K, 1 takes right V, 2 takes right R, 3 takes the original edit.

    K and V here refer solely to newly written values. R denotes complete
    recurrent payloads without any assumption about their time layout.
    """
    for x, y in zip(prefixes, states, strict=True):
        verify_update(x, y)
    slot, lane, pos = coordinate(prefixes[0], location(*prefixes))
    l, r = states
    spans = layout(l, 17)
    start = spans["V", slot].start + 2 * (lane * 17 + pos)
    cell = slice(start, start + 2)
    require(l[cell] != r[cell], "missing intervention")
    for mask in range(16):
        keys = [k for k in spans if (1 << GROUPS.index(k[0])) & mask]
        data = bytearray(splice(l, r, 17, keys))
        data[cell] = (r if mask & 8 else l)[cell]
        yield bytes(data)


def frames(directory):
    def read(what):
        return [
            (directory / (side + "-" + what + ".state")).read_bytes()
            for side in ("left", "right")
        ]

    return experiments(read("reload"), read("d0"))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("walk", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    args.output.mkdir()
    for i, state in enumerate(frames(args.walk)):
        (args.output / f"carry{i}.state").write_bytes(state)
