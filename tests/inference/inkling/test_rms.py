"""Portable tests for invalid scale inference, aliases and control sharing."""

from typing import TYPE_CHECKING

import rms
from rms import INF, SIGN, controls, exclusion, inv, product, recover, witness

if TYPE_CHECKING:
    from tests.kernels.square_mean_ref import reference, scale, square_total
else:
    from square_mean_ref import reference, scale, square_total
from state import require
from test_state import rejects


def test_inverse():
    one = 0x3F800000
    require(recover([one, SIGN], [one, SIGN]) == (one, one), "signed zero")
    require(recover([0], [0]) == (0, INF - 1), "ambiguous input")
    require(recover([1], [0]) == (0, 0x3F000000), "tie to zero")
    require(recover([0x3F000000], [1]) == (2, 2), "odd open endpoints")
    for a, b in (
        ([], []),
        ([0], [1]),
        ([one], [one, one]),
        ([one], [INF]),
        ([one, one], [one, one + 1]),
        ([SIGN], [0]),
        ([INF + 1], [one]),
    ):
        rejects(recover, a, b)
    for x, y, d in (
        (0x3E597068, 0x3EB320FE, 0x3F1B6013),
        (0x3FD39FB6, 0x3F22A6A9, 0x40268A2B),
        (one, 0x3FC1848F, 0x3F2953FD),
    ):
        exclusion(x, y, d)
        require(
            product(x, inv(d)) == y + 1 and product(x, inv(d + 1)) == y - 1,
            "adjacent results",
        )
        for wrong in (y - 1, y + 1):
            rejects(exclusion, x, wrong, d)
        rejects(exclusion, x, y, d - 1)
        rejects(exclusion, x, y, d + 1)
        rejects(exclusion, x | SIGN, y, d)
        lo, hi = recover([x], [y])
        require(lo == hi and witness([x], [y], lo) == (0, x, y, d), "wrong inverse")
        require(witness([x], [y + 1], inv(d)) is None, "reachable scale")
    row = [one, 0x3A5B6186, 0x323504F4]
    for v, t, m, s in (
        (row, 0x3FF00000BC000001, 0x3EAAAAB3, 0x3FDDB3BB),
        (row[1:] + row[:1], 0x3FF00000BC000000, 0x3EAAAAB2, 0x3FDDB3BD),
    ):
        require(square_total(v) == t and reference(v)[:2] == (m, s), "ordered triplet")
    require(scale(0x3EE00000, 0) == 0x3FC18490, "staged reciprocal")


def test_controls():
    gates = []
    for i in range(24):
        for j in range(4):
            v = j if i % 6 == 5 or j == 3 else 0
            gates.append((v, j, v))
    controls(gates)
    rejects(controls, gates[:-1])
    for pos, edit in ((1, (1, 1, 1)), (1, (0, 0, 0)), (1, (0, 1, 1)), (21, (0, 1, 0))):
        copy = gates[:]
        copy[pos] = edit
        rejects(controls, copy)


def test_frame(device):
    # Check both in-place and separate allocations without the private model.
    lines = []
    data = bytearray()
    other = {}

    def put(op, name, n=2304, m=1, alias=0):
        i = len(lines)
        lines.append(
            f"rms t {i} {2 * i} {2 * i + 1} {device} {op} {device} {name} {n} {m} {int(alias)} 358637bd"
        )
        if op == "CONCAT":
            j = (i - first) % 4
            v = j if (i - first) // 4 % 6 == 5 or j == 3 else 0
            data.extend(b"".join(bytes([a]) * (4 * n) for a in (v, j, v, j)))
        else:
            data.extend(bytes(8 * n * m))

    cpu = device == "CPU"
    put("GET_ROWS" if cpu else "NONE", "norm", alias=cpu)
    put("MUL", "norm-0")
    for t in rms.VISITS:
        put("RESHAPE", f"Vcur-{t}", 128, 8)
        other[t, "Vcur"] = bytes(4096)
    for i in range(158):
        put("RESHAPE", f"node_{i}")
    first = len(lines)
    for i in range(96):
        put("CONCAT", f"node_{200 + i}", 2304, 2, 1)
    for i in range(96):
        put("ADD", f"norm-{24 + i // 4}", alias=cpu)

    def read(lines, data):
        return rms.frame(lines, bytes(data), device, "t", other)

    require(len(read(lines, data)[2304]) == 448, "frame")
    rejects(read, lines[1:], data)
    rejects(read, lines, data + b"x")
    rejects(read, lines, data[:-1])
    copy = data[:]
    copy[2 * 8 * 2304 + 4096] = 1
    rejects(read, lines, copy)
    for j, k, v in (
        (0, 1, "plan"),
        (0, 3, "1"),
        (0, 11, str(int(not cpu))),
        (1, 2, "0"),
        (1, 3, "0"),
        (1, 7, "other"),
        (1, 12, "358637be"),
        (2, 8, "Vcur-1"),
        (2, 10, "1"),
    ):
        copy = lines[:]
        fields = copy[j].split()
        fields[k] = v
        copy[j] = " ".join(fields)
        rejects(read, copy, data)


if __name__ == "__main__":
    test_inverse()
    test_controls()
    test_frame("CPU")
    test_frame("MTL0")
    print(
        "Inkling RMSNorm controls checked rounding gaps, aliases, frame coverage and shared rows"
    )
