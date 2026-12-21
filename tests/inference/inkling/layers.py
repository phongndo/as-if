"""Decode observations from trace.cpp on the pinned CPU or Metal scheduler."""

import math
import struct

from state import VISITS, require

# Name, operation, and first three extents, in graph dependency order.
ROLES = {
    "Qcur": ("SCALE", 128, 24, 1),
    "Kcur": ("SCALE", 128, 8, 1),
    "Vcur": ("RMS_NORM", 128, 8, 1),
    "kq": ("MUL_MAT", 256, 1, 24),
    "kq_soft_max": ("SOFT_MAX", 256, 1, 24),
    "kqv": ("MUL_MAT", 128, 1, 24),
    "ffn_inp": ("ADD", 2304, 1, 1),
    "ffn_moe_logits": ("MUL_MAT", 128, 1, 1),
    "ffn_moe_probs_biased": ("ADD", 128, 1, 1),
    "ffn_moe_argsort": ("ARGSORT", 128, 1, 1),
    "ffn_moe_gate_up": ("MUL_MAT_ID", 2304, 8, 1),
    "ffn_moe_situ": ("MUL", 1152, 8, 1),
    "ffn_moe_down": ("MUL_MAT_ID", 2304, 8, 1),
    "ffn_out": ("SCALE", 2304, 1, 1),
    "l_out": ("ADD", 2304, 1, 1),
}
ORDER = "ffn_moe_argsort"
BIASED = "ffn_moe_probs_biased"
GATE = "ffn_moe_gate_up"
ROUTE = "consumed_top8"
ALL = (1 << len(ROLES)) - 1
LOGICAL = tuple(name for k in ROLES for name in ((ROUTE, k) if k == GATE else (k,)))


def schedule(device, mask):
    """Physical order in the pinned captures. Equal-size payloads can be swapped."""
    require(device in ("MTL0", "CPU"), "backend")
    keys = tuple(ROLES)
    for slot in VISITS:
        order = range(len(keys))
        if device == "MTL0":
            first = (2, 1, 0) if slot >= 24 else (1, 0, 2)
            order = (*first, *range(3, len(keys)))
        for i in order:
            if mask >> i & 1:
                yield slot, keys[i]


def read(d, rows, label, device, mask=ALL):
    """Read a frame from the version that emits the actual top-k IDs.

    Masked-out scores or permutations cannot validate routing independently.
    Preserve the consumed IDs on both backends even in that case.
    """
    require(0 < mask <= ALL, "mask")
    expected = list(schedule(device, mask))
    expected.reverse()
    result, observed, pending = {}, False, None
    with (d / (label + ".layers")).open("rb") as f:
        for row in rows:
            fields = row.split()
            if (
                len(fields) < 2
                or fields[1] != label
                or fields[0] not in ("observe", "route", "layer")
            ):
                continue
            if fields[0] == "observe":
                require(not observed and fields[2:] == [f"mask={mask}", "read=1"], row)
                observed = True
                continue
            require(observed, "missing observer")
            if fields[0] == "route":
                _, _, index, *ids = fields
                slot = int(index)
                route = tuple(map(int, ids))
                require(
                    pending is None and expected and expected[-1] == (slot, GATE), row
                )
                require(
                    len(route) == len(set(route)) == 8
                    and 0 <= min(route) <= max(route) < 128,
                    row,
                )
                result[slot, ROUTE] = struct.pack("<8i", *route)
                pending = slot
                continue
            _, _, tensor, op, kind, *dims, dev = fields
            name, index = tensor.rsplit("-", 1)
            slot = int(index)
            key = slot, name
            require(
                pending == (slot if name == GATE else None),
                ("misplaced or missing route", key),
            )
            pending = None
            require(expected and expected.pop() == key, ("unexpected layer", key))
            operation, x, y, z = ROLES[name]
            if name == "Qcur" and slot % 6 == 5:
                operation = "MUL"
            if name == "ffn_inp" and slot % 6 == 0:
                operation = "SCALE"
            require(dev == device and op == operation, row)
            require(kind == ("i32" if name == ORDER else "f32"), row)
            require(list(map(int, dims)) == [x, y, z, 1], row)
            data = f.read(4 * x * y * z)
            require(len(data) == 4 * x * y * z, ("truncated", key))
            if kind == "f32":
                require(all(map(math.isfinite, values(data))), ("nonfinite", key))
            result[key] = data
        require(not expected and not f.read(1), "incomplete or trailing snapshot")
    for slot in VISITS:
        if (slot, ORDER) not in result:
            continue
        order = struct.unpack("<128i", result[slot, ORDER])
        require(sorted(order) == list(range(128)), ("permutation", slot))
        if (slot, ROUTE) in result:
            require(
                result[slot, ROUTE] == result[slot, ORDER][:32],
                ("consumed route", slot),
            )
        if (slot, BIASED) in result:
            scores = values(result[slot, BIASED])
            require(
                [scores[i] for i in order] == sorted(scores, reverse=True),
                ("ranking", slot),
            )
    return result


def values(data):
    return struct.unpack(f"<{len(data) // 4}f", data)


def changed(a, b):
    """Changed words in logical visit order, including signed zeros and ties."""
    result = []
    require(a.keys() == b.keys(), "unmatched observations")
    for slot in VISITS:
        for role in LOGICAL:
            key = slot, role
            if key not in a or a[key] == b[key]:
                continue
            words = (
                struct.unpack(f"<{len(buf) // 4}I", buf) for buf in (a[key], b[key])
            )
            count = sum(x != y for x, y in zip(*words, strict=True))
            if role in (ORDER, ROUTE):
                x, y = (struct.unpack("<8i", buf[:32]) for buf in [a[key], b[key]])
                result.append((slot, role, count, x, y))
            else:
                left, right = values(a[key]), values(b[key])
                result.append(
                    (
                        slot,
                        role,
                        count,
                        max(abs(x - y) for x, y in zip(left, right)),
                    )
                )
    return result
