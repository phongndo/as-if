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
ALL = (1 << len(ROLES)) - 1


def read(d, rows, label, device, mask=ALL):
    require(0 < mask <= ALL, "mask")
    expected = {
        (slot, name) for slot in VISITS for i, name in enumerate(ROLES) if mask >> i & 1
    }
    result = {}
    with (d / (label + ".layers")).open("rb") as f:
        for row in rows:
            if not row.startswith("layer " + label + " "):
                continue
            _, _, tensor, op, kind, *dims, dev = row.split()
            name, index = tensor.rsplit("-", 1)
            slot = int(index)
            key = slot, name
            require(key in expected, ("unexpected or duplicate", key))
            expected.remove(key)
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
    """First difference among observed sites, in logical visit order."""
    result = []
    require(a.keys() == b.keys(), "unmatched observations")
    for slot in VISITS:
        for role in ROLES:
            key = slot, role
            if key not in a or a[key] == b[key]:
                continue
            if role == ORDER:
                x, y = (struct.unpack("<128i", buf)[:8] for buf in [a[key], b[key]])
                if x != y:
                    result.append((slot, role, len(set(x) - set(y)), x, y))
            else:
                left, right = values(a[key]), values(b[key])
                result.append(
                    (
                        slot,
                        role,
                        sum(x != y for x, y in zip(left, right)),
                        max(abs(x - y) for x, y in zip(left, right)),
                    )
                )
    return result
