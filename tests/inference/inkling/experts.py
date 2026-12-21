"""Join decode-only observations and replay one physical Inkling 2 Mini expert.

These are graph observations on states supplied to llama.cpp. Only the CPU
path is compared against an arithmetic implementation. The two intervened
addresses differ between experiments. Input equality is checked first.
"""

import argparse
import hashlib
import math
import struct
from pathlib import Path

import layers
import weights
from project import quantize, rn24
from state import layout, require

SLOTS = (6, 24, 36)
STARTS = ("left", "right", "donor")
ROLES = {
    "norm": 2304,
    layers.GATE: 2304 * 8,
    "ffn_moe_situ": 1152 * 8,
    "ffn_moe_down": 2304 * 8,
}
IDS = struct.Struct("<8i")
EXPERT = 47
LABELS = tuple(f"{k}-d{s}-{v}" for k in STARTS for s in range(2) for v in SLOTS)
ROUTES = {
    "CPU": "ae5b88cf689f3b0324186260dd88de3809d22c553d28295d7f56ba12139006cf",
    "MTL0": "919a75202cc458fe8f6f57286bed3c8829f0837ecf87b7608004e6b88c1cb4d3",
}
TOKENS = struct.pack(
    "<18i",
    3977,
    40903,
    220,
    68337,
    14,
    68648,
    149882,
    150114,
    188156,
    150192,
    13,
    198,
    3256,
    25,
    220,
    20,
    14,
    22,
)


def agree(a, label, b, other):
    """An observer perturbation control needs the *same* incoming bytes."""
    require(
        (a / "tokens.i32").read_bytes() == (b / "tokens.i32").read_bytes() == TOKENS,
        "tokens",
    )
    for key, size in (
        ("reload.state", 16),
        ("d0.state", 17),
        ("d1.state", 18),
        ("d0.f32", None),
        ("d1.f32", None),
    ):
        data = (a / f"{label}-{key}").read_bytes()
        require(data == (b / f"{other}-{key}").read_bytes(), ("unmatched", label, key))
        if size is not None:
            layout(data, size)
        else:
            require(
                len(data) == 4 * 200058
                and all(map(math.isfinite, layers.values(data))),
                key,
            )


def pinned_routes(records, device):
    """Bind frame position to all eight ordered IDs in the original run."""
    require(tuple(records) == LABELS, "expert frame order")
    h = hashlib.sha256()
    for key, (ids, _) in records.items():
        require(
            len(ids) == 8 and len(set(ids)) == 8 and min(ids) >= 0 and max(ids) < 128,
            "expert IDs",
        )
        require(EXPERT in ids, ("missing expert", key))
        h.update(key.encode("ascii") + b"\0" + IDS.pack(*ids))
    require(h.hexdigest() == ROUTES[device], ("expert route identity", device))


def frame(root, key, prior):
    """Return the actual inputs and both output rows for one selected expert."""
    require(prior is not None, ("no independent observer", key))
    route = (root / f"{key}-route.i32").read_bytes()
    require(len(route) == IDS.size, "route length")
    ids = IDS.unpack(route)
    require(len(set(ids)) == 8 and 0 <= min(ids) and max(ids) < 128, ("route", key))
    require(EXPERT in ids, ("missing expert", key))
    index = ids.index(EXPERT)
    data = {}
    for role, words in ROLES.items():
        raw = (root / f"{key}-{role}.f32").read_bytes()
        require(
            len(raw) == words * 4 and all(map(math.isfinite, layers.values(raw))),
            (key, role),
        )
        if role != "norm":
            require(raw == prior[role], ("observer", key, role))
            width = words // 8
            raw = raw[4 * width * index : 4 * width * (index + 1)]
        data[role] = raw
    require(route == prior[layers.ROUTE], ("observer", key, "route"))
    return ids, {
        "w13": (data["norm"], data[layers.GATE]),
        "w2": (data["ffn_moe_situ"], data["ffn_moe_down"]),
    }


def collect(root, device, baseline, observed, donor, donor_observed):
    """The repeat uses left=donor and right=right of this backend.

    Match all recorded expert rows against LayerProbe on both passes.
    A repeat of the same right-hand intervention is a control for
    changing the preceding request in the trace producer.
    """
    require(device in ("CPU", "MTL0"), device)
    mask = 32767 if device == "CPU" else 31999
    agree(root, "donor", donor, "mix0")
    agree(root, "donor", donor_observed, "left")
    agree(root, "right", donor_observed, "right")
    for label in ("left", "right"):
        agree(root, label, baseline, label)
        agree(root, label, observed, label)
    logs = {}
    for path in (root, observed, donor_observed):
        log = (path / "trace.log").read_text().splitlines()
        require(
            log[-1:] == ["pilot complete"] and log.count("pilot complete") == 1,
            ("trailer", path),
        )
        logs[path] = log

    check, result = [], {}
    for start in STARTS:
        for step in (0, 1):
            label = f"{start}-d{step}"
            if start == "donor":
                prior = layers.read(
                    donor_observed, logs[donor_observed], f"left-d{step}", device, mask
                )
            else:
                prior = layers.read(observed, logs[observed], label, device, mask)
                if start == "right":
                    same = layers.read(
                        donor_observed, logs[donor_observed], label, device, mask
                    )
                    require(same == prior, ("right repeat changed", device, step))
            for slot in SLOTS:
                key = f"{label}-{slot}"
                for role, words in ROLES.items():
                    check.append(f"expert {label} {slot} {role} {device} {4 * words}")
                result[key] = frame(
                    root,
                    key,
                    {
                        r: prior[slot, r]
                        for r in (
                            layers.ROUTE,
                            layers.GATE,
                            "ffn_moe_situ",
                            "ffn_moe_down",
                        )
                    },
                )
    require(
        [r for r in logs[root] if r.startswith("expert ")] == check, "expert coverage"
    )
    pinned_routes(result, device)
    return result


# Independent convention using the *safetensors* payload and physical row
# order. Signed codes count halves. The FP8 scale counts units of 2^-9.
LEVELS = (0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12)
LO, HI = (bytes(LEVELS[(x >> s) & 15] % 256 for x in range(256)) for s in (0, 4))


def decode(codes, scales):
    require(
        len(codes) == 8 * len(scales) and scales and max(scales) < 127, "weight format"
    )
    values = bytearray(2 * len(codes))
    values[::2] = codes.translate(LO)
    values[1::2] = codes.translate(HI)
    factors = [s if s < 8 else (8 + s % 8) << ((s // 8) - 1) for s in scales]
    return values, factors


def row(p, outer):
    """Four lanes in units of 2^-34. Scale the rounded result once."""
    z = rn24(rn24(p[0] + p[1]) + rn24(p[2] + p[3]))
    # Binary64 multiplication here is exact (24 + 24 <= 53 bits).
    # Require the observed positive outer scale range, so all nonzero
    # outcomes, including the final rounded product, are normal.
    require(2.0**-20 <= outer <= 1.0, "expert scale")
    return math.ldexp(z, -34) * outer


def apple(weights_and_scales, raw, outer, fused):
    """Test the arithmetic order of the AArch64 Q8_0 by NVFP4 path.

    32 input words share an absmax and half scale. Each of two 16-value
    dots uses a separate weight scale. An integer dot needs <=16 signed
    bits. The 11-bit by 4-bit scale product is also exact as a float.
    Fuse in four independent lanes and reduce adjacent pairs. Preserve
    the row permutation between the two storage formats.
    """
    width = 2304 if fused else 1152
    require(len(raw) == 4 * width, "projection input")
    x = layers.values(raw)
    groups = []
    for j in range(0, width, 32):
        scale, codes = quantize(x[j : j + 32])
        groups.extend(
            tuple(v * scale for v in half) for half in (codes[:16], codes[16:])
        )
    payload, factors = weights_and_scales
    n = len(groups)
    require(
        len(factors) == 2304 * n and len(payload) == 2304 * width, "projection weights"
    )
    out = []
    blocks = struct.iter_unpack("<16b", payload)
    for i in range(2304):
        p = [0] * 4
        for j, act in enumerate(groups):
            dot = math.sumprod(act, next(blocks))
            p[j % 4] = rn24(p[j % 4] + dot * factors[n * i + j])
        out.append(row(p, outer))
    if fused:
        out = out[::2] + out[1::2]
    return struct.pack("<2304f", *out)


def replay(slices, captures):
    tables = weights.verify(slices)
    for key in ("w13", "w2"):
        name = "gg-" + key + "-outer"
        outer = struct.unpack_from(
            "<f", weights.region(slices, False, name, weights.plan()[name]), 4 * EXPERT
        )[0]
        matrix = decode(*tables[key, EXPERT])
        for label, (_, tensors) in captures.items():
            x, y = tensors[key]
            result = apple(matrix, x, outer, key == "w13")
            require(y == result, ("CPU expert replay", label, key))
        print(
            f"Inkling CPU expert {EXPERT} {key} matched {len(captures)} x 2304 binary32 words"
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("device", choices=("CPU", "MTL0"))
    p.add_argument("root", type=Path)
    p.add_argument("baseline", type=Path)
    p.add_argument("observed", type=Path)
    p.add_argument("donor", type=Path)
    p.add_argument(
        "donor_observed", type=Path, help="layers with donor as left, same right"
    )
    p.add_argument("--slices", type=Path)
    p.add_argument("--batch", type=Path, help="export CPU inputs for native probes")
    a = p.parse_args()
    require(
        not a.batch or a.device == "CPU",
        "only CPU prompt activations in the probe fixture",
    )
    require(bool(a.slices) == (a.device == "CPU"), "slices required only for CPU")
    result = collect(
        a.root, a.device, a.baseline, a.observed, a.donor, a.donor_observed
    )
    print(
        f"Inkling {a.device} expert {EXPERT}: {len(result)} routed frames, paired states and logits"
    )
    if a.device == "CPU":
        replay(a.slices, result)
        if a.batch:
            from ggml_probe import write_inputs

            write_inputs(a.batch, a.slices, result)


if __name__ == "__main__":
    main()
