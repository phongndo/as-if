"""Reconstruct the Inkling width, cache and observer experiments from raw captures.

Default mode verifies the historical receipt. --measure prints an untrusted
measurement, for example from a new runtime. Neither mode writes the receipt.
"""

import argparse
import json
import struct
from pathlib import Path

import carry
import controls
import experts
import layers
import project
from capture import CHOICES, VOCAB, Run, compare, finite
from state import VISITS, layout, mix, require

SIDES = ("left", "right")
DECODE = ("d0", "d1")
STEPS = ("p", *DECODE)


def groups(run):
    classes = {}
    for i in range(1, 17):
        classes.setdefault(run.data(f"width{i}"), []).append(i)
    return list(classes.values())


def head(tap):
    """Trace the width effect, comparing complete retained tensors up to the gather."""
    records = []
    for label in ("taplast", "tapall"):
        files = {
            int(p.stem.split("node")[1])
            for p in tap.directory.glob(label + "-node*.f32")
        }
        nodes = {}
        for row in tap.lines("node"):
            _, graph, idx, *desc = row.split()
            i = int(idx)
            if graph == label and i in files:
                require(i not in nodes and desc[1] == "f32", row)
                nodes[i] = desc
        require(list(nodes) == sorted(files) and len(nodes) == 61, "capture coverage")
        width = 1 if label == "taplast" else 16
        for i, op in enumerate(
            ("GET_ROWS", "MUL_MAT", "SCALE", "TANH", "SCALE"), 11157
        ):
            desc = nodes[i]
            size = 2304 if i == 11157 else 201024
            require(
                desc[0] == op
                and desc[3:7] == [str(size), str(width), "1", "1"]
                and desc[-1] == tap.device,
                (i, desc),
            )
            if i == 11158:
                require(
                    desc[7:9] == ["output.weight", "result_norm"], "projection identity"
                )
        capture = {}
        for i in files:
            buf = tap.raw(f"{label}-node{i}.f32")
            if i >= 11157:
                finite(buf, 2304 * width if i == 11157 else 201024)
                if i == 11157:
                    buf = buf[-4 * 2304 :]
            else:
                finite(buf, len(buf) // 4)
                require(buf, "empty tensor")
            capture[i] = buf
        require(
            capture[11161][: VOCAB * 4] == tap.data(label + "-p"), "last row vs logits"
        )
        records.append(capture)
    a, b = records
    require(a.keys() == b.keys(), "node mismatch")
    return [i for i in sorted(a) if a[i] != b[i]]


def width(runs, own):
    tap, base, swap, sweep = (runs[i] for i in (5, 7, 8, 9))
    for policy in ("last", "all"):
        for run, label in (
            (tap, policy),
            (swap, policy),
            (swap, "wideall" if policy == "all" else "wide"),
        ):
            for k in STEPS:
                require(
                    run.data(f"{label}-{k}") == base.data(f"{policy}-{k}"), (label, k)
                )
            require(run.state(label + "-d1") == base.state(policy + "-d1"), label)
            require(run.state(label + "-p") == base.state("last-p"), label)
            if policy == "all":
                for q in range(15):
                    require(
                        run.data(f"{label}-q{q}") == base.data(f"all-q{q}"), (label, q)
                    )
        for run, observer in ((tap, "tap"), (swap, "list")):
            label = observer + policy + "-p"
            require(
                run.data(label) == base.data(policy + "-p")
                and run.state(label) == base.state("last-p"),
                label,
            )
    for k in STEPS:
        require(base.data("last-" + k) == base.data("repeat-" + k), ("repeat", k))
    for k in ("p", "d1"):
        require(
            base.state("last-" + k)
            == base.state("repeat-" + k)
            == base.state("all-" + k),
            k,
        )
    for k in DECODE:
        require(base.data("last-" + k) == base.data("all-" + k), k)
        require(base.data("last-" + k) == swap.data("same-" + k), k)
    for i in range(1, 17):
        require(sweep.state(f"width{i}") == base.state("last-p"), i)
    for i, name in ((1, "last"), (16, "all")):
        require(sweep.data(f"width{i}") == base.data(name + "-p"), name)
    for tag, mask in (("same", own), ("other", 7 - own)):
        swap.same(tag, runs[6], "mix" + str(mask))
    require(base.state("last-d1") == swap.state("same-d1"), "same")
    return {
        "width_groups": groups(sweep),
        "changed_nodes": head(tap),
        "prefill": compare(base.data("last-p"), base.data("all-p")),
        "chunks": {
            policy: {
                "states_equal": [
                    base.state(policy + "-" + k) == base.state("last-" + k)
                    for k in ("p", "d1")
                ],
                **{
                    k: compare(base.data("last-" + k), base.data(policy + "-" + k))
                    for k in STEPS
                },
            }
            for policy in ("serial", "split")
        },
    }


def search(rows, top, length):
    """Reconstruct the actual bracket including the two final reverse repeats."""
    seen = {}
    pending = list(reversed(rows))

    def test(pos, label):
        require(pending and pending.pop() == f"step {label} {pos} of {length}", label)
        require(top[label + "-d0"] == 22 and top[label + "-d1"] in CHOICES, label)
        if label.startswith("probe"):
            require(pos not in seen, "duplicate probe")
            seen[pos] = label
        return top[label + "-d1"] == 198

    lo, hi = 0, length
    require(hi > 0 and test(lo, "probe0") and not test(hi, "probe1"), "endpoints")
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if test(mid, f"probe{len(seen)}"):
            lo = mid
        else:
            hi = mid
    require(not test(hi, "right") and test(lo, "left") and not pending, "final pair")
    return lo, seen


def boundary(run, prefixes, pair, masks):
    offset, index, length = controls.walk(prefixes, pair)
    lo, seen = search(run.lines("step"), run.top, length)
    require(index == lo, "off-path bracket")
    for k in DECODE:
        for step, mask in ((0, "mix0"), (length, "mix2")):
            require(
                run.data(f"{seen[step]}-{k}") == masks.data(f"{mask}-{k}"),
                "path endpoint",
            )
        for i, side in enumerate(SIDES):
            require(
                run.data(f"{side}-{k}") == run.data(f"{seen[lo + i]}-{k}"),
                "boundary repeat",
            )
    return {
        "path": length,
        "left": lo,
        "offset": offset,
        "coordinate": controls.coordinate(pair[0], offset),
        "words": [f"{struct.unpack_from('<H', buf, offset)[0]:04x}" for buf in pair],
        "gaps": [run.gap(s + "-d1") for s in SIDES],
        **{k: compare(*[run.data(s + "-" + k) for s in SIDES]) for k in DECODE},
    }


def swaps(runs, prefixes, controls_in, index):
    natural, edited = runs[6], runs[11]
    for i in range(8):
        require(natural.state(f"mix{i}-reload") == mix(*prefixes, i), ("mask", i))
        require(edited.state(f"mix{i}-reload") == controls_in[i], ("control", i))
        for run in (natural, edited):
            require(run.top[f"mix{i}-d0"] == 22, i)
    for i, side in enumerate(SIDES):
        edited.same(f"mix{2 * index + i}", runs[10], side)
    perturb = {}
    for i in range(4, 8):
        ref = "mix0" if i < 6 else "mix7"
        for k in DECODE:
            a, b = f"{ref}-{k}", f"mix{i}-{k}"
            x, y = natural.state(a), edited.state(b)
            # The same transposed V coordinate has a new byte offset at each length.
            slot, lane, pos = controls.coordinate(
                prefixes[0], controls.location(prefixes[(i - 4) // 2], controls_in[i])
            )
            n = 17 if k == "d0" else 18
            span = layout(x, n)["V", slot]
            here = span.start + 2 * (n * lane + pos)
            h = struct.unpack_from("<H", x, here)[0]
            expected = (
                x[:here] + struct.pack("<H", controls.successor(h)) + x[here + 2 :]
            )
            perturb[b] = dict(
                compare(natural.data(a), edited.data(b)), only_edit=(expected == y)
            )
    return {
        "gaps": [natural.gap(f"mix{i}-d1") for i in range(8)],
        "controls": [edited.gap(f"mix{i}-d1") for i in range(8)],
        "donor_edits": perturb,
    }


def routes(a, b):
    """Use consumed IDs even if observing the sort itself would change the graph."""
    require(all((slot, layers.ROUTE) in a for slot in VISITS), "missing consumed IDs")
    changed = layers.changed(a, b)
    membership, permutation = [], []
    for item in changed:
        if item[1] != layers.ROUTE:
            continue
        slot, _, _, x, y = item
        if set(x) == set(y):
            permutation.append(slot)
        else:
            membership.append([slot, sorted(set(x) - set(y)), sorted(set(y) - set(x))])
    return {
        "first": changed[0] if changed else None,
        "set": membership,
        "order_only": permutation,
    }


def observe(runs):
    base, all_roles, survey, instrumented = (runs[i] for i in (10, 12, 13, 15))
    metal = base.device == "MTL0"
    mask = 31999 if metal else layers.ALL
    for side in SIDES:
        instrumented.same(side, base, side)
        if metal:
            runs[14].same(side, base, side)
            require(
                all_roles.state(side + "-reload") == base.state(side + "-reload"), side
            )
            for k in DECODE:
                label = side + "-" + k
                require(
                    all_roles.data(label) != base.data(label)
                    and all_roles.state(label) != base.state(label),
                    "unexpected equality",
                )
        else:
            all_roles.same(side, base, side)

    cuts = {
        "inert": 0,
        **{k: 1 << i for i, k in enumerate(layers.ROLES)},
        "cuts": layers.ALL,
    }
    require(
        survey.lines("observe")
        == [
            f"observe {name}-{step} mask={m} read=0"
            for name, m in cuts.items()
            for step in DECODE
        ],
        "cut coverage",
    )
    survey.same("plain", base, "left")
    changed = []
    for label, m in cuts.items():
        if metal and m & (layers.ALL ^ mask):
            ref = all_roles
            changed.append(label)
        else:
            ref = base
        survey.same(label, ref, "left")
    frames = {}
    for k in DECODE:
        a, b = (
            layers.read(
                instrumented.directory,
                instrumented.rows,
                side + "-" + k,
                base.device,
                mask,
            )
            for side in SIDES
        )
        frames[k] = routes(a, b)
    return {"cuts_changed": changed, **frames}


def projections(runs):
    run = runs[16]
    desc = "CPU_REPACK" if run.device == "CPU" else "MTL0_Mapped"
    names = [("left", 11, 0), ("right", 11, 1), ("donor", 6, 0), ("edit", 11, 4)]
    require(
        run.lines("projection")
        == [
            f"projection {label}-{k} blk.10.attn_output.weight q8_0 {desc}"
            for label, _, _ in names
            for k in DECODE
        ],
        "projection order",
    )
    for label, i, m in names:
        run.same(label, runs[i], "mix" + str(m))
        for k in DECODE:
            for name, n in (("gate", 3072), ("project", 2304)):
                finite(run.raw(f"{label}-{k}-{name}.f32"), n)


def second_step(base, run):
    """Factorial intervention at position 17 with fresh decoder contexts."""
    for i, side in ((0, "left"), (15, "right")):
        for label in (f"carry{i}", f"carry{i}-repeat"):
            require(
                run.data(label + "-d1") == base.data(side + "-d1"), ("restart", label)
            )
            for k in DECODE:
                require(
                    run.state(label + "-" + k) == base.state(side + "-" + k),
                    ("restart", label, k),
                )

    x, y = (base.state(s + "-reload") for s in SIDES)
    slot, lane, pos = controls.coordinate(x, controls.location(x, y))
    info = {
        "gaps": [],
        "toggle_x_changed": [],
        "toggle_x_state_only": [],
        "distinct_inputs": 0,
    }
    inputs = set()
    for i, frame in zip(range(16), carry.frames(base.directory), strict=True):
        require(run.state(f"carry{i}-d0") == frame, ("wrong intervention", i))
        inputs.add(frame)
        info["gaps"].append(run.gap(f"carry{i}-d1"))
        if i >= 8:
            a, b = f"carry{i - 8}-d1", f"carry{i}-d1"
            c = compare(run.data(a), run.data(b))
            info["toggle_x_changed"].append(c["changed"])
            before, after = run.state(a), run.state(b)
            j = layout(before, 18)["V", slot].start + 2 * (18 * lane + pos)
            old = struct.unpack_from("<H", before, j)[0]
            expected = (
                before[:j]
                + struct.pack("<H", controls.successor(old))
                + before[j + 2 :]
            )
            info["toggle_x_state_only"].append(after == expected)
    info["distinct_inputs"] = len(inputs)
    require(len(inputs) == 16, "degenerate factorial design")
    return info


def reconstruct(root):
    devices = {"cpu": "CPU", "metal": "MTL0"}
    archive = {
        eng: {
            i: Run(root / f"ink-{eng}{i:02}", dev)
            for i in (*range(5, 17), 17 if eng == "cpu" else 18, 20, 21)
            if i != 14 or eng == "metal"
        }
        for eng, dev in devices.items()
    }
    prefixes = [runs[7].state("last-p") for runs in archive.values()]
    pairs = [
        [runs[10].state(side + "-reload") for side in SIDES]
        for runs in archive.values()
    ]
    interventions = list(controls.controls(prefixes, pairs))
    result = {}
    for index, (eng, runs) in enumerate(archive.items()):
        result[eng] = {
            "files": {str(i): run.pin for i, run in runs.items()},
            "width": width(runs, 7 * index),
            "walk": boundary(runs[10], prefixes, pairs[index], runs[6]),
            "swaps": swaps(runs, prefixes, interventions, index),
            "observer": observe(runs),
            "carry": second_step(runs[10], runs[21]),
        }
        projections(runs)
        experts.collect(
            runs[17 + index].directory,
            devices[eng],
            runs[10].directory,
            runs[15].directory,
            runs[6].directory,
            runs[20].directory,
        )
    cpu, metal = archive.values()
    result["projection"] = project.replay(
        cpu[16].directory, (root / "wo10.bin").read_bytes()
    )
    result["cross"] = {
        k: compare(cpu[7].data("last-" + k), metal[7].data("last-" + k)) for k in STEPS
    }
    result["cross"]["cache"] = {}
    for k, n in (("p", 16), ("d1", 18)):
        a, b = (run[7].state("last-" + k) for run in (cpu, metal))
        spans = layout(a, n)
        result["cross"]["cache"][k] = {
            kind: sum(
                a[span] != b[span]
                for (group, _), span in spans.items()
                if group == kind
            )
            for kind in "KVR"
        }
    return result


def serialize(result):
    return json.dumps(result, sort_keys=True, allow_nan=False, indent=2) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--measure", action="store_true")
    args = parser.parse_args()
    record = serialize(reconstruct(args.root))
    if args.measure:
        print(record, end="")
    else:
        require(
            record == Path(__file__).with_name("study.json").read_text(),
            "capture or metric changed, inspect --measure before drawing conclusions",
        )
        print(
            "M5 Pro Inkling archive matched both devices, width, walks, cache, expert observers and CPU projection"
        )


if __name__ == "__main__":
    main()
