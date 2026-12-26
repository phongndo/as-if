"""Check the repeated M5 Pro acquisitions using only saved words and Python.

The gap sweep selected a candidate boundary. The last experiment moves that
word around a reduction tree. Reconstruct the tree a second way, by finding
which of the three active lanes meet first. Report all disagreements.
"""

import re
import sys
from collections import Counter, defaultdict
from datetime import datetime
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path.cwd()))
from tests.cross import binary32 as fp
from tests.observations import apple, apple_bounds, apple_layout, gaps_record
from tests.observations.apple import require

ROOT = Path("tests/observations/evidence")


def timestamp(utc):
    return datetime.strptime(utc, "%Y-%m-%dT%H:%M:%SZ")


def repeated(title):
    records = []
    times = []
    for suffix in ("", "-repeat"):
        path = ROOT / f"{title}-m5{suffix}.json"
        data = path.read_bytes()
        record = apple.read_json(data)
        records.append(record)
        print(f"{path.name} sha256={apple.digest(data)}")
        keys = ("start", "end") if title == "gaps" else ("utc",)
        times.extend(timestamp(record[k]) for k in keys)
    require(times == sorted(set(times)), "reversed or identical acquisition timestamps")
    a, b = ({k: v for k, v in r.items() if k not in keys} for r in records)
    require(apple.same(a, b), "repeat changed a non-clock field")
    return records[0]


def decode(name, data, n):
    if name.endswith(".edges"):
        return apple.decode(data, len(apple.EDGES))
    width = apple.INPUT.size if name == "flash.rows" else apple.ROW.size
    stream = apple.decode(data, n)
    require(len(stream) == width * n, "trace shape")
    raw = bytearray(len(stream))
    for i in range(width):
        raw[i::width] = stream[i * n : i * n + n]
    return bytes(raw)


def maxima(words):
    top = max(words)
    return tuple(i for i, x in enumerate(words) if x == top)


def boundary_weights(record, cut):
    # Read the exact weight words at the run endpoints. The class below
    # prevOne alone would not identify the second predecessor.
    weights = {}
    for line in record["stdout"]:
        if line.startswith("run "):
            lo, hi, _, first, _, _, last, _, _ = gaps_record.parse(
                line, "run", "xxdxxxxxx"
            )
            for g, w in ((lo, first), (hi - 1, last)):
                if cut <= g <= cut + 2:
                    require(weights.setdefault(g, w) == w, "conflicting gap endpoint")
    require(len(weights) == 3, "missing gap endpoint")
    return weights


def challenge_cut(runs, strided):
    # Substitute the ideal exponential's unit cutoff in every proposed
    # mask. Keep the recorded Flash comparisons and the true lane stride.
    end = apple.exact.G0 + 1
    trial = []
    for r in runs:
        if r.start < end:
            trial.append(gaps_record.Run(r.start, min(end, r.stop), r.symbol | 16))
        if r.stop > end:
            trial.append(gaps_record.Run(max(end, r.start), r.stop, r.symbol & ~16))
    c, _ = gaps_record.replay(trial, strided, gaps_record.ROWS, end - 1)
    require(c["cut_diff"] == 0, "wrong substituted cutoff")
    name = "stride" if strided else "packed"
    print(
        f"Flash {name} offline RN unit cutoff mismatches masks={c['maximum_mask_diff']} indices={c['winner_diff']}"
    )


def flash_errors(counts, flash, reference, cut):
    """Compare the unchanged kernel with two ideal normalizations. Apply
    the proposed cutoff and its two neighboring words to ideal RN shifts.
    An exact fit alone does not show a panel distinguishes the cutoff.
    """
    require(all(x <= fp.ONE for x in flash), "invalid Flash probability")
    top = maxima(flash)
    counts["rows"] += 1
    gaps = tuple(x & fp.MASK for x in reference[2:18])
    for name, threshold in (("cut", cut), ("cut-1", cut - 1), ("cut+1", cut + 1)):
        candidate = tuple(i for i, x in enumerate(gaps) if x <= threshold)
        counts[f"offline_{name}_masks"] += candidate != top
        counts[f"offline_{name}_indices"] += candidate[0] != top[0]
    for method, words in (("direct", reference[36:52]), ("scaled", reference[52:68])):
        expected = maxima(words)
        counts[f"RN_{method}_words"] += sum(
            x != y for x, y in zip(flash, words, strict=True)
        )
        counts[f"RN_{method}_masks"] += top != expected
        counts[f"RN_{method}_indices"] += top[0] != expected[0]
    counts["RN_direct_vs_scaled_indices"] += reference[68] != reference[69]


def describe_flash(name, counts):
    fields = " ".join(f"{k}={v}" for k, v in counts.items() if k != "rows")
    print(f"Flash {name} rows={counts['rows']} mismatches {fields}")
    require(
        counts["offline_cut_masks"] == counts["offline_cut_indices"] == 0,
        "offline calibration disagrees with the retained Flash masks",
    )


def pilot_controls(baseline, references, cut):
    table = apple.unpack_rows(baseline, len(references))
    predecessors = Counter()
    for port in apple.ROWS:
        predecessors[port] = sum(
            t[18:34].count(fp.ONE - 1) for t in table[f"{port}.rows"]
        )
    print(
        "Pilot predecessor weights",
        " ".join(f"{p}={predecessors[p]}" for p in apple.ROWS),
    )
    counts = Counter()
    for flash, t in zip(table["flash.rows"], references.values(), strict=True):
        flash_errors(counts, flash, t, cut)
    describe_flash("pilot", counts)

    # prevOne * 2^-126 lies exactly halfway between the largest subnormal
    # and the smallest normal. Ties to even choose the normal.
    d = 0x7E800000
    i = apple.EDGES.index(d)
    ideal = apple.edges(d)
    metal = table["metal.edges"][i]
    require(
        ideal == table["neon.edges"][i] == (d, 0x00800000, 0x00800000, 0x00800000)
        and metal == (d, 0x00800000, 0, 0),
        "smallest normal midpoint",
    )
    print(
        f"D=2^126 reciprocal={metal[1]:08x} prevOne direct,scaled "
        f"RN={ideal[2]:08x},{ideal[3]:08x} Metal={metal[2]:08x},{metal[3]:08x}"
    )


def placement_trace(index, x, positions, w):
    """The tree pairs lanes 8 apart, then 4, 2, 1. Of three nonzero
    contributions exactly one pair agrees on more low position bits.
    """

    def common(pair):
        a, b = pair
        return (a ^ b) & -(a ^ b)

    pairs = sorted(combinations(positions, 2), key=common)
    require(common(pairs[1]) < common(pairs[2]), "ambiguous first addition")
    i, j = pairs[-1]
    k = sum(positions) - i - j
    d = fp.add(fp.add(w[i], w[j]), w[k])
    r = fp.divide(fp.ONE, d)
    direct = tuple(fp.divide(a, d) for a in w)
    scaled = tuple(fp.mul(a, r) for a in w)
    return (
        index,
        0,
        *x,
        *w,
        d,
        r,
        *direct,
        *scaled,
        direct.index(max(direct)),
        scaled.index(max(scaled)),
    )


def valid_trace(index, t):
    # Match the pilot's structural checks before comparing arithmetic. All
    # placement logits are finite in [-128,0], so no shift can overflow.
    direct, scaled = t[36:52], t[52:68]
    return (
        t[0] == index
        and (t[1] & fp.MASK) < fp.INF
        and all(z == 0 or fp.SIGN <= z < (fp.SIGN | fp.INF) for z in t[2:18])
        and 0 < max(t[18:34]) <= fp.ONE
        and 0 < t[34] < fp.INF
        and 0 < t[35] <= fp.ONE
        and 0 < max(direct) <= fp.ONE
        and 0 < max(scaled) <= fp.ONE
        and (direct.index(max(direct)), scaled.index(max(scaled))) == t[68:]
    )


def trace_controls(t):
    # These corruptions leave the stored output probabilities unchanged.
    require(valid_trace(0, t), "invalid initial placement trace")
    for i, v in ((1, 0xFFFFFFFF), (2, 1), (18, fp.ONE + 1), (34, 0), (35, fp.INF)):
        changed = (*t[:i], v, *t[i + 1 :])
        require(not valid_trace(0, changed), f"accepted damaged placement field {i}")


def placements(record, pilot, baseline, cut, weights):
    cases = list(apple_layout.cases())
    n = len(cases)
    inputs = b"".join(apple_layout.rows())
    shared = ("commands", "executable_sha256", "environment", "sweeps")
    require(
        set(record) == (set(pilot) - {"summary"}) | {"input_sha256", "traces"}
        and record["schema"] == "apple-layout-1"
        and re.fullmatch("[0-9a-f]{40}", record["revision"])
        and record["sources"] == apple_layout.sources()
        and record["input_sha256"] == apple.digest(inputs)
        and apple.same(record["device"], pilot["device"] | {"rows": n})
        and all(apple.same(record[k], pilot[k]) for k in shared),
        "layout evidence provenance",
    )
    raw = {k: decode(k, v, n) for k, v in record["data"].items()}
    require(
        record["traces"] == {k: apple.digest(v) for k, v in raw.items()},
        "layout trace integrity",
    )
    table = apple.unpack_rows(raw, n)
    trace_controls(table["metal.rows"][0])
    for p in apple.PORTS:
        key = f"{p}.edges"
        require(raw[key] == baseline[key], "changed denominator controls")

    require(
        len(set(cases)) == n == 3 * (16 * 15 * 14 + 2 * 6),
        "coverage of ordered placements",
    )
    histogram = Counter()
    counts = Counter()
    errors = defaultdict(Counter)
    selected = []
    boundary = defaultdict(set)
    for idx, ((values, positions), x) in enumerate(
        zip(cases, apple.INPUT.iter_unpack(inputs), strict=True)
    ):
        gap, zero, tail = values
        i, j, k = positions
        require(
            (x[i], x[j], x[k]) == values and zero == 0 and x.count(0xC3000000) == 13,
            "placement input",
        )
        rn = tuple(apple.exact.weight(v & fp.MASK) for v in x)
        require(sum(a != 0 for a in rn) == 3, "expected three contributions")
        observed = list(rn)
        # Prediction from the gap runs only for the three boundary words.
        # Test the other two contributions against RN independently.
        observed[i] = weights[gap & fp.MASK]
        reference = placement_trace(idx, x, positions, rn)
        predicted = (
            reference
            if observed[i] == rn[i]
            else placement_trace(idx, x, positions, tuple(observed))
        )
        for port in apple.ROWS:
            actual = table[f"{port}.rows"][idx]
            require(
                valid_trace(idx, actual), f"invalid {port} placement trace at {idx}"
            )
            target = predicted if port == "builtin" else reference
            counts[f"{port}_trace"] += actual != target
        b = table["builtin.rows"][idx]
        flash = table["flash.rows"][idx]
        boundary[gap & fp.MASK].add(b[18 + i])
        flash_errors(errors[gap], flash, reference, cut)
        counts["flash_vs_builtin_scaled_rows"] += flash != b[52:68]
        counts["flash_vs_builtin_scaled_indices"] += flash.index(max(flash)) != b[69]
        counts["builtin_vs_RN_direct_indices"] += b[68] != reference[68]
        counts["builtin_vs_RN_scaled_indices"] += b[69] != reference[69]
        if gap == apple_layout.SINGLETON:
            selected.append((positions, reference))
            counts["selected"] += 1
            counts["selected_builtin_switches"] += b[68] != b[69]
            histogram[tail, b[34], b[36 + i] == b[36 + j], b[68] != b[69]] += 1
        else:
            counts["adjacent"] += 1
            counts["adjacent_builtin_switches"] += b[68] != b[69]
    print("Layout", " ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    total = Counter()
    for gap, stats in sorted(errors.items()):
        describe_flash(f"gap={gap & fp.MASK:08x}", stats)
        total.update(stats)
    describe_flash("placements", total)
    apple_bounds.direct_errors(selected)
    apple_bounds.base_change(apple_layout.SINGLETON & fp.MASK, boundary)
    for (tail, d, tie, switch), count in sorted(histogram.items()):
        print(
            f"tail={tail:08x} D={d:08x} tie={int(tie)} switch={int(switch)} rows={count}"
        )


def main():
    pilot = repeated("apple")
    rows, references, baseline = apple.check(pilot)
    print(
        f"{pilot['device']['gpu']} pilot rows={len(rows)} distinct={len(set(rows.values()))}"
    )
    for port in apple.PORTS:
        require(
            apple.same(pilot["sweeps"][port], apple.clean_sweep()),
            f"{port} normalizer sweep changed",
        )
    print(
        f"NEON and Metal denominators={apple.UNIT} direct ties={apple.TIES} scaled ties=0 sha256={apple.REFERENCE}"
    )
    print(
        "Observed differences",
        " ".join(
            f"{k}={v}"
            for k, v in sorted(pilot["summary"]["results"]["differences"].items())
            if v
        ),
    )
    record = repeated("gaps")
    gpu, cut, layouts = gaps_record.check(record)
    require(
        record["environment"] == pilot["environment"] and gpu == pilot["device"]["gpu"],
        "different Apple hardware",
    )
    gaps_record.describe(record)
    # Link the follow-up to a single observed exceptional magnitude, not
    # just the calibrated cutoff or the total predecessor count.
    singleton = apple_layout.SINGLETON & fp.MASK
    require(cut + 1 == singleton, "calibration and selected magnitude")
    for strided, (runs, _) in enumerate(layouts):
        require(
            [r for r in runs if r.weight == 1]
            == [gaps_record.Run(singleton, singleton + 1, 1)],
            "predecessor interval",
        )
        challenge_cut(runs, strided)
    pilot_controls(baseline, references, cut)
    placements(repeated("layout"), pilot, baseline, cut, boundary_weights(record, cut))


if __name__ == "__main__":
    main()
