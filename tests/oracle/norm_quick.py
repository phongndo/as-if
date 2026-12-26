"""Exercise the norm census at toy precisions and both binary32 sum spacings."""

import argparse
import struct
import subprocess
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import norm_check
import norm_loss

ROW = struct.Struct("<4I")
P = 1 << 24
# Two pairs disagree even when both the wide sum and root are retained.
# Include both types of collision, an odd X, a larger odd leg, subnormal
# scales and both ties at the overflow cut.
EXAMPLES = sorted(
    [
        (0, 16777215, P + 1, 8192),
        # The same pair of binary64 words occurs below, at and above
        # a single binary32 midpoint.
        (11, 11863475, 16777759, 16777758),
        (0, 14803905, 16777759, 7895416),
        (3, 4842529, 16777759, 16766836),
        (0, 9125605, 23726573, 21901452),
        (2, 1288769, P + 1, 16774123),
        (2, 10721527, 23726573, 23574686),
        (2, 1712969, 23726567, 23722702),
        (6, 7363991, 23726567, 23726288),
        (0, 1413631, 2 * P - 1, 33524640),
        (0, 12091519, 2 * P - 1, 31300080),
    ]
)
LIVE_FAULTS = {
    "omit": "missing scale",
    "root": "binary64 root",
    "sum": "binary64 sum",
    "naive": "narrowing",
    "scalar": "scalar correction",
    "vector": "vector correction",
    "reference": "reference kernel",
    "sign": "input order",
    "skip": "missing row",
    "host": "invalid host word",
    "broadcast": "mixed lanes",
    "repeat": "scale order",
    "rotate": "missing rotation",
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def fields(line, prefix, names):
    label, *items = line.split(" ")
    keys = names.split()
    require(label == prefix and len(items) == len(keys), f"{prefix} layout")
    values = {}
    for item, name in zip(items, keys, strict=True):
        left, sep, right = item.partition("=")
        require(left == name and sep and str(int(right)) == right, f"{prefix}.{name}")
        values[name] = int(right)
    return values


def observation(line, name):
    return fields(
        line, name, "lower upper both forced_wrong pairs ambiguous errors minimum"
    )


def native(line):
    return fields(
        line,
        "live",
        "rows calls mixed ties wrong sub overflow host_wrong host_other x y got want",
    )


def exercise(tool, *args, failure=None):
    result = subprocess.run([tool, *map(str, args)], capture_output=True, check=False)
    if failure is not None:
        require(
            result.returncode == 1
            and result.stderr.decode().strip() == f"norm review: {failure}",
            f"{tool} did not reject {failure}",
        )
    else:
        result.check_returncode()
    return result.stdout


def small(cells):
    hits = ties = errors = 0
    for p in range(3, 11):
        expected = norm_check.small(p)
        require(expected and sorted(set(expected)) == expected, "independent search")
        for workers in (1, 3):
            answer = exercise(cells, p, workers)
            require(
                list(ROW.iter_unpack(answer)) == expected,
                f"wrong p={p}, workers={workers}",
            )
        for d, n, k, x in expected:
            hits += 1
            diff = n**2 - ((k**2 - x**2) << (2 * d))
            ties += diff == 0
            errors += diff != 0 and (diff > 0) == (k % 4 == 1)
    return hits, ties, errors


def fixture():
    """Rebuild physical observations literally, without prefix counting."""
    totals = Counter(
        rows=len(EXAMPLES), calls=0, mixed=512, ties=0, wrong=0, sub=0, overflow=0
    )
    groups = {view: defaultdict(list) for view in ("root", "sum")}
    for d, n, k, x in EXAMPLES:
        value = (x**2 << (2 * d)) + n**2
        require(norm_check._midpoint(24, d, value) == k, "bad fixture")
        scale = 4**d
        side = value - k**2 * scale
        upper = side > 0 or (not side and k % 4 == 3)
        # Wide rounded sum in sixteenths. round(Fraction) is nearest-even.
        step = 1 << max(0, value.bit_length() - 53)
        rounded = round(Fraction(value, step)) * step
        for j in range(d + 1, 254):
            groups["sum"][j, 16 * rounded // scale].append((k, upper))
            groups["root"][j, k].append((k, upper))
            totals["calls"] += 8
            totals["ties"] += 8 * (side == 0)
            totals["wrong"] += 8 * (upper != (k % 4 == 3))
            totals["sub"] += 8 * (min(x << d, n) << (j - 1 - d) < 2**23)
            totals["overflow"] += 8 * (j == 253 and k == 2 * P - 1 and upper)
    costs = {}
    for label, table in groups.items():
        cost = dict.fromkeys(
            [
                "lower",
                "upper",
                "both",
                "forced_wrong",
                "pairs",
                "ambiguous",
                "errors",
                "minimum",
            ],
            0,
        )
        for entries in table.values():
            k = entries[0][0]
            require(all(key == k for key, _ in entries), "inconsistent observation")
            hi = sum(up for _, up in entries)
            lo = len(entries) - hi
            wrong = hi if k % 4 == 1 else lo
            cost["errors"] += wrong
            cost["pairs"] += len(entries)
            cost["minimum"] += min(hi, lo)
            if hi and lo:
                cost["both"] += 1
                cost["ambiguous"] += len(entries)
            else:
                cost["upper" if hi else "lower"] += 1
                cost["forced_wrong"] += wrong > 0
        costs[label] = cost
    return dict(totals), costs


def audit(line):
    return fields(
        line,
        "mpfr",
        "rows pairs ties wrong sub overflow below above minus plus x y want",
    )


def check_view(view, path, data, costs, totals):
    path.write_bytes(data)
    require(norm_loss.loss(path) == costs, "streaming collision counts")
    mpfr = view.with_name("norm-mpfr")
    summary = audit(exercise(mpfr, path, 2).decode().strip())
    require(
        summary["pairs"] * 8 == totals["calls"]
        and summary["rows"] == totals["rows"]
        and all(
            summary[k] * 8 == totals[k] for k in ("ties", "wrong", "sub", "overflow")
        ),
        "MPFR fixture",
    )
    output = exercise(view, path).decode().splitlines()
    for label, line in zip(("root", "sum"), output[-2:], strict=True):
        require(observation(line, label) == costs[label], f"{label} collision counts")
    cases = (
        (data[:-1], "record length"),
        (data[: ROW.size] + data, "row order"),
        (data + data, "row order"),
        (ROW.pack(12, 1, P + 1, P), "noncanonical input"),
        (ROW.pack(0, 1, P + 1, P), "outside rounding interval"),
        (ROW.pack(0, 16777215, P + 1, 8191), "noncanonical input"),
    )
    for bad, reason in cases:
        path.write_bytes(bad)
        exercise(view, path, failure=reason)
        exercise(mpfr, path, 2, failure=reason)
        try:
            norm_loss.loss(path)
        except ValueError:
            continue
        raise ValueError(f"stream accepted {reason}")
    path.write_bytes(data)
    return len(cases)


def quick(directory, live):
    data = b"".join(ROW.pack(*item) for item in EXAMPLES)
    totals, costs = fixture()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "pairs.bin"
        if live:
            path.write_bytes(data)
            cross = directory / "norm-cross"
            hits, ties, errors = small(cross)
            omitted = subprocess.run(
                [cross, "10", "1", "omit-last"], capture_output=True, check=False
            )
            require(
                omitted.returncode == 1
                and omitted.stderr == b"norm-cross: missing candidate\n",
                "cross-check accepted a skipped miss",
            )
            print(
                f"Norm cross-check matched {hits} hits, {ties} ties and {errors} errors"
            )
            tool = directory / "norm-live"
            result = native(exercise(tool, path, 2).decode().strip())
            require(totals.items() <= result.items(), "wrong live totals")
            for name, reason in LIVE_FAULTS.items():
                exercise(tool, path, 2, name, failure=reason)
            print(
                f"Norm kernels checked {totals['calls']} calls plus {result['mixed']} mixed lanes and rejected {len(LIVE_FAULTS)} faults"
            )
        else:
            hits, ties, errors = small(directory / "norm-cells")
            failures = check_view(directory / "norm-view", path, data, costs, totals)
            print(
                f"Norm census matched {hits} hits, {ties} ties and {errors} errors at precisions 3 to 10"
            )
            print(f"Norm readers and MPFR rejected {failures} malformed tables")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", action="store_true")
    quick(Path("build"), parser.parse_args().live)
