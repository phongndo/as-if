"""Locate the nearest and farthest mistaken midpoint without host FP.

The archive hash binds the input stream. Each row is in one binade, and
all 8*(253-d) calls represented by it have the same error in ulps.
"""

import argparse
import hashlib
import json
from decimal import Decimal, localcontext
from math import isqrt
from pathlib import Path

import norm_port
from norm_quick import ROW, P, require

BITS = 96


def interval(d, n, k, x):
    """Enclose the *excess* over half an ulp in units of 2^(-BITS-1)."""
    square = ((x * x << (2 * d)) + n * n) << (2 * (BITS - d))
    lo = isqrt(square)
    center = k << BITS
    require(lo * lo < square < (lo + 1) ** 2, "non-strict square bracket")
    return lo - center if lo >= center else center - lo - 1


def describe(score, row, count):
    d, n, k, x = row
    with localcontext() as context:
        context.prec = 100
        error = Decimal(1) / 2 + Decimal(score) / 2 ** (BITS + 1)
    return {
        "d": d,
        "n": n,
        "k": k,
        "x": x,
        "rows": count,
        "calls": count * 8 * (253 - d),
        "excess_floor": score,
        "error_lower": str(error),
    }


def search(table):
    seen = wrong = 0
    winners = {}
    digest = hashlib.sha256()
    with table.open("rb") as f:
        while block := f.read(ROW.size * 65536):
            digest.update(block)
            for row in ROW.iter_unpack(block):
                d, n, k, x = row
                seen += 1
                if not d:
                    continue
                residual = n * n - (((k - x) * (k + x)) << (2 * d))
                if (residual > 0) != (k % 4 == 1):
                    continue
                require(P < k < 2 * P - 1 and residual != 0, "unexpected endpoint")
                wrong += 8 * (253 - d)
                score = interval(*row)
                require(0 < score < 1 << BITS, "excess outside the binade")
                for label, sign in (("nearest", -1), ("farthest", 1)):
                    if label not in winners or sign * score > sign * winners[label][0]:
                        winners[label] = (score, row, 1)
                    elif score == winners[label][0]:
                        _, previous, count = winners[label]
                        a, b, c, y = previous
                        # Resolve all possible ambiguity inside a winning
                        # bucket. Equal squared distances have equal d
                        # since both numerators are odd.
                        require(
                            (a, c) == (d, k)
                            and ((x * x - y * y) << (2 * d)) == b * b - n * n,
                            "refine the score grid",
                        )
                        winners[label] = (score, previous, count + 1)
    require(digest.hexdigest() == norm_port.STREAM, "unreviewed midpoint stream")
    return {
        "rows": seen,
        "wrong_calls": wrong,
        "shift": BITS + 1,
        **{key: describe(*values) for key, values in winners.items()},
    }


def bounds():
    """The full search must reproduce both unique extremizers."""
    result = {}
    for label, row, score in (
        ("nearest", (11, 14680063, 25690109, 25690108), 367640828839585),
        ("farthest", (10, 13271519, 16797375, 16797370), 220949076107728077587),
    ):
        require(interval(*row) == score, f"{label} bound")
        result[label] = describe(score, row, 1)
    return result


def verify(table, calls):
    result = search(table)
    require(
        result["rows"] == calls["rows"]
        and result["wrong_calls"] == calls["wrong"]
        and result["shift"] == 97
        and result.items() >= bounds().items(),
        "wrong extremum or domain size",
    )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    args = parser.parse_args()
    from norm_record import RECORD, read

    calls, _ = read(RECORD)
    print(json.dumps(verify(args.table, calls), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
