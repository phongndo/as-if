"""Review the recorded binary32 norm census without a build.

The record binds two byte-identical streams, independent counts and raw
summaries. This reader checks their agreement and the individual witnesses.
To regenerate the streams themselves run make norm-cells-full.
"""

import argparse
import hashlib
import json
import re
from collections import Counter
from datetime import UTC, datetime
from fractions import Fraction
from math import isqrt
from pathlib import Path

import norm_check
import norm_loss
import norm_port as port
import norm_quick as quick
import norm_run as run
from scalar_words import require
from second_midpoints import INF, bracket, nearest, units
from sweep_record import unique

RECORD = run.BASE / "evidence/norm-cells.json"
ARCHIVE = "e8c844569c722668415caffb00890ac3714030b32223d5f4ea43216959eccd75"
P = 1 << 24
KEYS = {
    "started",
    "finished",
    "revision",
    "cpu",
    "jobs",
    "compiler",
    "cxx",
    "flint",
    "mpfr",
    "audit",
    "libm",
    "glibc",
    "python",
    "build",
    "libraries",
    "sources",
    "binaries",
    "census",
    "cross",
    "table_sha256",
    "table_bytes",
    "view",
    "live",
    "independent",
}
PORTS = {
    "Darwin-arm64": (
        "norm-apple.json",
        "2e31b2360fd831d53808dcea515735f848ebe6267963a187d604fae345466cca",
    ),
    "Linux-x86_64": (
        "norm-linux.json",
        "d42b82a63f61fda9bbeba2312d11f46de6f8235816f4bf9489f65a4b92d61ce0",
    ),
}
GROUP = "d high even side offset rows odd larger sub overflow sx sn sk x n k"


def match(value, pattern):
    return type(value) is str and re.fullmatch(pattern, value) is not None


def digest(value):
    return match(value, r"[0-9a-f]{64}")


def instant(text):
    t = datetime.fromisoformat(text)
    require(
        t.tzinfo == UTC and text == t.isoformat(timespec="microseconds"),
        "UTC timestamp",
    )
    return t


def metadata(record):
    require(type(record) is dict and record.keys() == KEYS, "norm fields")
    require(instant(record["started"]) < instant(record["finished"]), "clock order")
    require(type(record["jobs"]) is int and 1 <= record["jobs"] <= 256, "worker count")
    require(
        record["sources"] == run.sources(), "norm source changed, repeat the census"
    )
    require(match(record["revision"], r"[0-9a-f]{40}"), "revision")
    require(match(record["cpu"], r"\S[ -~]+"), "processor")
    require(
        record["compiler"] == record["cxx"]
        and match(record["compiler"], r"clang version \d+\.\d+\.\d+"),
        "compiler",
    )
    for key in ("python", "flint", "mpfr"):
        require(match(record[key], r"\d+\.\d+\.\d+"), key)
    require(match(record["glibc"], r"glibc \d+\.\d+"), "libc")
    host = record["libm"]
    require(
        type(host) is dict
        and host.keys() == {"path", "sha256"}
        and match(host["path"], r"/\S+/libm\.so\.6")
        and digest(host["sha256"]),
        "host libm",
    )
    libs = record["libraries"]
    require(
        type(libs) is list
        and "-lflint" in libs
        and "-lmpfr" in libs
        and all(match(arg, r"-([IL]/[^ @]+|l(flint|mpfr|gmp))") for arg in libs)
        and record["build"] == run.commands(libs),
        "build commands",
    )
    programs = record["binaries"]
    require(
        type(programs) is dict
        and programs.keys() == set(run.FILES)
        and all(map(digest, programs.values()))
        and len(set(programs.values())) == len(programs),
        "executable identities",
    )
    require(digest(record["table_sha256"]), "stream identity")


def categories():
    # d=2 and 3 have only one small residue, +1. The position of
    # the rounded sum switches when the denominator increases.
    for d in (0, *range(2, 12)):
        for high in (0, 1):
            for even in (0, 1):
                if d == 0:
                    yield d, high, even, 0, 0
                elif d < 4:
                    yield d, high, even, 1, int(not high and d == 2)
                else:
                    for side in (-1, 1):
                        for offset in sorted([0, side]) if not high else [0]:
                            yield d, high, even, side, offset


def classify(d, n, k, x):
    up, central = norm_loss._observe(d, n, k, x)
    delta = (x * x - k * k) * 4**d + n * n
    side = (delta > 0) - (delta < 0)
    even = k % 4 == 1
    require(up == (side > 0 or (side == 0 and not even)), "wrong rounding direction")
    return d, int(k * k > 2**49), int(even), side, 0 if central else side


def group(line, expected):
    g = quick.fields(line, "group", GROUP)
    key = tuple(g[name] for name in ("d", "high", "even", "side", "offset"))
    require(key == expected, "missing or unordered group")
    d, high, _, _, _ = expected
    x, n, k = (g[name] for name in ("x", "n", "k"))
    require(classify(d, n, k, x) == key, "wrong witness")
    size = g["rows"]
    require(
        0 < size <= P
        and 0 <= g["odd"] <= size
        and 0 <= g["larger"] <= size
        and 0 <= g["sub"] <= 23 * size
        and 0 <= g["overflow"] <= size,
        "group counts",
    )
    require((not d or not g["larger"]) and (d or not g["odd"]), "leg orientation")
    require(not g["overflow"] or (high and not d and not g["even"]), "overflow class")
    require(
        n * size <= g["sn"] <= n + (P - 1) * (size - 1)
        and x + size - 1 <= g["sx"] <= x + (2 * P - 2) * (size - 1)
        and k + (P + 1) * (size - 1) <= g["sk"] <= k + (2 * P - 1) * (size - 1)
        and g["sn"] % 2 == size % 2
        and g["sx"] % 2 == g["odd"] % 2
        and g["sk"] % 4 == size * (1 if g["even"] else 3) % 4,
        "group moments",
    )
    return g


def summarize(lines):
    totals = Counter()
    for expected in categories():
        g = group(next(lines), expected)
        d, _, even, side, offset = expected
        size = g["rows"]
        pairs = size * (253 - d)
        wrong = side != 0 and (side > 0) == bool(even)
        totals["below"] += pairs * (side < 0)
        totals["above"] += pairs * (side > 0)
        totals["minus"] += pairs * (offset < 0)
        totals["plus"] += pairs * (offset > 0)
        totals["rows"] += size
        totals["pairs"] += pairs
        totals["wrong"] += wrong * pairs
        totals["overflow"] += g["overflow"]
        totals["sub"] += g["sub"]
        if d == 0:
            totals["ties"] += pairs
            totals["larger"] += g["larger"]
        if d == 11:
            totals["last"] += size
            totals["too_low"] += size * (wrong and side > 0)
            totals["too_high"] += size * (wrong and side < 0)
    gaps = Counter()
    for bits in range(13):
        row = quick.fields(next(lines), "gap", "bits ties other wrong")
        require(
            row["bits"] == bits
            and row["ties"] > 0
            and 0 <= row["wrong"] <= row["other"]
            and (row["other"] > 0) == (bits >= 2),
            "exponent gap",
        )
        gaps.update(row)
    require(
        gaps["ties"] == totals["ties"]
        and gaps["other"] + gaps["ties"] == totals["pairs"]
        and gaps["wrong"] == totals["wrong"],
        "gap reconciliation",
    )
    ks = set()
    for side in (-1, 0, 1):
        r = quick.fields(next(lines), "collision", "k side x n d")
        ks.add(r["k"])
        require(
            r["side"] == side
            and classify(r["d"], r["n"], r["k"], r["x"])[3:] == (side, 0),
            "collision side",
        )
    require(len(ks) == 1, "collision key")
    return totals


def costs(lines, totals):
    counts = {}
    for observation in ("root", "sum"):
        v = quick.observation(next(lines), observation)
        size = v["lower"] + v["upper"]
        require(
            min(v.values()) >= 0
            and v["pairs"] == totals["pairs"]
            and v["errors"] == totals["wrong"]
            and 0 < v["both"] <= v["minimum"] <= v["ambiguous"] // 2
            and v["ambiguous"] + size <= v["pairs"]
            and v["forced_wrong"] <= min(size, v["errors"] - v["minimum"]),
            "information loss",
        )
        counts[observation] = v
    root, sums = counts["root"], counts["sum"]
    require(
        all(sums[k] <= root[k] for k in ("ambiguous", "minimum", "both")), "coarsening"
    )
    require(next(lines, None) is None, "trailing summary")
    return counts


def counts(record, totals, loss):
    n = totals["rows"]
    require(
        record["census"] == f"p=24 denominators=12 candidates=100663296 rows={n}"
        and type(record["table_bytes"]) is int
        and record["table_bytes"] == 16 * n,
        "row count",
    )
    # Independent enumerations in norm_check.py. Run --recount to regenerate.
    checks = record["independent"]
    expected = {
        "visits": 1571764185013,
        "triples": {
            "normalized": 12222355,
            "odd_larger": 1362446,
            "pairs": 3092255815,
            "overflow": 2,
        },
        "d11": {
            "normalized": 94325,
            "too_low": 23592,
            "too_high": 23695,
            "wrong": 47287,
            "pairs": 22826650,
            "wrong_pairs": 11443454,
        },
        "endpoints": {"thresholds": 12, "witnesses": 6, "overflow_inexact": 0},
        "loss": loss,
    }
    require(run.encode(expected) == run.encode(checks), "independent tally")
    require(
        record["cross"]
        == f"p=24 cuts=8388608 visits=1571764185013 triples=12222355 rows={n}",
        "cross-check coverage",
    )
    triples, last = checks["triples"], checks["d11"]
    require(
        totals["ties"] == triples["pairs"]
        and totals["larger"] == triples["odd_larger"]
        and totals["overflow"] == triples["overflow"],
        "exact triples",
    )
    require(
        totals["last"] == last["normalized"]
        and totals["too_low"] == last["too_low"]
        and totals["too_high"] == last["too_high"],
        "last denominator",
    )


def first_wrong():
    """First wrong (d,n,k,X) in stream order, at its first allowed scale."""
    # d=0 is exact and d=1 is outside the window. At d=2 we need
    # n² > 32P. Until n² reaches 64P, only k-X=1 fits. A hit has
    # n² = 16(2k-1)+1. Only k=1 mod 4 casts down on this positive side.
    start = isqrt(32 * P) + 1
    n = next(i for i in range(start, isqrt(64 * P)) if i**2 % 128 == 17)
    k = (n**2 + 15) // 32
    require(P < k < 2 * P and k % 4 == 1, "initial wrong cut")
    x = (3 << 23) + k // 2
    return x, n, x + 1


def audit(line, totals):
    result = quick.audit(line)
    require(
        all(
            result[k] == totals[k]
            for k in (
                "rows",
                "pairs",
                "ties",
                "wrong",
                "sub",
                "overflow",
                "below",
                "above",
                "minus",
                "plus",
            )
        ),
        "MPFR totals",
    )
    x, y, want = (result[k] for k in ("x", "y", "want"))
    square = Fraction(units(x) ** 2 + units(y) ** 2, 2**300)
    require(
        (x, y, want) == first_wrong() and want == nearest(bracket(square, 2)),
        "MPFR witness",
    )
    return x, y, want


def live(line, totals):
    observed = quick.native(line)
    require(
        observed["rows"] == totals["rows"]
        and observed["calls"] == 8 * totals["pairs"]
        and observed["mixed"] == 512
        and all(
            observed[k] == 8 * totals[k] for k in ("ties", "wrong", "sub", "overflow")
        ),
        "live count",
    )
    bad = observed["host_wrong"]
    require(
        0 <= observed["host_other"] <= bad <= observed["calls"]
        and bad - observed["host_other"] <= observed["wrong"],
        "host count",
    )
    x, y, got, want = (observed[k] for k in ("x", "y", "got", "want"))
    if bad:
        require(
            0 < x < INF and 0 < y < INF and 0 <= got <= INF and got != want,
            "host witness",
        )
        squared = Fraction(units(x) ** 2 + units(y) ** 2, 2**300)
        require(nearest(bracket(squared, 2)) == want, "host witness rounding")
    else:
        require((x, y, got, want) == (0, 0, 0, 0), "spurious host witness")
    return observed


def verify(record):
    metadata(record)
    view = record["view"]
    require(
        type(view) is list
        and len(view) == len(list(categories())) + 13 + 3 + 2
        and all(type(line) is str for line in [*view, record["live"], record["audit"]]),
        "summary rows",
    )
    lines = iter(view)
    totals = summarize(lines)
    loss = costs(lines, totals)
    counts(record, totals, loss)
    first = audit(record["audit"], totals)
    calls = live(record["live"], totals)
    if calls["host_wrong"] == calls["wrong"] and not calls["host_other"]:
        require(
            (calls["x"], calls["y"], calls["want"]) == first
            and calls["got"] == first[0],
            "first host and MPFR disagreements differ",
        )
    return calls, loss


def recount(record):
    checks = record["independent"]
    for key, method in (
        ("triples", norm_check.pythagorean),
        ("d11", norm_check.d11),
        ("endpoints", norm_check.endpoints),
        ("visits", norm_check.visits),
    ):
        require(method() == checks[key], f"recount {key}")


def verify_port(record, host, main):
    require(host in PORTS and record["host"] == host, "wrong replay host")
    identity = port.manifest(record["revision"])
    require(
        match(record["revision"], r"[0-9a-f]{40}")
        and identity.items() <= record.items(),
        "port source identity",
    )
    extra = {
        "binaries",
        "build",
        "commands",
        "compiler",
        "cpu",
        "cxx",
        "faults",
        "finished",
        "host",
        "jobs",
        "library",
        "live",
        "os",
        "quick",
        "started",
        "table",
    }
    require(
        record.keys() == identity.keys() | extra
        and record["table"] == main["table_sha256"] == port.STREAM,
        "port fields or stream",
    )
    require(
        instant(record["started"]) < instant(record["finished"])
        and type(record["jobs"]) is int
        and 1 <= record["jobs"] <= 256
        and all(
            match(record[k], r"\S[ -~]+") for k in ("cpu", "os", "build", "compiler")
        )
        and record["compiler"] == record["cxx"]
        and record["commands"] == port.commands(host),
        "port provenance",
    )
    binaries = record["binaries"]
    require(
        binaries.keys() == set(port.BINARY)
        and all(map(digest, binaries.values()))
        and len(set(binaries.values())) == len(binaries),
        "port programs",
    )
    if host == "Linux-x86_64":
        require(
            record["library"] == main["libm"]["sha256"]
            and record["build"] == main["glibc"]
            and record["cpu"] == main["cpu"]
            and record["compiler"] == main["compiler"],
            "Linux library",
        )
    else:
        require(
            record["library"] == "/usr/lib/libSystem.B.dylib"
            and record["compiler"].startswith("Apple clang version "),
            "Apple library",
        )
    totals, _ = quick.fixture()
    probe = record["quick"]
    require(
        record["faults"] == quick.LIVE_FAULTS
        and all(type(n) is int for n in probe.values())
        and totals.items() <= probe.items()
        and probe.keys() == quick.native(main["live"]).keys(),
        "port controls",
    )
    require(record["live"] == main["live"], "platform disagreement")
    # On each call the host returns either the correct word or the
    # naive one. If it misses as often as naive, the error sets coincide.
    for sample in (probe, quick.native(record["live"])):
        require(
            sample["host_wrong"] == sample["wrong"] > 0 and sample["host_other"] == 0,
            "host results differ from plain narrowing",
        )
        x, y, got, want = (sample[k] for k in ("x", "y", "got", "want"))
        require(
            0 < x < INF and 0 < y < INF and 0 <= got <= INF and abs(got - want) == 1,
            "host example",
        )
        s = units(x) ** 2 + units(y) ** 2
        step = 1 << max(0, s.bit_length() - 53)
        rounded = step * round(Fraction(s, step))
        lower = min(got, want)
        midpoint = (units(lower) + units(lower + 1)) // 2
        radius = Fraction(2) ** (midpoint.bit_length() - 54)
        require(
            nearest(bracket(Fraction(s, 2**300), 2)) == want
            and got == lower + lower % 2
            and (midpoint - radius) ** 2 < rounded < (midpoint + radius) ** 2,
            "host example rounding",
        )


def ports(main):
    for host, (name, expected) in PORTS.items():
        raw = RECORD.with_name(name).read_bytes()
        report = json.loads(raw, object_pairs_hook=unique)
        verify_port(report, host, main)
        require(
            raw == port.encode(report) and hashlib.sha256(raw).hexdigest() == expected,
            "unreviewed platform replay",
        )


def read(path, *, repeat=False):
    raw = path.read_bytes()
    record = json.loads(raw, object_pairs_hook=unique)
    run_calls, loss = verify(record)
    require(raw == run.encode(record), "noncanonical norm record")
    if path.resolve() == RECORD.resolve():
        require(hashlib.sha256(raw).hexdigest() == ARCHIVE, "unreviewed norm record")
        ports(record)
    if repeat:
        recount(record)
    return run_calls, loss


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recount", action="store_true")
    parser.add_argument("record", nargs="?", type=Path, default=RECORD)
    args = parser.parse_args()
    calls, loss = read(args.record, repeat=args.recount)
    print(
        f"Norm census {calls['rows']} rows, {calls['calls']} calls, "
        f"{calls['wrong']} wrong after narrowing, {calls['host_wrong']} host disagreements"
    )
    if args.record.resolve() == RECORD.resolve():
        print(
            "Linux and macOS matched plain narrowing on every recorded call, CORE-MATH and both vector paths matched direct rounding"
        )
    print(
        f"Minimum errors on unordered magnitude pairs from root={loss['root']['minimum']} "
        f"sum={loss['sum']['minimum']}"
    )


if __name__ == "__main__":
    main()
