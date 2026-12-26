"""Recompute the reduction intervals and check the archived compiler runs."""

import argparse
import json
import re
from datetime import UTC, datetime

import reduction_run as run
import reduction_windows as model
from scalar_words import require
from sweep_record import unique

RECORD = run.BASE / "evidence/reduction-windows.json"
ARCHIVE = "29bf5961ab212e92cdbc729970acacb885080ec08131b9ae839511748a845097"
FIELDS = {
    "started",
    "finished",
    "compiler",
    "cpu",
    "python",
    "platform",
    "sources",
    "revision",
    "run",
    "commands",
    "generated",
    "builds",
    "controls",
    "request",
    "rows",
}


def digest(x):
    return isinstance(x, str) and re.fullmatch("[0-9a-f]{64}", x)


def instant(s):
    t = datetime.fromisoformat(s)
    require(t.tzinfo == UTC and s == t.isoformat(timespec="microseconds"), "timestamp")
    return t


def verify(record):
    require(set(record) == FIELDS, "record fields")
    require(instant(record["started"]) < instant(record["finished"]), "time order")
    require(
        record["revision"] == "89bc206fef36fb8cc5f249ca3b055d5b642a900d"
        and record["sources"] == run.sources()
        and digest(record["generated"]),
        "measurement inputs",
    )
    require(
        record["compiler"] == "clang version 23.1.5"
        and record["cpu"] == "AMD Ryzen 9 9950X 16-Core Processor"
        and record["platform"] == "Linux-6.18.67-x86_64-with-glibc2.44"
        and record["python"] == "3.14.6"
        and record["run"]
        == "python3 -BO tests/oracle/reduction_run.py --output build/reduction-windows.json"
        and record["commands"] == ["--probe", "--all"],
        "run identity",
    )
    rows = model.rows()
    expected = run.expected(rows)
    require(record["rows"] == expected.decode().splitlines(), "window rows")
    data, reply = run.fixtures(rows)
    require(
        record["request"] == run.digest(data)
        and type(record["controls"]) is int
        and record["controls"] == 10,
        "probe request",
    )
    builds = record["builds"]
    require(set(builds) == set(run.BUILDS), "builds")
    for name, spec in builds.items():
        require(
            set(spec) == {"command", "binary", "replies", "rows"}
            and spec["command"] == run.compile_command(name)
            and digest(spec["binary"])
            and spec["replies"] == run.digest(reply)
            and spec["rows"] == run.digest(expected),
            f"build {name}",
        )
    require(
        len({s["binary"] for s in builds.values()}) == len(builds), "duplicate image"
    )
    return rows, len(reply.splitlines())


def effects(rows, width, name):
    table = int(model.table_bits(), 2)
    probes = run.SUITES[name]
    seen = sum(
        any(run.answer(table ^ (1 << bit), p) != run.answer(table, p) for p in probes)
        for bit in range(320)
    )
    group = [r for r in rows if r.width == width]
    # Each window can choose its own prefix. A single suffix on the table
    # is governed by the latest required bit across all the windows.
    prefixes = []
    for arbitrary in (False, True):
        kept = [model.prefix(r, arbitrary=arbitrary) for r in group]
        end = max(r.exponent - 120 + n for n, r in zip(kept, group, strict=True) if n)
        prefixes.append((max(kept), end))
    return seen, prefixes


def probe_table():
    lines = [
        "| Suite | E | Significand | Input word | Packed reply |",
        "| --- | ---: | ---: | --- | --- |",
    ]
    table = int(model.table_bits(), 2)
    for suite, probes in run.SUITES.items():
        for p in probes:
            _, exp, m = p
            arg = (exp - 1) * model.FIRST + m
            lines.append(
                f"| {suite} | {exp} | {m} | `{arg:08x}` | `{run.answer(table, p):032x}` |"
            )
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    raw = RECORD.read_bytes()
    rows, cases = verify(json.loads(raw, object_pairs_hook=unique))
    require(run.digest(raw) == ARCHIVE, "archive digest")
    if args.table:
        print(probe_table())
        return
    calls = len(rows) * (model.STOP - model.FIRST)
    bessel = sum(r.width == 160 and r.lower == r.upper == 0 for r in rows)
    trig = next(r for r in rows if r.width == 128 and r.exponent == 254)
    print(
        f"Reduction windows rows={len(rows)} calls={calls} probes={cases} builds={len(run.BUILDS)} small={model.self_test()}"
    )
    print(
        f"Reduction endpoints Bessel-singletons={bessel} trig-final=[-{trig.lower},+{trig.upper}] size={trig.lower + trig.upper + 1}"
    )
    for width, name in ((160, "shared"), (128, "trig")):
        seen, (zero, any_end) = effects(rows, width, name)
        family = "Bessel" if width == 160 else "trig"
        print(
            f"Reduction {family} window={zero[0]}/{any_end[0]} table={zero[1]}/{any_end[1]} "
            f"{name} probes={len(run.SUITES[name])} visible={seen}/320"
        )


if __name__ == "__main__":
    main()
