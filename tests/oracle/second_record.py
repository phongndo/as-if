"""Check the 64-function comparison against a second, empirical reference.

    make oracle-midpoints       # all six exact sign checks on the panel
    make oracle-second          # corpus, planted errors and controls
    make oracle-second-sweep    # refresh the whole record on x86-64-v4
    python3 -BO tests/oracle/second_record.py  # offline check

This reader predicts special inputs and aggregate candidate words without
relying on the new record. It cannot re-prove the approximation margins.
"""

import argparse
import hashlib
import json
import math
import os
import re
from collections import Counter
from datetime import UTC, datetime
from pathlib import Path

import second_domain as domain
import second_midpoints
import second_run as run
from revisions import CURRENT, ORACLE, PLAN
from scalar_words import require
from sweep_record import unique

RECORD = ORACLE / "evidence/second-full.json"
ARCHIVE = "a48448e542c2c6be2e141f7061d052b4a1b22fc74c7aa6c181aded796b1364f8"
FIELDS = {
    "started",
    "finished",
    "revision",
    "cpu",
    "jobs",
    "compiler",
    "cxx",
    "mpfr",
    "gmp",
    "build",
    "sources",
    "binaries",
    "corpus",
    "corpus_sha256",
    "planted",
    "panel",
    "faults",
    "margins",
    "sweeps",
}
LIMITS = {"precision_delta": 40, "polynomial": 0.5, "wave": 0.5}
UINT = r"0|[1-9][0-9]{0,4}"
HEX = r"0x[01](?:\.[0-9a-f]{1,13})?p[+-][0-9]{1,4}"


def instant(text):
    require(type(text) is str, "expected UTC timestamp")
    value = datetime.fromisoformat(text)
    require(
        value.tzinfo == UTC and value.isoformat(timespec="microseconds") == text,
        "noncanonical UTC timestamp",
    )
    return value


def metadata(record):
    require(type(record) is dict and record.keys() == FIELDS, "second reference fields")
    require(instant(record["started"]) < instant(record["finished"]), "clock order")
    require(type(record["jobs"]) is int and 1 <= record["jobs"] <= 256, "workers")
    for key, pattern in [
        ("revision", r"[0-9a-f]{40}"),
        ("cpu", r"\S[ -~]+"),
        ("compiler", r"clang version [0-9]+\.[0-9]+\.[0-9]+"),
        ("mpfr", r"[0-9]+\.[0-9]+\.[0-9]+"),
        ("gmp", r"[0-9]+\.[0-9]+\.[0-9]+"),
    ]:
        require(
            type(record[key]) is str and re.fullmatch(pattern, record[key]),
            f"bad {key}",
        )
    require(record["compiler"] == record["cxx"], "different Clang builds")
    require(
        record["sources"] == run.sources(),
        "rerun the second-reference sweep for changed sources",
    )
    binary = record["binaries"]
    require(
        type(binary) is dict
        and binary.keys() == {"candidate.o", "second"}
        and binary["candidate.o"]
        == json.loads(PLAN.read_bytes())["builds"][CURRENT]["object"]
        and type(binary["second"]) is str
        and re.fullmatch("[0-9a-f]{64}", binary["second"]),
        "second-reference binaries",
    )
    build = record["build"]
    require(
        type(build) is list and len(build) == 2 and type(build[1]) is list,
        "build commands",
    )
    prefix = run.commands([])[1].index("@/candidate.o") + 1
    libs = build[1][prefix:-3]
    require(
        build == run.commands(libs)
        and libs[-2:] == ["-lmpfr", "-lgmp"]
        and all(type(x) is str and re.fullmatch(r"-[IL]/\S+", x) for x in libs[:-2]),
        "second-reference build flags",
    )
    data = run.fixed_corpus()
    require(
        type(record["corpus"]) is int
        and record["corpus"] == data.count("\n")
        and record["corpus_sha256"] == hashlib.sha256(data.encode()).hexdigest(),
        "corpus mismatch",
    )
    planted = record["planted"]
    require(
        planted == {k: len(v) for k, v in run.fixed_cases().items()}
        and all(type(count) is int for count in planted.values()),
        "planted cases",
    )
    require(
        record["panel"] == run.PANEL
        and all(type(v) is int for v in record["panel"].values()),
        "midpoint panel",
    )
    require(
        record["faults"]
        == run.FAULTS
        | {
            "signal": "signaling=1",
            "words": "7f800001",
            "truncated": "word record",
            "overflow": "word record",
            "extra": "word record",
        },
        "fault controls",
    )


def peak(label, entry):
    count, text, word = entry.split(",")
    try:
        score = float.fromhex(text)
    except OverflowError as e:
        raise ValueError("margin overflow") from e
    require(
        math.isfinite(score)
        and 0 <= score <= LIMITS[label]
        and re.sub(r"\.?0+(?=p)", "", score.hex()) == text,
        f"{label} outside margin or noncanonical",
    )
    return int(count), score, int(word, 16)


def margins(name, line):
    require(type(line) is str, f"{name} margin")
    match = re.fullmatch(
        rf"{name} samples={run.SAMPLES} special=({UINT}) extreme=({UINT}) split=({UINT})"
        rf" words={domain.TOTAL:016x} ordered={domain.ORDERED:016x}"
        + "".join(rf" {key}=((?:{UINT}),{HEX},[0-9a-f]{{8}})" for key in LIMITS),
        line,
    )
    if not match:
        raise ValueError(f"{name} margin fields")
    special, extreme, split = map(int, match.groups()[:3])
    peaks = {
        key: peak(key, row) for key, row in zip(LIMITS, match.groups()[3:], strict=True)
    }
    excluded, wave = domain.opportunities(name)
    require(
        len(domain.WORDS) == run.SAMPLES
        and len(excluded) == special
        and peaks["wave"][0] == len(wave)
        and peaks["polynomial"][0] > 0
        and special + extreme + split + peaks["polynomial"][0] + len(wave)
        == run.SAMPLES
        and 0 < peaks["precision_delta"][0] <= run.SAMPLES - special,
        f"{name} sample accounting",
    )
    if name in second_midpoints.NAMES:
        # On ordinary algebraic inputs the exact magnitude lies between
        # 2^-151 and 2^129. Neither the extreme route nor the size test
        # that omits other precision comparisons can apply.
        require(
            extreme == 0 and peaks["precision_delta"][0] == run.SAMPLES - special,
            f"{name} algebraic sample counts",
        )
    for key, (count, score, word) in peaks.items():
        if count == 0:
            require(score == word == 0, f"{name} empty peak")
            continue
        require(word in domain.WORDS and word not in excluded, f"{name} unsampled peak")
        if key != "precision_delta":
            require((word in wave) == (key == "wave"), f"{name} wrong margin route")
    return peaks


def verify(record):
    metadata(record)
    for key in ("sweeps", "margins"):
        require(
            type(record[key]) is list and len(record[key]) == len(run.NAMES),
            f"missing {key}",
        )
    totals = Counter()
    for name, row, sample in zip(
        run.NAMES, record["sweeps"], record["margins"], strict=True
    ):
        counts = run.tally(name, row)
        require(
            (counts["special"], counts["nan_block"]) == domain.predict(name),
            f"{name} contradicts the domain prediction",
        )
        margins(name, sample)
        totals.update(counts)
    return totals


def encode(record):
    return (json.dumps(record, indent=1) + "\n").encode()


def read(path):
    raw = path.read_bytes()
    record = json.loads(raw, object_pairs_hook=unique)
    totals = verify(record)
    require(raw == encode(record), "noncanonical second-reference record")
    if path.resolve() == RECORD.resolve():
        require(
            hashlib.sha256(raw).hexdigest() == ARCHIVE,
            "unreviewed second-reference archive",
        )
    return totals


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true")
    mode.add_argument(
        "--panel", action="store_true", help="only the integer cut comparisons"
    )
    mode.add_argument("--sweep", action="store_true")
    parser.add_argument("--revision", help="commit containing all measured sources")
    parser.add_argument("-j", type=int, default=os.cpu_count() or 1)
    parser.add_argument("record", type=Path, default=RECORD, nargs="?")
    args = parser.parse_args()
    if not 1 <= args.j <= 256 or (args.revision and not args.sweep):
        parser.error("expected 1..256 workers and --revision only with --sweep")
    if args.panel:
        report = second_midpoints.check(run.PROGRAM)
        require(report == run.PANEL, "unexpected midpoint panel coverage")
        print(
            f"Integer rounding checks matched {report['rows']} candidates for {report['inputs']} inputs"
        )
        return
    if args.quick:
        run.quick(run.PROGRAM, args.j)
        return
    if args.sweep:
        revision = args.revision or run.command("git", "rev-parse", "HEAD")
        require(re.fullmatch("[0-9a-f]{40}", revision), "expected a full commit id")
        record = run.acquire(revision, args.j)
        totals = verify(record)
        raw = encode(record)
        args.record.write_bytes(raw)
        print(f"Review {args.record} sha256={hashlib.sha256(raw).hexdigest()}")
    else:
        totals = read(args.record)
    routes = " ".join(f"{key}={totals[key]}" for key in run.ROUTES)
    print(
        f"The second reference covers {len(run.NAMES)} functions, "
        f"{totals['inputs']} comparisons, {routes} nodes={totals['nodes']}, "
        f"integer boundaries={totals['boundaries']} ties={totals['ties']}"
    )


if __name__ == "__main__":
    main()
