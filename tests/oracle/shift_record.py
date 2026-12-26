"""Check the shift census offline. Run shift_cases.py for the live check."""

import argparse
import gzip
import hashlib
import json
import re
from pathlib import Path

import shift_joint
import shift_predictions as predict
import shift_ranges
import shift_rows
import shift_sites
import shift_sweep as runner
import shift_trig
from apple_direct import utc
from revisions import CURRENT, PLAN
from scalar_words import ENTRY, ORACLE, require
from sweep_record import unique

RECORD = ORACLE / "evidence/shifts.json.gz"
INVENTORY = ORACLE / "evidence/shifts.tsv"
ARCHIVE = "4ede927a4dec842117db403239fb5735d567d8488431c693169d266b693db971"
# The generated C does not contain the function names in the site manifest.
# The Clang check in shift_cases.py regenerates all fields independently.
MANIFEST = "dadc9b5b084cc97eedcf5904b5fbc0f7166a484fe3e120687656b926e0c0c5c6"
BINARY = {
    "probe.o": "23e6139db717bb8f5dfb5a5fc05b1226b8f8f32dd1404b72e194f6ba47e3d9de",
    "check": "34abf3ca932981c141123dcbdd3dde09feb901afb1d39e4860e47ea4f0752ad5",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources(rows):
    """Recover every source interval by looking up the operator's byte offset.

    This ties the human-readable operands to the measured headers. The
    promoted types are checked in the separate Clang regeneration.
    """
    data = runner.SCALAR.read_bytes()
    sites = []
    offsets = [match.start() for match in re.finditer(b"<<", data)]
    for row, point in zip(rows, offsets, strict=True):
        owner, width, line, column, left, right = row
        prefix, suffix = data[:point].rstrip(), data[point + 2 :].lstrip()
        require(
            type(line) is type(column) is type(width) is int
            and width in (32, 64)
            and re.fullmatch("as_?if_\\w+", owner)
            and left
            and right
            and prefix.endswith(left.encode())
            and suffix.startswith(right.encode()),
            "invalid shift operands",
        )
        site = shift_sites.Site(
            owner,
            width,
            len(prefix) - len(left.encode()),
            len(data) - len(suffix) + len(right.encode()),
            point,
            left,
            right,
        )
        require(site.row(data) == row, "wrong shift location")
        require(not sites or sites[-1].stop <= site.start, "overlapping shifts")
        sites.append(site)
    return {
        "signed.h": sha(shift_sites.substitute(data, sites, lambda _, s: s.signed())),
        "shifted.h": sha(
            shift_sites.substitute(data, sites, lambda i, s: s.observed(i))
        ),
        "sites.h": sha(f"#define SITES {len(sites)}\n".encode()),
    }


def metadata(report):
    require(
        set(report)
        == {
            "schema",
            "start",
            "revision",
            "sources",
            "system",
            "cpu",
            "compiler",
            "commands",
            "built",
            "sites",
            "control",
            "sample",
            "sweep",
            "command",
            "full",
            "end",
        }
        and type(report["schema"]) is int
        and report["schema"] == 1,
        "unknown shift schema",
    )
    require(re.fullmatch("[0-9a-f]{40}", report["revision"]), "incomplete revision")
    require(
        utc(report["start"]) < utc(report["sweep"]) < utc(report["end"]), "sweep order"
    )
    require(report["sources"] == runner.sources(), "regenerate the shift experiment")
    require(
        "Linux" in report["system"]
        and "x86_64" in report["system"]
        and report["cpu"].strip()
        and report["compiler"][0].startswith("clang version "),
        "missing host details",
    )
    require(report["commands"] == runner.commands(), "shift build commands")
    command = report["command"]
    require(
        len(command) == 3
        and command[0] == "@/check"
        and 1 <= shift_rows.decimal(command[1]) <= 256
        and command[2] == "full",
        "shift sweep command",
    )
    expected = {
        **sources(report["sites"]),
        "candidate.o": json.loads(PLAN.read_bytes())["builds"][CURRENT]["object"],
    }
    built = report["built"]
    require(set(built) == set(runner.BUILT), "missing built file")
    require(
        all(built[k] == v for k, v in expected.items()), "different header or candidate"
    )
    for name, digest in BINARY.items():
        require(built[name] == digest, f"changed {name}")
    require(
        sha(json.dumps(report["sites"], separators=(",", ":")).encode()) == MANIFEST,
        "changed shift site manifest",
    )
    size = len(report["sites"])
    require(
        report["control"]
        == {
            "passes": [f"shift controls {size * 96 * 8}"],
            "failures": runner.ERRORS | runner.BAD_REPORTS,
            "trials": {
                "count32": 1,
                "count64": 1,
                "drop": 1,
                "repeat": 32,
                "argument": 32,
                "result": 1,
                "second": 32,
                "missing": 1,
                "spurious": 1,
            },
        }
        and all(type(n) is int for n in report["control"]["trials"].values()),
        "missing or misdiagnosed shift fault",
    )


def observe(table, size, mode):
    require(set(table) == {"raw", "witnesses"}, "incomplete run")
    observations = shift_rows.parse(table["raw"], size, mode)
    shift_rows.check_witnesses(observations.witnesses, table["witnesses"], size)
    return observations


def census(sites, full):
    """Every count is a number of (entry, word) pairs. Overlap counts once."""
    yield "site\tfunction\twidth\tline\tcolumn\tleft\tright\treach\tnegative\toverflow\tboth\tfail\tentry\tword"
    for i, row in enumerate(sites):
        reached = neg = over = both = 0
        first = None
        for (id_, t), part in full.entries.items():
            if not t.reached & (1 << i):
                continue
            reached += part.count
            if t.bad & (1 << i):
                pair = part.first, id_
                first = min(first, pair) if first else pair
            neg += part.count * bool(t.negative & (1 << i))
            over += part.count * bool(t.overflow & (1 << i))
            both += part.count * bool(t.negative & t.overflow & (1 << i))
        witness = [ENTRY[first[1]], f"{first[0]:08x}"] if first else ["-", "-"]
        yield "\t".join(
            map(str, [i, *row, reached, neg, over, both, neg + over - both, *witness])
        )


def load(path):
    data = gzip.decompress(path.read_bytes())
    report = json.loads(data, object_pairs_hook=unique)
    metadata(report)
    digest = sha(data)
    if path.resolve() == RECORD.resolve():
        require(digest == ARCHIVE, "changed shift census")
    return report, digest


def read(path):
    report, digest = load(path)
    sites = report["sites"]
    small = observe(report["sample"], len(sites), "sample")
    full = observe(report["full"], len(sites), "full")
    for a, b in [(small.entries, full.entries), (small.batches, full.batches)]:
        require(
            all(
                k in b and b[k].count >= v.count and b[k].first <= v.first
                for k, v in a.items()
            ),
            "full run does not include the sample",
        )
    predicted = {
        "before": predict.verify(sites, full),
        "intervals": shift_ranges.verify(sites, full),
        "trig": shift_trig.verify(sites, full),
        "joint": shift_joint.verify(full),
    }
    return sites, small, full, predicted, digest


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("record", type=Path, nargs="?", default=RECORD)
    p.add_argument("--census", action="store_true")
    args = p.parse_args()
    sites, _, full, predicted, digest = read(args.record)
    inventory = "\n".join(census(sites, full)) + "\n"
    if args.census:
        print(inventory, end="")
        return
    require(INVENTORY.read_text() == inventory, "different shift inventory")
    checks = " ".join(f"{name}={n}" for name, n in predicted.items())
    print(
        f"Shift census sites={len(sites)} calls={len(ENTRY) << 32} "
        f"outputs={(len(ENTRY) + 1) << 32} {checks} sha256={digest}"
    )


if __name__ == "__main__":
    main()
