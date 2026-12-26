"""Check the three-way comparison against *pre-existing* raw result sums.

Each report covers a disjoint interval of 2^26 words in the old
candidate-vs-revision comparisons. The new run uses the same intervals
for each result of sincosf too. This reader sees aggregates. The direct
per-word comparisons are in scalar_words.c.
"""

import argparse
import gzip
import hashlib
import json
import re
from pathlib import Path

import apple_domain
import crosscheck
import scalar_words as runner
from apple_direct import utc
from revisions import CURRENT, PLAN
from scalar_words import IMAGE, ORACLE, require

RECORD = ORACLE / "evidence/scalar-words.json.gz"
ARCHIVE = "a7607f2f2b170971937bc443f956379471654fe0508bc58decd66f2977b52778"
CHECKED = {
    "checked.o": "e52702383038e772c14e000b49ea9b6506637f0045a6f6d11b47dc85f3daf074",
    "main.o": "8bc6c3bfca4f31a9f5efabd0f9e5c7e386fa34c5fc9ae0ead1d86cc712db7337",
    "compare": "96d9762503f8dd18e6f00dd7fd8198a3e2e63dfdd6891e72b954197c0b365514",
}
OLD = ORACLE / "evidence/revisions/results.gz"
LEDGER = "f7170071aa25e668450da5e38a3c971e4ae2f2e4cd49a3aa1612867e407f47ae"
# Section bounds, entry offsets and quiet-result policy, in C input order.
LAYOUT = "eec4f131372c3bed6aa551ba671fb4f36499a30f91560f040c49b1a444d78110"
# Keep the complete effective list. A passing control for one class of
# operation would otherwise allow other diagnostics to disappear.
CC1 = [
    "-ffp-contract=off",
    "-std=c11",
    "-fsanitize=alignment,array-bounds,bool,builtin,enum,float-cast-overflow,function,integer-divide-by-zero,nonnull-attribute,null,object-size,pointer-overflow,return,returns-nonnull-attribute,shift-base,shift-exponent,signed-integer-overflow,unreachable,vla-bound,local-bounds",
    "-fsanitize-trap=local-bounds",
]


def reference():
    """Reconstruct every expected row without opening the new record."""
    h = hashlib.sha256()
    sums = {name: [] for name in runner.FUNCTIONS}
    with gzip.open(OLD) as f:
        for task, raw in zip(crosscheck.tasks(), f, strict=True):
            crosscheck.validate(task, raw)
            h.update(raw)
            name, _, _, start, stop = task
            require(
                start == len(sums[name]) << 26 and stop - start == 1 << 26,
                f"nonconsecutive ledger {name}",
            )
            sums[name].append(json.loads(raw)["stdout"].strip().split("=")[-1])
    require(h.hexdigest() == LEDGER, "changed historical comparison ledger")
    require(
        len(sums) == 100 and all(len(row) == 64 for row in sums.values()),
        "historical inputs",
    )
    counts = {
        name: sum(apple_domain.quiet(name, i) for i in range(256)) for name in sums
    }
    rows = []
    for name, side in runner.rows():
        key = ("sinf", "cosf")[side] if name == "sincosf" else name
        rows.append(
            f"{name} {side} {' '.join(sums[key])} inputs=4294967296 quiet={counts[key]}"
        )
    predicted = ("\n".join(rows) + "\n").encode()
    require(
        hashlib.sha256(predicted).hexdigest()
        == "e43186e73dca10861d7f2d8793afc85180ee1bbf0c285ffb99261030c4d7cd2b",
        "changed prediction of raw sums or quiet results",
    )
    return rows


def verify(record, expected):
    require(
        record.keys()
        == {
            "schema",
            "revision",
            "start",
            "sources",
            "system",
            "cpu",
            "compiler",
            "build",
            "features",
            "cc1",
            "binaries",
            "ubsan",
            "runtime",
            "image",
            "image_flags",
            "tables",
            "control",
            "sample",
            "jobs",
            "sweep_command",
            "layout",
            "sweep",
            "end",
            "results",
        },
        "unexpected comparison fields",
    )
    require(
        type(record["schema"]) is int and record["schema"] == 2, "comparison schema"
    )
    require(re.fullmatch("[0-9a-f]{40}", record["revision"]), "invalid revision")
    require(
        utc(record["start"]) < utc(record["sweep"]) < utc(record["end"]), "sweep order"
    )
    require(record["sources"] == runner.sources(), "stale source")
    require(
        record["compiler"] == "clang version 23.1.5"
        and record["features"] == ["abm", "avx", "bmi1", "bmi2", "fma"]
        and all(
            type(record[k]) is str and record[k].strip() for k in ("system", "cpu")
        ),
        "host identity",
    )
    require(
        record["build"] == list(runner.commands())
        and record["cc1"] == CC1
        and record["ubsan"] == runner.OPTIONS,
        "instrumentation flags",
    )
    require(
        json.dumps(record["tables"], sort_keys=True)
        == json.dumps(runner.POLYS, sort_keys=True),
        "polynomial tables",
    )
    images = json.loads(IMAGE.read_bytes())["images"]["x86"]
    require(
        record["image"] == images["sha256"]
        and record["image_flags"] == images["flags"],
        "image identity",
    )
    require(record["sample"] == runner.SAMPLE, "sample identity")
    bins = record["binaries"]
    require(
        bins.keys() == {"candidate.o", "checked.o", "main.o", "compare", "diagnose"}
        and record["runtime"].keys() == {runner.RUNTIME},
        "instrumented files",
    )
    hashes = [*bins.values(), record["sample"], *record["runtime"].values()]
    require(
        len(set(hashes)) == len(hashes)
        and all(re.fullmatch("[0-9a-f]{64}", x) for x in hashes),
        "binary digests",
    )
    require(
        bins["candidate.o"]
        == json.loads(PLAN.read_bytes())["builds"][CURRENT]["object"],
        "candidate identity",
    )
    require(
        all(bins[name] == digest for name, digest in CHECKED.items()),
        "instrumented comparison identity",
    )
    controls = [
        [k, status, v]
        for status, table in ((66, runner.DIAGNOSTICS), (1, runner.FAULTS))
        for k, v in table.items()
    ]
    require(
        json.dumps(record["control"]) == json.dumps(controls),
        "missing or incorrect control",
    )
    jobs = record["jobs"]
    require(type(jobs) is int and 1 <= jobs <= 256, "worker count")
    require(
        record["sweep_command"]
        == ["@/compare", "@/image/libas_if_math32.so", str(jobs), "full"],
        "sweep command",
    )
    require(
        hashlib.sha256(record["layout"].encode()).hexdigest() == LAYOUT, "image layout"
    )
    require(len(expected) == 102, "reference size")
    require(
        type(record["results"]) is list and len(record["results"]) == 103,
        "wrong result count",
    )
    for i, (seen, wanted) in enumerate(
        zip(record["results"], [*expected, runner.completion(jobs, 65536)], strict=True)
    ):
        require(seen == wanted, f"wrong three-way result in row {i}")


def read(path):
    data = gzip.decompress(path.read_bytes())
    record = json.loads(data)
    require(
        (json.dumps(record, sort_keys=True) + "\n").encode() == data,
        "noncanonical scalar capture",
    )
    verify(record, reference())
    digest = hashlib.sha256(data).hexdigest()
    if path.resolve() == RECORD.resolve():
        require(digest == ARCHIVE, "changed scalar archive")
    return digest


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("record", type=Path, nargs="?", default=RECORD)
    digest = read(p.parse_args().record)
    print(
        f"Scalar comparison archive entries=101 words={102 << 32} shared_destinations={1 << 32} sha256={digest}"
    )
