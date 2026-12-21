"""Exact first-disagreement probabilities for two finite autoregressive laws.

History probabilities here assume independent uniform 24-bit draws. The
pointwise seeded example is separate. Only prefixes with positive mass
under both decoders can contribute further agreement. An EOS prefix
remains an identical stopped string at all subsequent depths.
"""

import argparse
import gzip
import hashlib
import json
import re
import struct
from pathlib import Path

import law

N = law.N
ROOT = Path(__file__).resolve().parent
VOCAB = 151936


def sha(data):
    return hashlib.sha256(data).hexdigest()


def integers(items, limit):
    return isinstance(items, list) and all(
        type(i) is int and 0 <= i < limit for i in items
    )


def verify_word_hashes(hashes, n):
    if (
        not isinstance(hashes, list)
        or len(hashes) != n
        or not all(
            isinstance(h, str) and re.fullmatch("[0-9a-f]{64}", h) for h in hashes
        )
    ):
        raise ValueError("invalid digests")


def validate(row):
    if (
        not isinstance(row, dict)
        or set(row) != {"history", "scores", "cache", "counts"}
        or not integers(row["history"], VOCAB)
        or not isinstance(row["counts"], list)
        or not isinstance(row["cache"], list)
        or len(row["counts"]) != 2
        or len(row["cache"]) != 2
    ):
        raise ValueError("bad row")
    verify_word_hashes(row["scores"], 2)
    for hashes in row["cache"]:
        verify_word_hashes(hashes, 2)
    pair = []
    for points in row["counts"]:
        if not isinstance(points, list) or not 1 <= len(points) <= 40:
            raise ValueError("wrong top-k count")
        seen = {}
        for p in points:
            if not integers(p, N + 1) or len(p) != 2 or p[0] >= VOCAB or p[0] in seen:
                raise ValueError("bad candidate")
            seen[p[0]] = p[1]
        if sum(seen.values()) != N:
            raise ValueError("incorrect total")
        pair.append(seen)
    return tuple(pair)


def read_private(path, exact=False):
    header, raw = path.read_bytes().split(b"\n", 1)
    row = json.loads(header)
    a, b = validate(row)
    if len(raw) != 4 * VOCAB:
        raise ValueError("wrong frame size")
    for i, table in enumerate([a, b]):
        part = raw[i * 2 * VOCAB : (i + 1) * 2 * VOCAB]
        if sha(part) != row["scores"][i]:
            raise ValueError(f"damaged scores {path}")
        found = law.law(
            [x << 16 for (x,) in struct.iter_unpack("<H", part)], full=exact, grid=exact
        )
        if list(found.items()) != list(table.items()):
            raise ValueError(f"wrong order or counts {path}")
    return row


INPUTS = frozenset(
    [
        "../../../kernels/x86_64/llm_sampling.h",
        "../../../kernels/x86_64/llm_transformer.h",
        "../../../kernels/x86_64/scale_down.h",
        "../../cross/attention_word.py",
        "../../cross/binary32.py",
        "../law.c",
        "../law.py",
        "branch.py",
        "checkpoint.py",
        "models.json",
        "prompts.json",
        "reports.py",
        "sequence.py",
        "study.py",
    ]
)


def manifest(meta):
    if (
        not isinstance(meta, dict)
        or set(meta)
        != {
            "eos",
            "ids",
            "law",
            "model",
            "plans",
            "prompt",
            "python",
            "reverse",
            "sources",
            "torch",
        }
        or not isinstance(meta["sources"], dict)
        or set(meta["sources"]) != INPUTS
        or not all(
            isinstance(meta[k], str) and meta[k] for k in ("python", "torch", "prompt")
        )
    ):
        raise ValueError("unexpected metadata or missing source")
    verify_word_hashes([meta["law"], *meta["sources"].values()], len(INPUTS) + 1)
    if (
        type(meta["reverse"]) is not bool
        or not integers(meta["ids"], VOCAB)
        or type(meta["eos"]) is not int
        or meta["model"] != "8B"
        or meta["plans"] != ["base", "split"]
        or meta["eos"] != 151645
    ):
        raise ValueError("unknown schedule")
    prompts = json.loads((ROOT / "qwen/prompts.json").read_bytes())
    if meta["prompt"] not in prompts or meta["ids"] != prompts[meta["prompt"]]["ids"]:
        raise ValueError("wrong prompt")


def record(folder, steps, certify, certify_all):
    meta = json.loads((folder / "manifest.json").read_bytes())
    manifest(meta)
    if certify and (meta["prompt"] != "held" or steps < 4):
        raise ValueError("need held prompt and at least four draws")
    if sha(law.PROBE.read_bytes()) != meta["law"]:
        raise ValueError("sampler binary identity")
    for name, digest in meta["sources"].items():
        if sha((ROOT / "qwen" / name).read_bytes()) != digest:
            raise ValueError(f"changed source {name}")
    saved = []
    for p in sorted(folder.glob("*.row")):
        t = p.stem.split("-")
        if t[0] != "root" or len(t) > steps:
            raise ValueError(f"unexpected checkpoint {p}")
        h = list(map(int, t[1:]))
        exact = certify_all or (
            certify and meta["prompt"] == "held" and h == [14283, 518, 432][: len(h)]
        )
        row = read_private(p, exact)
        if row["history"] != h:
            raise ValueError("wrong path")
        saved.append(row)
        if exact:
            print("validated integer softmax and full draw grid", h, flush=True)
    saved.sort(key=lambda r: (len(r["history"]), r["history"]))
    return {"steps": steps, "manifest": meta, "rows": saved}


def indexed(doc):
    if (
        not isinstance(doc, dict)
        or set(doc) != {"manifest", "steps", "rows"}
        or not isinstance(doc["rows"], list)
        or type(doc["steps"]) is not int
        or not 1 <= doc["steps"] <= 8
    ):
        raise ValueError("unknown run")
    manifest(doc["manifest"])
    tables = {}
    for row in doc["rows"]:
        pair = validate(row)
        h = tuple(row["history"])
        if h in tables:
            raise ValueError("duplicate prefix")
        tables[h] = pair
    return tables


def overlaps(a, b):
    left, right = law.intervals(a), law.intervals(b)
    both = {}
    for i in a.keys() & b.keys():
        x, y = left[i]
        u, v = right[i]
        both[i] = max(0, min(y, v) - max(x, u))
    return both


def follow(weights, pair):
    a, b = pair
    same = overlaps(a, b)
    ordered = overlaps(law.by_id(a), law.by_id(b))
    for i in sorted(same):
        common = min(a[i], b[i])
        if not common:
            continue
        if max(same[i], ordered[i]) > common:
            raise ValueError("invalid diagonal")
        yield (
            i,
            tuple(
                x * y
                for x, y in zip(
                    weights, (a[i], b[i], common, same[i], ordered[i]), strict=True
                )
            ),
        )


def traverse(doc):
    pending = indexed(doc)
    eos = doc["manifest"]["eos"]
    live = {(): (1, 1, 1, 1, 1)}
    rows = []
    for depth in range(1, doc["steps"] + 1):
        new = {}
        for h, w in live.items():
            if h and h[-1] == eos:
                new[h] = tuple(x * N for x in w)
                continue
            if h not in pending:
                raise ValueError(f"missing positive-mass prefix {h}")
            for i, v in follow(w, pending.pop(h)):
                new[(*h, i)] = v
        # The overlap of the two complete prefix distributions is
        # generally larger than the sum of products of conditional minima.
        total = N**depth
        joint = sum(min(x, y) for x, y, *_ in new.values())
        causal, native, canonical = [sum(w[j] for w in new.values()) for j in (2, 3, 4)]
        if (
            not 0
            <= min(native, canonical)
            <= max(native, canonical)
            <= causal
            <= joint
            <= total
        ):
            raise ValueError("inconsistent agreement masses")
        diff = (total - joint, total - causal, total - native, total - canonical)
        if rows and any(x * N > y for x, y in zip(rows[-1][2], diff, strict=True)):
            raise ValueError("cumulative probability decreased")
        rows.append((depth, len(new), diff))
        live = new
    if pending:
        raise ValueError(f"unreachable or out-of-depth prefix {next(iter(pending))}")
    return rows


def seeded(tables, steps, seed):
    prefix = ()
    result = []
    for step in range(steps):
        a, b = tables[prefix]
        k = law.draw(0, step, seed)
        i, j = law.sample(a, k), law.sample(b, k)
        result.append((k, i, j))
        if i != j or i == 151645:
            break
        prefix = (*prefix, i)
    return result


def report(doc):
    tables = indexed(doc)
    print("step common-prefixes denominator TV causal-minimum shared-draw ID-order")
    for depth, count, nums in traverse(doc):
        print(depth, count, N**depth, *nums)
    if doc["manifest"]["prompt"] == "held" and doc["steps"] >= 4:
        rows = [seeded(tables, 4, seed) for seed in range(7)]
        match = [
            i
            for i, s in enumerate(rows)
            if [a for _, a, _ in s[:3]] == [14283, 518, 432]
            and len(s) == 4
            and s[-1][1] != s[-1][2]
        ]
        if match != [6] or rows[6][-1][1:] != (11, 13):
            raise ValueError("no longer reproduce selected seed")
        print("seed 6 request 0", rows[-1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("ledger", type=Path)
    parser.add_argument("--capture", type=Path)
    parser.add_argument("--steps", type=int, choices=range(1, 9), default=4)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--certify-held", action="store_true")
    group.add_argument("--certify-all", action="store_true")
    args = parser.parse_args()
    if args.capture:
        data = record(args.capture, args.steps, args.certify_held, args.certify_all)
        report(data)
        stream = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
        with args.ledger.open("xb") as file:
            file.write(gzip.compress(stream, compresslevel=9, mtime=0))
    else:
        if args.certify_held or args.certify_all:
            parser.error("certification requires raw captures")
        stream = gzip.decompress(args.ledger.read_bytes())
        report(json.loads(stream))
    print("ledger", sha(stream))
