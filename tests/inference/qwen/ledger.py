"""Audit retained schedule diagnostics without a tensor library or network.

A pass checks completeness and internal consistency, not the truth of the
underlying computation. The logs contain summaries, not the original tensors.
"""

import argparse
import gzip
import hashlib
import json
import math
import re
import struct
import subprocess
from pathlib import Path

import checkpoint as ck
import score_records

ROOT = Path(__file__).parent
EVIDENCE = ROOT / "evidence"
HEX = re.compile("[a-f0-9]{64}")
PLANS = ["repeat", "batch", "reverse", "split", "serial", "sdpa", "rows"]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def validate_error(x, n, bf):
    require(len(x) == (8 if x[0] else 2) and x[1] == n and 0 <= x[0] <= n, "error size")
    if x[0]:
        require(
            all(math.isfinite(z) and z >= 0 for z in x[2:5])
            and x[3] <= 2
            and 0 <= x[5] < n,
            "bad extrema",
        )
        require(
            all(re.fullmatch("[0-9a-f]{4}", v) for v in x[-2:]) and x[-2] != x[-1],
            "missing witness",
        )
        a, u = witness(x[-2], bf)
        b, v = witness(x[-1], bf)
        denom = max(abs(a), abs(b))
        require(
            abs(a - b) <= x[2]
            and (not denom or abs(a - b) / denom <= x[3])
            and abs(u - v) <= x[4] <= 65534,
            "witness outside extrema",
        )


def witness(word, bf):
    x = int(word, 16)
    fmt = ">f" if bf else ">e"
    data = (x << 16).to_bytes(4, "big") if bf else x.to_bytes(2, "big")
    number = struct.unpack(fmt, data)[0]
    require(math.isfinite(number), "nonfinite word")
    return number, 32768 - x if x >= 32768 else x


def decision(d, expected, error):
    a, b = d["a"], d["b"]
    for t in (a, b):
        require(
            len(set(t)) == len(t) == 5 and min(t) >= 0 and max(t) < 151936, "top five"
        )
    m, n = d["margin"]
    gap = d["linf"]
    require((m or a[0] < a[1]) and (n or b[0] < b[1]), "tie order")
    require(gap == (error[2] if error[0] else 0), "inconsistent distance")
    require(gap or (a == b and m == n and not d["tv"]), "changed identical scores")
    require(
        min(m, n, gap) >= 0 and math.isfinite(m + n + gap) and 0 <= d["tv"] <= 1,
        "distribution",
    )
    require(
        d["certified"] == (m > 2 * gap) and (m <= 2 * gap or a[0] == b[0]), "margin"
    )
    require(expected is None or a[0] == expected, "wrong first choice")


def assess(summary, arch, length, extended, bf, expected=None):
    d, hidden, q, layers, _ = arch
    for k in ("K", "V"):
        validate_error(summary[k], layers * length * 8 * 128, bf)
    validate_error(summary["scores"], 151936, bf)
    validate_error(summary["last_hidden"], d, bf)
    decision(summary["decision"], expected, summary["scores"])
    stages = summary["stages"]
    block = {
        "norm": [d],
        "q_raw": [q, 128],
        "k_raw": [8, 128],
        "v": [8, 128],
        "q_norm": [q, 128],
        "k_norm": [8, 128],
        "q": [q, 128],
        "k": [8, 128],
        "attention": [q * 128],
        "projection": [d],
        "residual": [d],
        "post": [d],
    }
    if extended:
        block.update(gate=[hidden], up=[hidden])
    block.update(activated=[hidden], hidden=[d])
    require(set(stages) == set(block) | {"embedding", "final"}, "observation set")
    require(
        stages["embedding"] == [0] and len(stages["final"]) == 1,
        "embedding or final shape",
    )
    for name in block:
        require(len(stages[name]) == layers, "missing layer")
    events = [
        (f"{i:02d}." + name, [length, *shape], stages[name][i])
        for i in range(layers)
        for name, shape in block.items()
    ]
    events.append(("final", [length, d], stages["final"][0]))
    for name, shape, changed in events:
        require(
            type(changed) is int and 0 <= changed <= math.prod(shape),
            f"count outside {name}",
        )
    require(summary["last_hidden"][0] <= stages["final"][0], "final count")
    require(
        sum(stages["k"]) == summary["K"][0] and sum(stages["v"]) == summary["V"][0],
        "inconsistent cache",
    )
    first = summary["first_recorded"]
    total = sum(sum(v) for v in stages.values())
    require((first is None) == (total == 0), "missing first difference")
    if first:
        name, shape, x = first
        validate_error(x, math.prod(shape), bf)
        require(
            (name, shape, x[0]) == next(e for e in events if e[2]),
            "wrong first observation",
        )
    return not (total or summary["scores"][0])


def hashes_match(base, compare, summary):
    require(
        len(base) == len(compare) == 3
        and all(HEX.fullmatch(h) for h in base + compare),
        "bad hash",
    )
    expected = [
        not summary["scores"][0],
        not (summary["K"][0] or summary["V"][0]),
        not summary["first_recorded"],
    ]
    require(
        [x == y for x, y in zip(base, compare, strict=True)] == expected,
        "inconsistent fingerprints",
    )


def parse(data, record, sources=False):
    labels = {}
    lines = data.decode().splitlines()
    for line in lines:
        tag, _, value = line.partition(" ")
        labels.setdefault(tag, []).append(value)

    def events(tag):
        return [json.loads(x, object_pairs_hook=ck.unique) for x in labels.get(tag, [])]

    key = record["key"]
    names = record["prompts"]
    device = record["device"]
    arch = ck.ARCH[key]
    bf = record["dtype"] == "bfloat16"
    extended = record.get("aligned", False)
    manifest = ck.load(ck.MANIFEST)[key]
    prompts = ck.load(ROOT / "prompts.json")
    expected = [
        name + " " + meta[1] for name, meta in sorted(manifest["files"].items())
    ]
    require(labels["checked"] == expected, "weights or metadata missing")
    if "ASIF" in labels:
        raw, end = labels["ASIF"]
        inputs = json.loads(raw, object_pairs_hook=ck.unique)
        require(
            end == "END study.py" and lines[-1] == "ASIF END study.py", "bad end marker"
        )
        require(set(inputs) == set(record["sources"]), "source list")
        for name, digest in inputs.items():
            require(
                HEX.fullmatch(digest) and name.startswith("tests/inference/qwen/"),
                "source hash",
            )
            if sources:
                code = subprocess.check_output(
                    ["git", "show", record["revision"] + ":" + name]
                )
                require(
                    hashlib.sha256(code).hexdigest() == digest, f"source differs {name}"
                )
    else:
        require(not record["sources"] and device == "cpu", "missing manifest")
    (env,) = events("environment")
    require(
        env["device"] == device
        and env["dtype"] == "torch." + record["dtype"]
        and env["threads"] == 1,
        "wrong runtime",
    )
    if device == "cuda":
        (hw,) = events("hardware")
        (arith,) = events("arithmetic")
        require(
            hw["device"] == record["hardware"] and hw["torch_cuda"] and hw["nvcc"],
            "GPU identity",
        )
        require(
            not (arith["half_reduced"] or arith["bfloat_reduced"]), "reduced precision"
        )
    (loaded,) = events("loaded")
    (end,) = events("complete")
    require(
        loaded["key"] == end["key"] == key and loaded["elapsed"] <= end["elapsed"],
        "wrong scale",
    )
    if device == "cuda":
        require(end["peak"] >= loaded["parameter_bytes"], "bad memory")
    require([v["name"] for v in events("finished")] == names, "incomplete prompts")
    anchors = events("anchor")
    require([v["name"] for v in anchors] == names, "anchor set")
    require(
        [v["rows"] for v in events("projection")] == [2, 3, 4, 8, 16, 32] * len(names),
        "readout panel",
    )
    for projection in events("projection"):
        validate_error(projection["error"], 151936, bf)
    comparisons = events("comparison")
    plans = record.get("plans", PLANS)
    cases = [(name, p) for name in names for p in plans]
    require([(s["name"], s["plan"]) for s in comparisons] == cases, "schedule set")
    for anchor in anchors:
        name = anchor["name"]
        n = len(prompts[name]["ids"])
        require(
            anchor["ids"] == prompts[name]["ids"]
            and anchor["kv_shape"] == [arch[3], 2, n, 8, 128],
            "prefix identity",
        )
        greedy = anchor["greedy"]
        require(
            len(greedy) == 5 and all(0 <= x < 151936 for x in greedy),
            "bad greedy sequence",
        )
        for v in comparisons:
            if v["name"] != name:
                continue
            u = v["summary"]
            same = assess(u, arch, n, extended, bf, greedy[0])
            hashes_match(anchor["hashes"], v["hashes"], u)
            require(
                (1 in v["shape_only"]) == (not u["scores"][0]), "projection control"
            )
            repeat = v["plan"] == "repeat"
            require(not repeat or same, "nondeterministic repeat")
            follow = v["common_inputs"]
            require(
                (follow is None) == (not (u["K"][0] or u["V"][0] or repeat)),
                "continuation missing",
            )
            if follow is not None:
                for (error, d), token in zip(follow, greedy[1:], strict=True):
                    validate_error(error, 151936, bf)
                    decision(d, token, error)
                    require(not repeat or not error[0], "resume changed")
    references = {a["name"]: a["hashes"] for a in anchors}
    for tag, modes in [
        ("fixed", ["base", "batch", "reverse", "split"]),
        ("aligned", ["base", "batch", "reverse", "split", "chunk7"]),
    ]:
        panel = events(tag)
        active = record.get(tag, False)
        require(
            [(r["name"], r["plan"]) for r in panel]
            == ([(s, t) for s in names for t in modes] if active else []),
            "incomplete " + tag,
        )
        for r in panel:
            require(r["tile"] == 32, "tile width")
            name = r["name"]
            assess(r["summary"], arch, len(prompts[name]["ids"]), extended, bf)
            hashes = r["hashes"]
            hashes_match(references[name], hashes, r["summary"])
            if r["plan"] == "base":
                references[name] = hashes
    if record.get("fixed"):
        exact = events("exact")
        require(len(exact) == 4 * len(names), "missing exact checks")
        for row in exact:
            s = row["checked_stats"]
            require(
                len(s) == 6
                and max(s) <= row["checked"]
                and 0 <= min(s)
                and min(row["changed"], 96) <= s[0] <= row["changed"],
                "dot sample",
            )
    permutation = events("permutation")
    require(
        [p["name"] for p in permutation] == (names if "reverse" in plans else []),
        "permutation count",
    )
    for p in permutation:
        name = p["name"]
        assess(p["summary"], arch, len(prompts[name]["ids"]), extended, bf)
        hashes = [
            s["hashes"]
            for s in comparisons
            if s["name"] == name and s["plan"] in ("batch", "reverse")
        ]
        hashes_match(*hashes, p["summary"])
    return comparisons


def schedule_corruption(data, record):
    """Keep JSON valid and bypass the envelope hash to test semantic checks."""
    lines = data.splitlines(keepends=True)
    for field in ("repeat", "shape", "norm", "linf"):
        tag = b"aligned " if field == "norm" else b"comparison "
        for i, line in enumerate(lines):
            if not line.startswith(tag):
                continue
            row = json.loads(line[len(tag) :])
            s = row["summary"]
            if field == "repeat" and row["plan"] == "repeat":
                ids = row["common_inputs"][1][1]["b"]
                ids[:2] = ids[:2][::-1]
            elif field == "shape" and s["scores"][0]:
                row["shape_only"] = [1]
            elif field == "linf" and s["decision"]["linf"]:
                s["decision"]["linf"] = 0
            elif (
                field == "norm"
                and s["first_recorded"]
                and s["first_recorded"][0] == "22.norm"
            ):
                s["first_recorded"][2][-1] = "7f80"
            else:
                continue
            altered = lines.copy()
            altered[i] = tag + json.dumps(row).encode() + b"\n"
            try:
                parse(b"".join(altered), record)
            except ValueError:
                break
            raise ValueError(f"accepted contradiction in {field}")
        else:
            raise ValueError(f"missing {field} probe")


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument(
        "--sources", action="store_true", help="require original git revisions"
    )
    args = cli.parse_args()
    index = ck.load(EVIDENCE / "index.json")
    require(bool(index), "empty index")
    for name, record in index.items():
        require(re.fullmatch("[a-z0-9-]+", name), "bad log label")
        data = gzip.decompress((EVIDENCE / (name + ".gz")).read_bytes())
        require(hashlib.sha256(data).hexdigest() == record["sha256"], "log hash")
        rows = parse(data, record, args.sources)
        # Bypass the digest deliberately to test the structural checks.
        for key in (
            b"checked model-",
            b'"plan":"repeat"',
            b'"kv_shape":[',
            b'"embedding":[0]',
            b"finished ",
            b"complete ",
        ):
            require(key in data, "missing negative control")
            try:
                parse(data.replace(key, b"broken", 1), record)
            except (ValueError, KeyError):
                continue
            raise ValueError(f"accepted mutation {key!r}")
        if name == "l4-8-bf":
            schedule_corruption(data, record)
        print(name, len(rows), "schedule reports and mutation controls passed")
    score_records.verify(EVIDENCE, validate_error, decision)


if __name__ == "__main__":
    main()
