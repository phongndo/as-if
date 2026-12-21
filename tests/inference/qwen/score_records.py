"""Check the retained decisions using exact rationals and IEEE neighbours.

This covers the published subset of dot products. The complete vocabulary
is recomputed by the model replay, which also binds the private frames.
"""

import ast
import gzip
import hashlib
import itertools
import json
import re
import struct
from fractions import Fraction
from functools import cache


def require(test, reason):
    if not test:
        raise ValueError(reason)


def rational(text):
    m, e = text.split("*2^")
    return int(m) * Fraction(2) ** int(e)


@cache
def value(word, bits):
    # Widen the encoded BF16 to binary32 before decoding. Python binary64
    # represents every finite binary32 number exactly.
    raw = (word << (32 - bits)).to_bytes(4, "big")
    return Fraction(struct.unpack(">f", raw)[0])


def nearest(x, bits):
    """Binary search positive finite encodings. These scores are small."""
    lo = 0
    hi = 0x7F7FFFFF >> (32 - bits)
    require(abs(x) <= value(hi, bits), "score out of range")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if value(mid, bits) <= abs(x):
            lo = mid
        else:
            hi = mid
    word = min((lo, hi), key=lambda i: (abs(abs(x) - value(i, bits)), i % 2))
    return word + ((x < 0) << (bits - 1))


def head(block):
    lines = block.splitlines()
    (counts, leaders, digests) = lines[:3]
    counts_match = re.fullmatch(
        r"mismatch (\d+) via32 vs direct (\d+) checked separately (\d+) all 151936",
        counts,
    )
    if not counts_match:
        raise ValueError("missing readout")
    mismatches, doubles, cross = map(int, counts_match.groups())
    require(cross >= 5 and cross <= 151936 and mismatches <= 151936, "row counts")
    a, b, tied = map(json.loads, re.findall(r"\[[0-9, ]+\]", leaders))
    require(re.fullmatch(r"digests( [a-f0-9]{64}){3}", digests), "readout hashes")
    exact, measured, direct = {}, {}, {}
    changes = 0
    for line in lines[3:]:
        if not line.startswith("score "):
            break
        _, i, _, total, _, observed, _, rn, _, via = line.split()
        index = int(i)
        require(index not in exact and 0 <= index < 151936, "score ID")
        x = rational(total)
        exact[index] = x
        measured[index] = value(int(observed, 16), 16)
        direct[index] = value(int(rn, 16), 16)
        require(nearest(x, 16) == int(rn, 16), "incorrect direct rounding")
        wide = value(nearest(x, 32), 32)
        require(nearest(wide, 16) == int(via, 16), "incorrect via32")
        changes += int(rn != via)
    require(changes == doubles, "missing double rounding")
    for order, data in [(a, measured), (b, exact)]:
        require(order == sorted(data, key=lambda j: (-data[j], j))[:5], "leader order")
    maximum = max(direct.values())
    require(tied == sorted(i for i in direct if direct[i] == maximum), "wrong tie")
    gap = exact[b[0]] - exact[b[1]]
    return a, b, gap, digests, measured[a[0]] - measured[a[1]]


def heads(text):
    return [head("mismatch " + s) for s in text.split("\nmismatch ")[1:]]


def events(log, label):
    return [
        line[len(label) + 1 :]
        for line in log.splitlines()
        if line.startswith(label + " ")
    ]


def paths(text, native, anchor):
    rows = heads(text)
    greedy = {}
    for line, top, (a, b, gap, digest, _) in zip(
        events(text, "path"), events(text, "top"), rows, strict=True
    ):
        name, plan, position, tail = line.split(" ", 3)
        history = greedy.setdefault((name, plan), [])
        require(
            position == str(len(history))
            and tail == f"exact inputs {history} common True",
            "inconsistent history",
        )
        fields = top.split()
        require(
            fields[:3] == [name, plan, position]
            and list(map(int, fields[3:6])) == [a[0], *b[:2]]
            and Fraction(float(fields[6])) == gap,
            "path leader",
        )
        if name == "sequence" and position == "2":
            require(digest == native[plan][3], "different last head")
        history.append(b[0])
    require(
        events(text, "exact path") == [f"{n} {p} {g}" for (n, p), g in greedy.items()],
        "path mismatch",
    )
    for line in events(text, "initial"):
        name, plan, hashes = line.split(" ", 2)
        require(ast.literal_eval(hashes) == anchor[name, plan], "prefix disagreement")


def crossed(data, host, device, validate_error, decision):
    report = data["exchange"]
    local = data["reverse"]
    binds = [
        s
        for log in (host, local, device)
        for s in log.splitlines()
        if s.startswith(("exchange ", "resumed "))
    ]
    require(len(binds) == 7 and binds == report.splitlines()[:7], "transfer transcript")
    origins = {}
    for label, log in [("cpu", host), ("cuda", device)]:
        first = json.loads(events(log, "anchor")[0])
        require(
            first["name"] == "sequence"
            and first["greedy"][:-1] == [2619, 525, 220, 17],
            "wrong native inputs",
        )
        origins[label] = first
    modes = {}
    for item, choice in zip(events(report, "resumed"), [0, 1, 3, 2], strict=True):
        decoder, origin, rest = item.split(" ", 2)
        ids, sha = rest.rsplit(" ", 1)
        require(sha == origins[origin]["hashes"][1], "wrong imported cache")
        name = decoder + "/" + origin
        require(
            events(report, "greedy")[choice] == name + " " + ids,
            "different resumed choice",
        )
        modes[name] = json.loads(ids)
        if decoder == origin:
            require(modes[name] == origins[origin]["greedy"][1:], "native continuation")
    hc = {}
    for label, row, desc in zip(
        events(report, "readout"),
        heads(report),
        events(report, "exact gap"),
        strict=True,
    ):
        key = label.split()[0]
        require(label == key + " after [2619, 525]" and key not in hc, "wrong inputs")
        a, b, gap, _, margin = row
        i, j, length, approx = desc.split()
        require(
            [int(i), int(j)] == b[:2]
            and gap == rational(length) == Fraction(float(approx)),
            "exact gap disagrees",
        )
        hc[key] = (a, margin)
    require(len(hc) == len(modes) == 4 and set(hc) == set(modes), "missing decoder")
    pairs = sorted(itertools.combinations(sorted(hc), 2))
    expected = sorted(tuple(label.split()) for label in events(report, "pair"))
    require(expected == pairs, "missing pairing")
    scores = {}
    for group in report.split("\npair ")[1:]:
        label, hidden, append, *steps = group.splitlines()
        for line, n in [(hidden, 16384), (append, 294912)]:
            validate_error(ast.literal_eval(line.split(" ", 1)[1]), n, True)
        require(len(steps) == 4, "missing step")
        for i, line in enumerate(steps):
            error, details = line.split(" {")
            require(error.startswith(f"step {i} "), "bad step index")
            delta = ast.literal_eval(error.split(" ", 2)[2])
            d = json.loads("{" + details)
            validate_error(delta, 151936, True)
            decision(d, None, delta)
            for mode, side, m in zip(label.split(), "ab", d["margin"], strict=True):
                observation = (d[side], Fraction(m))
                require(
                    scores.setdefault((mode, i), observation) == observation
                    and d[side][0] == modes[mode][i],
                    "pairwise disagreement",
                )
                if i == 1:
                    require(hc[mode] == observation, "readout and continuation differ")
    return heads(report)[0]


def screening(text, report):
    blocks = text.split("\npath ")[1:]
    require(len(blocks) == 16, "missing oracle heads")
    for block, line in zip(blocks, events(report, "decision"), strict=True):
        label, seed, winner, count, score = line.split()
        require(label == "-".join(block.split()[:3]), "different hidden row")
        require(
            0 <= int(seed) < 151936 and 1 <= int(count) <= 151936, "bad screening count"
        )
        top = events(block, "top")[0].split()
        require(winner == top[4], "wrong screened winner")
        (row,) = events(block, "score " + winner + " exact")
        require(
            Fraction(int(score), 1 << 96) == rational(row.split()[0]),
            "wrong exact score",
        )


def verify(folder, validate_error, decision):
    hashes = {
        name: sha
        for sha, name in (
            line.split() for line in (folder / "SHA256SUMS").read_text().splitlines()
        )
    }
    labels = ["exchange", "reverse", "readout", "transformers", "paths", "screen"]
    require(sorted(hashes) == sorted(s + ".txt" for s in labels), "missing record")
    data = {}
    for name in labels:
        path = folder / (name + ".txt")
        raw = path.read_bytes()
        require(
            hashlib.sha256(raw).hexdigest() == hashes[path.name],
            "wrong " + name + " digest",
        )
        data[name] = raw.decode()
    host, device = [
        gzip.decompress((folder / (s + ".gz")).read_bytes()).decode()
        for s in ("zen5-8-fixed", "l4-8-bf")
    ]
    anchor = {}
    for tag in ("anchor", "comparison"):
        for line in events(host, tag):
            a = json.loads(line)
            anchor[a["name"], a.get("plan", "base")] = a["hashes"]
    native = dict(zip(("base", "sdpa"), heads(data["readout"]), strict=True))
    require(
        crossed(data, host, device, validate_error, decision) == native["base"],
        "different CPU head",
    )
    paths(data["paths"], native, anchor)
    screening(data["paths"], data["screen"])
    for name, src, dst in [
        ("exchange", "582082633601", "580082633601"),
        ("reverse", "resumed cpu cuda [525, 220", "resumed cpu cuda [525, 221"),
        ("exchange", "570451475*2^-34", "570451475*2^-35"),
    ]:
        require(src in data[name], "mutation target missing")
        try:
            crossed(
                {**data, name: data[name].replace(src, dst, 1)},
                host,
                device,
                validate_error,
                decision,
            )
        except ValueError:
            continue
        raise ValueError("contradictory transcript survived")
    print(
        "retained dyadic scores, decision paths, transfer joins and corruption controls passed"
    )
