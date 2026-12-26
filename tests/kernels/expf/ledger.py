"""Validate full coverage of the pinned x86 value comparisons, or stage a new run."""

import argparse
import collections
import gzip
import hashlib
import json
import struct
import sys
from pathlib import Path

import collect
import generate

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from tools.math32_history import old_scalar

ARCHIVE = collect.HERE / "results.gz"
PIN = "b3a48354b20ad2ac0599fd518b9994c83ff863814fa4e4cce020dcd585fd9c35"
ENVIRONMENT = "d190ec4d8290e6cee7174cbe3f203014b9bb6be301f4e51c872a5b2d8ac9ec04"
STRIDE = 1 << 23
HOST = 170648
NAMES = ["host", "via64", "mvec8", "mvec16", "old1", "old16", "fma4", "fma8"] + [
    f"rn{w}x{n}" for w in (4, 8) for n in (1, 2, 4, 8, 16, 32)
]
DISPATCH = ((0x4202422F, 0x56FC9F1B, 0x56FC9F1C), (0xC27C65D9, 0x11FA2992, 0x11FA2993))


def require(condition, why):
    if not condition:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tasks():
    # Enumerate independently of the collector. The checker rejects duplicate
    # and overlapping intervals even when the sum of reported counts is right.
    for cc, mode in (("clang", "masks"), ("glibc", "direct")):
        for i in range(32):
            yield cc, mode, i << 27, (i + 1) << 27
    for cc in ("clang", "gcc"):
        for mode in ("ordered", "mixed"):
            for i in range(512):
                yield cc, mode, i << 23, (i + 1) << 23


def pack(root, truth):
    metadata = (root / "environment.json").read_bytes()
    require(
        (root / "complete").read_bytes() == (sha(metadata) + "\n").encode(),
        "completion",
    )
    allowed = {collect.label(t) for t in tasks()} | {"environment.json", "complete"}
    require({p.name for p in root.iterdir()} == allowed, "shards")
    records = [
        collect.read(root / collect.label(t), metadata, t).decode("ascii")
        for t in tasks()
    ]
    # Lane sums are independent coverage checks, not equality proofs. Each
    # value comparison ran on the original 32-bit words inside the C process.
    sums = {}
    for lo in (i * STRIDE for i in range(512) if 101 <= i % 256 < 134):
        data = generate.path(truth, lo).read_bytes()
        view = memoryview(data).cast("I")
        sums[f"{lo:08x}"] = [sum(view[j::16]) for j in range(16)]
    generate.verify(truth, collect.TRUTH)
    return {"environment": metadata.decode(), "sums": sums, "records": records}


def total(base, lane, sums):
    """Expected active count and word sum of one lane of a full exponent bin."""
    exponent = (base >> 23) & 255
    count = STRIDE // 16
    if 101 <= exponent < 134:
        return count, sums[f"{base:08x}"][lane]
    if exponent < 101:
        return 0, count * 0x3F800000
    inf = 0 if base >> 31 else 0x7F800000
    if exponent < 255:
        return 0, count * inf
    # Quiet bit set in both halves, except for exactly +/-infinity.
    initial = base + 0x400000 + lane
    return 0, count * (initial + 8 * (count // 2 - 1)) + (
        inf - initial if lane == 0 else 0
    )


def witness(base, mixed, fields, truth):
    x, y, z = (int(s, 16) for s in fields[5:])
    distance = int(fields[4])
    if not int(fields[1]):
        require((distance, x, y, z) == (0, 0, 0, 0), "spurious mismatch")
        return
    inv = x ^ ((((x & 15) * 316) & 511) << 23) if mixed else x
    require(
        base <= inv < base + STRIDE
        and 0 <= y <= 0x7F800000
        and 0 <= z <= 0x7F800000
        and abs(y - z) == distance > 0,
        "error witness",
    )
    if truth:
        with generate.path(truth, x // STRIDE * STRIDE).open("rb") as f:
            f.seek(4 * (x % STRIDE))
            require(
                struct.unpack("<I", f.read(4)) == (z,), "wrong reference at witness"
            )


def vector(lines, task, sums, truth):
    _, mode, lo, hi = task
    mixed = mode == "mixed"
    count = expected = 0
    for lane in range(16):
        shift = ((lane * 316) & 511) << 23 if mixed else 0
        n, t = total(lo ^ shift, lane, sums)
        count += n
        expected += t
    require(
        lines[0] == f"{mode} {lo:x} {hi:x} {STRIDE} {count} {expected:016x}",
        "interval or reference sum",
    )
    tab = {}
    for name, line in zip(NAMES, lines[1:], strict=True):
        row = line.split()
        require(len(row) == 8 and row[0] == name, "method")
        wrong, diff = int(row[1]), int(row[2])
        word_sum, gap = int(row[3], 16), int(row[4])
        require(
            0 <= wrong <= STRIDE
            and 0 <= diff <= STRIDE
            and gap <= 3
            and abs(expected - word_sum) <= gap * wrong,
            "error counts",
        )
        witness(lo, mixed, row, truth)
        tab[name] = wrong, diff, word_sum, gap
    errors, zero, host, distance = tab["host"]
    require(zero == 0 and distance <= 1, "scalar host")
    for name in ("fma4", "fma8"):
        require(tab[name] == tab["host"], "host reproduction")
    for name in NAMES:
        if name in ("via64", "old1", "old16") or name.startswith("rn"):
            require(tab[name] == (0, errors, expected, 0), "direct rounding")
    require(tab["mvec8"] == tab["mvec16"], "different vector library summaries")
    m, d, _, _ = tab["mvec8"]
    require(abs(m - errors) <= d <= m + errors, "vector library distances")
    return host, (count, errors, m, d, tab["mvec8"][-1])


def direct(lines, lo, hi):
    hits = [f"{x:08x} {a:08x} {b:08x}" for x, a, b in DISPATCH if lo <= x < hi]
    require(lines[:-1] == hits, "dispatch witnesses")
    a, b, n, d, s, t = lines[-1].split()
    require(
        (int(a, 16), int(b, 16), int(n), int(d)) == (lo, hi, hi - lo, len(hits))
        and int(t, 16) - int(s, 16) == len(hits),
        "dispatch range",
    )
    return int(t, 16)


def mask(lines, lo, hi):
    hits = sum(1 << i for i, (x, *_) in enumerate(DISPATCH) if lo <= x < hi)
    fields = " ".join(str(hits if m & 2 else 0) for m in range(32))
    require(lines == [f"{lo:x} {hi:x} {hi - lo} {fields}"], "contraction mask")


def validate(ledger, truth=None, pinned=True):
    env = ledger["environment"]
    if pinned:
        require(sha(env.encode()) == ENVIRONMENT, "environment")
    identity = json.loads(env)
    sources = collect.sources()
    if pinned:
        sources = old_scalar(sources)
    require(identity["sources"] == sources, "stale exponential sources")
    require(identity["offsets"] == ["7cae0", "96e60"], "different dispatch")
    sums = ledger["sums"]
    require(len(sums) == 66 and all(len(v) == 16 for v in sums.values()), "lane sums")
    refs = {}
    glibc = {}
    subtotal = collections.Counter()
    results = {}
    for task, data in zip(tasks(), ledger["records"], strict=True):
        cc, mode, lo, hi = task
        lines = data.splitlines()
        if mode == "masks":
            mask(lines, lo, hi)
        elif mode == "direct":
            glibc[lo >> 27] = direct(lines, lo, hi)
        else:
            host, summary = vector(lines, task, sums, truth)
            if mode == "ordered" and cc == "clang":
                subtotal[lo >> 27] += host
            if cc == "clang":
                refs[mode, lo] = data
            else:
                require(data == refs[mode, lo], "different compiler reports")
            v = results.setdefault((cc, mode), [0] * 5)
            for i in range(4):
                v[i] += summary[i]
            v[4] = max(v[4], summary[4])
    require(subtotal == glibc, "direct host sums")
    require(
        len(results) == 4
        and all(
            v == [66 * STRIDE, HOST, 94814606, 94855680, 3] for v in results.values()
        ),
        "wrong totals",
    )


def challenge(ledger):
    records = ledger["records"]

    def mutant(i, data, reason):
        saved = records[i]
        require(saved != data, "inert mutation")
        records[i] = data
        try:
            validate(ledger)
        except ValueError as e:
            if str(e) != reason:
                raise
        else:
            raise ValueError(f"accepted mutation {reason}")
        finally:
            records[i] = saved

    mutant(8, records[8].replace(" 1 1 ", " 1 0 ", 1), "contraction mask")
    mutant(40, records[40].replace("56fc9f1c", "56fc9f1b"), "dispatch witnesses")
    mutant(64, records[65], "interval or reference sum")
    mutant(64, records[64].replace("rn4x1 ", "rn4x2 ", 1), "method")
    mutant(64, records[64].replace("rn8x8 0 0 ", "rn8x8 0 1 "), "direct rounding")
    idx = 64 + (0x3E000000 >> 23)
    mutant(idx, records[idx].replace("fma4 4373 0", "fma4 4373 1"), "host reproduction")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", type=Path, help="pack a completed run for review")
    p.add_argument("--truth", type=Path, default=generate.HERE)
    p.add_argument("--output", type=Path)
    p.add_argument(
        "--objects", action="store_true", help="compare live binaries and dispatch"
    )
    args = p.parse_args()
    if args.stage:
        if not args.output or args.objects:
            p.error("--stage needs a new --output and already checks the host")
        ledger = pack(args.stage, args.truth)
        require(json.loads(ledger["environment"]) == collect.identity(), "host changed")
        validate(ledger, args.truth, pinned=False)
        body = (
            json.dumps(ledger, sort_keys=True, separators=(",", ":")) + "\n"
        ).encode()
        with args.output.open("xb") as f:
            f.write(gzip.compress(body, mtime=0))
        print("Staged ledger for review", sha(body))
        return
    if args.output:
        p.error("--output needs --stage")
    body = gzip.decompress(ARCHIVE.read_bytes())
    require(sha(body) == PIN, "damaged exponential ledger")
    ledger = json.loads(body)
    validate(ledger)
    if args.objects:
        host = collect.identity()
        host["sources"] = old_scalar(host["sources"])
        require(
            json.loads(ledger["environment"]) == host,
            "host or binary mismatch",
        )
        print("Matched current exponential objects, CPU and dispatch")
    print(f"Exponential ledger 4294967296 words x 2 layouts x 2 compilers sha256={PIN}")
    challenge(ledger)
    print("Rejected changed dispatch, mask, interval, method, rounded and host results")


if __name__ == "__main__":
    main()
