"""Test the two-row logit selection counterexamples on the pinned CPU build."""

import argparse
import struct
import subprocess
from dataclasses import dataclass
from io import BytesIO

from greedy import STRIDE, VOCAB, check_state, require, state_size, words
from llama import BIN, MODEL, WEIGHTS
from matrix import greedy
from readout_math import activation, add, bf16, norm
from team import IMAGES, Request, Team, teacher
from trial import digest

CASES = (("[xd", (75, 15393), (77, 28)), ('."l', (1270, 92), (23, 1764)))
K = (576, 576, 1536, 576)
M = (1536, 1536, 576, VOCAB)
OFFSETS = (217764832, 215995360, 214225888, 1785568)
NORM_OFFSETS = (219534304, 270883552)
EPS = 0x3727C5AC
HIDDEN = ((1326,), (205, 948))
FINAL = ((109, 192, 241, 289, 507), (377,))
EXPECTED_FLIPS = {
    (0, 0, 1): [1],
    (0, 0, 2): [1],
    (0, 0, 3): list(range(16, 32)),
    (0, 15, 1): [1],
    (0, 15, 2): [1],
    (0, 15, 3): list(range(16, 32)),
    (1, 0, 1): [2, 3],
    (1, 0, 2): [2, 3],
    (1, 0, 3): [1],
    (1, 15, 1): [],
    (1, 15, 2): [],
    (1, 15, 3): [1],
}
PLAIN_HASH = "2fa085a8e93728808f8668a3ca006727ea06e3305fa877e248f046c5e23d14c4"
TRACE_HASH = "04e569be19d47ab97fd00e1338d8ce3118f8acfa2c9507a9f5677181ed039ac2"


@dataclass(frozen=True)
class Run:
    scores: bytes
    kv: bytes
    b: tuple
    c: tuple
    act: bytes
    norms: tuple

    @property
    def final(self):
        return self.scores[-STRIDE:]

    @property
    def top(self):
        return next(greedy(self.final))

    def bits(self, i):
        return memoryview(self.final).cast("I")[i]


def plans(j, trace):
    first = [(2, 0, 0), (3, 15, 0), (1, 0, 0)]
    yield from first
    if trace:
        for mode in range(15):
            yield 3, mode, 0
    yield from [first[1], first[0], first[2]]
    if trace:
        for where, indices in enumerate((HIDDEN[j], HIDDEN[j], FINAL[j]), 1):
            for edit in range(1, 1 << len(indices)):
                for mode in (0, 15):
                    yield 3, mode, (where << 8) | edit


def read(raw, trace):
    f = BytesIO(raw)
    if trace:
        require(
            f.read(48) == struct.pack("<6Q", *OFFSETS, *NORM_OFFSETS),
            "changed GGUF offsets",
        )
    same = {}
    for j, (text, ids, _) in enumerate(CASES):
        for mask, mode, change in plans(j, trace):
            n = mask.bit_count()
            require(
                f.read(20) == words([*ids, mask, mode, change]),
                "wrong ID, output mask or edit",
            )
            b, c = [], []
            act = b""
            norms = []
            if trace:
                b, c = [None] * 4, [None] * 4
                for pos in range(4):
                    if pos in (0, 3):
                        require(f.read(4) == words([EPS]), "wrong epsilon")
                        norms.append((f.read(4 * 576 * n), f.read(4 * 576 * n)))
                    if pos == 2:
                        act = f.read(4 * K[2] * n)
                    (i,) = struct.unpack("<I", f.read(4))
                    require(
                        (i in (0, 1) if pos < 2 else i == pos) and b[i] is None,
                        "unexpected matrix",
                    )
                    b[i] = f.read(2 * K[i] * n)
                    c[i] = f.read(4 * M[i] * n)
                require(b[0] == b[1], "different parallel FFN inputs")
            scores, kv = f.read(STRIDE * n), f.read(state_size(2))
            check_state(kv, 2)
            require(not trace or c[3] == scores, "different terminal scores")
            r = Run(scores, kv, tuple(b), tuple(c), act, tuple(norms))
            require(
                same.setdefault((text, mask, mode, change), r) == r,
                "inconsistent repeats",
            )
    require(not f.read(1), "trailing data")
    return same


def delta(a, b, fmt):
    x, y = (memoryview(z).cast(fmt) for z in (a, b))
    return [
        (i, hex(u), hex(v)) for i, (u, v) in enumerate(zip(x, y, strict=True)) if u != v
    ]


def swap(src, other, size, indices, subset):
    """Change only the named words of the last row."""
    a = bytearray(src)
    for k, index in enumerate(indices):
        if subset & (1 << k):
            at = len(src) // 2 + size * index
            require(
                len(src) == len(other)
                and at + size <= len(src)
                and a[at : at + size] != other[at : at + size],
                "empty or invalid swap",
            )
            a[at : at + size] = other[at : at + size]
    return bytes(a)


def math(records, weights=None):
    """Follow both rows of every policy and intervention, including discarded positions.

    When `weights` is provided (from pinned GGUF), also independently replays
    both RMSNorm stages against the model weights.
    """
    outputs = {}
    for (text, mask, mode, change), r in records.items():
        idx = next(i for i, c in enumerate(CASES) if c[0] == text)
        where, subset = divmod(change, 256)
        other = records[text, 3, 15 - mode, 0]
        (skip, prepared), (after, final) = r.norms
        require(
            after
            == words(
                tuple(
                    add(u, v)
                    for u, v in zip(
                        memoryview(r.c[2]).cast("I"),
                        memoryview(skip).cast("I"),
                        strict=True,
                    )
                )
            ),
            "residual",
        )
        if weights is not None:
            for layer, (x, y) in enumerate(r.norms):
                for p in range(0, len(x), 4 * 576):
                    row, _ = norm(x[p : p + 4 * 576], weights[layer], EPS)
                    require(row == y[p : p + 4 * 576], "RMSNorm mismatch")
        require(bf16(prepared) == r.b[0] == r.b[1], "input activation mismatch")
        gate = (
            swap(r.c[1], other.c[1], 4, HIDDEN[idx], subset) if where == 1 else r.c[1]
        )
        require(activation(r.c[0], gate) == r.act, "SwiGLU mismatch")
        hidden, last = bf16(r.act), bf16(final)
        if where == 2:
            hidden = swap(hidden, other.b[2], 2, HIDDEN[idx], subset)
        if where == 3:
            last = swap(last, other.b[3], 2, FINAL[idx], subset)
        require((hidden, last) == r.b[2:], "hidden or head BF16 mismatch")
        for i in range(4):
            for p in range(mask.bit_count()):
                x = r.b[i][2 * K[i] * p : 2 * K[i] * (p + 1)]
                y = r.c[i][4 * M[i] * p : 4 * M[i] * (p + 1)]
                require(
                    outputs.setdefault((i, (mode >> i) & 1, x), y) == y,
                    "inconsistent dot outputs",
                )
        if change:
            base = records[text, 3, mode, 0]
            require(
                base.norms[0] == r.norms[0] and base.c[:2] == r.c[:2], "upstream change"
            )
            for a, b in [
                (base.act, r.act),
                *zip(base.b, r.b),
                *zip(base.c, r.c),
                *zip(base.norms[1], r.norms[1]),
            ]:
                require(
                    a[: len(a) // 2] == b[: len(b) // 2],
                    "first row changed during swap",
                )
    return len(outputs)


def verify_records(records, plain, *, weights=None, verbose=False):
    distinct_rows = math(records, weights)
    for tag, r in plain.items():
        other = records[tag]
        require(
            r.scores == other.scores and r.kv == other.kv,
            "interposition changed results",
        )
    for j, (text, ids, (x, y)) in enumerate(CASES):
        last, first = records[text, 2, 0, 0], records[text, 1, 0, 0]
        all_rows = [records[text, 3, mode, 0] for mode in range(16)]
        base = all_rows[0]
        for k in range(4):
            for name in ("b", "c"):
                require(
                    getattr(first, name)[k] + getattr(last, name)[k]
                    == getattr(base, name)[k],
                    "one- and two-column row dots disagree",
                )
        require(all(r.kv == last.kv for r in [first, *all_rows]), "different KV")
        require(
            first.act + last.act == base.act
            and first.scores + last.scores == base.scores,
            "inconsistent selected positions",
        )
        for k in range(2):
            for l in range(2):
                require(
                    first.norms[k][l] + last.norms[k][l] == base.norms[k][l],
                    "RMSNorm selection changed",
                )
        for i, r in enumerate(all_rows):
            require(
                r.top == (x if i & (2 if j == 0 else 6) else y),
                "unexpected policy winner",
            )
        for mode in (0, 15):
            for where, indices in enumerate((HIDDEN[j], HIDDEN[j], FINAL[j]), 1):
                flips = []
                for subset in range(1, 1 << len(indices)):
                    r = records[text, 3, mode, (where << 8) | subset]
                    require(last.kv == r.kv, "KV changed in intervention")
                    if r.top != all_rows[mode].top:
                        flips.append(subset)
                require(
                    flips == EXPECTED_FLIPS[(j, mode, where)],
                    f"unexpected flip set {(j, mode, where)}: {flips}",
                )
        if verbose:
            print(
                f"{text} {ids} kv={digest(last.kv)} stock_mask2={last.top} stock_mask3={all_rows[15].top}"
            )
    if verbose:
        print(
            f"independent word arithmetic: {norm.cache_info()}, distinct matrix rows {distinct_rows}"
        )
    return distinct_rows


def check(records, plain, *, verbose=True):
    weights = None
    if MODEL.exists():
        model = MODEL.read_bytes()
        require(digest(model) == WEIGHTS, "weights")
        weights = tuple(model[i : i + 4 * 576] for i in NORM_OFFSETS)
    return verify_records(records, plain, weights=weights, verbose=verbose)


def capture(binary, cpu):
    return subprocess.check_output(
        ["taskset", "-c", str(cpu), str(BIN / binary), str(MODEL), str(cpu)]
    )


def check_team_controls(records, cpu, images, counts):
    """Verify both readout witnesses across worker counts, link layouts, and sanitizers.

    - Stock mode '0' reproduces the exact mask-dependent divergence from `records`
      (mask 2 = last row only vs mask 3 = all rows).
    - Verified row-order modes ('S', '2', 'R', 'V', 'U') eliminate the divergence:
      mask 2 and mask 3 agree bit-for-bit on final logits and KV across every
      worker count (1, 2, 4, 8), both link layouts, and ASan/UBSan.
    """
    serial_ref = {}
    for text, ids, (w_batch, w_last) in CASES:
        raw = words(ids)
        req_last = Request(raw, 2, False)
        req_all = Request(raw, 2, True)
        want_stock_last = records[text, 2, 0, 0].final + records[text, 2, 0, 0].kv
        want_stock_all = records[text, 3, 15, 0].scores + records[text, 3, 15, 0].kv
        for image in images:
            for count in counts:
                team = Team(cpu, count)
                with teacher(image, team) as run:
                    _, out0_last = run("0", req_last)
                    _, out0_all = run("0", req_all)
                    require(
                        out0_last == want_stock_last,
                        f"{image}/{count} {text} stock mask2 mismatch",
                    )
                    require(
                        out0_all == want_stock_all,
                        f"{image}/{count} {text} stock mask3 mismatch",
                    )
                    require(
                        next(greedy(out0_last[:STRIDE])) == w_last, "stock mask2 winner"
                    )
                    require(
                        next(greedy(out0_all[STRIDE : 2 * STRIDE])) == w_batch,
                        "stock mask3 winner",
                    )
                    for mode in ("S", "2", "R", "V", "U"):
                        _, o_last = run(mode, req_last)
                        _, o_all = run(mode, req_all)
                        require(
                            o_last[:STRIDE] == o_all[STRIDE : 2 * STRIDE],
                            f"{image}/{count} {text} mode {mode}: mask2 vs mask3 logit mismatch",
                        )
                        require(
                            o_last[STRIDE:] == o_all[2 * STRIDE :],
                            f"{image}/{count} {text} mode {mode}: mask2 vs mask3 KV mismatch",
                        )
                        ref = serial_ref.setdefault(text, o_all)
                        require(
                            o_all == ref,
                            f"{image}/{count} {text} mode {mode}: differs from serial",
                        )
    print(
        f"readout team controls PASS: {list(images)} × workers={list(counts)} × 2 prompts "
        "(stock reproduces 28↔77 & 1764↔23; S/2/R/V/U bit-exact across mask2/mask3 & all workers)"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cpu", type=int, default=15)
    p.add_argument(
        "--live", action="store_true", help="run build/readout{,-plain} live"
    )
    p.add_argument(
        "--sanitize",
        action="store_true",
        help="also run build/readout-sanitize and team-sanitize",
    )
    p.add_argument(
        "--team",
        action="store_true",
        help="verify team/team-alt worker & layout controls",
    )
    args = p.parse_args()

    if args.live:
        trace_raw = capture("readout", args.cpu)
        plain_raw = capture("readout-plain", args.cpu)
        require(digest(trace_raw) == TRACE_HASH, "live readout trace hash mismatch")
        require(digest(plain_raw) == PLAIN_HASH, "live readout plain hash mismatch")
        if args.sanitize:
            san_raw = capture("readout-sanitize", args.cpu)
            require(san_raw == trace_raw, "readout-sanitize differs from readout")
        records = read(trace_raw, True)
        plain = read(plain_raw, False)
        check(records, plain, verbose=True)
    else:
        from readout_evidence import load

        trace_raw, plain_raw = load()
        records = read(trace_raw, True)
        plain = read(plain_raw, False)
        check(records, plain, verbose=True)

    if args.team:
        check_team_controls(records, args.cpu, IMAGES, (1, 2, 4, 8))
    if args.sanitize:
        check_team_controls(records, args.cpu, ("team-sanitize",), (1, 4))


if __name__ == "__main__":
    main()
