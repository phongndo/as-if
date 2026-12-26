"""Apply the softmax winner guard to archived binary32 readout rows.

Both recorded streams come from two selected prompts. Count each distinct
score vector once across masks, repeated calls and numerical interventions.
At unit scale certify the winner from the peak and check its margin. Only
the separate synthetic calibration normalizes whole vectors. It uses
correctly rounded exponentials, left-to-right sums and rounded divisions.
"""

import hashlib
import struct
import sys
from collections import Counter
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple

from head_query_records import check_positions, positions, ranked

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tests.cross import binary32 as fp
from tests.observations.softmax import G0, G1, evaluate, first

if TYPE_CHECKING:
    from benchmarks.greedy import VOCAB, require
    from benchmarks.readout import CASES, plans, read
    from benchmarks.readout_evidence import load
else:
    sys.path.insert(0, str(ROOT / "benchmarks"))
    from greedy import VOCAB, require
    from readout import CASES, plans, read
    from readout_evidence import load

KV = {
    "[xd": "8a78985eb339ffa664daed38640e4aaaa3159a241925cc7c2b593fa647e45cef",
    '."l': "d0b798a423518345a95bad355ad6064ef351a4a164fd21e4e636667f06da208d",
}
# (prompt, mask, reduction mode, intervention) -> first two tokens and words.
STOCK = {
    ("[xd", 1, 0, 0): (198, 0x419F2D9E, 260, 0x419EE7CE),
    ("[xd", 2, 0, 0): (28, 0x41F63E22, 77, 0x41F63C0D),
    ("[xd", 3, 15, 0): (77, 0x41F638DF, 28, 0x41F62EC6),
    ('."l', 1, 0, 0): (260, 0x41950C61, 28, 0x41947B0D),
    ('."l', 2, 0, 0): (1764, 0x41EF17C5, 23, 0x41EF16FD),
    ('."l', 3, 15, 0): (23, 0x41EF19A5, 1764, 0x41EF1976),
}
# These real mode-2 values once appeared under the mode-15 heading.
GATE_ONLY = {
    "[xd": (77, 0x41F638DC, 28, 0x41F62EC7),
    '."l': (23, 0x41EF19A5, 1764, 0x41EF1975),
}


def archive():
    # The shared decoder checks the hashes of both complete streams.
    trace, plain = load()
    runs, stock = read(trace, True), read(plain, False)
    require(
        [(t, ids) for t, ids, _ in CASES]
        == [("[xd", (75, 15393)), ('."l', (1270, 92))],
        "changed prompt tokens",
    )
    for traced, records, keys, outputs in (
        (True, runs, 116, 236),
        (False, stock, 6, 16),
    ):
        tags = [(t, *p) for i, (t, _, _) in enumerate(CASES) for p in plans(i, traced)]
        # read checks every repeat before returning one entry per tag.
        require(set(records) == set(tags) and len(records) == keys, "readout tags")
        require(sum(mask.bit_count() for _, mask, _, _ in tags) == outputs, "row count")
        for (text, _, _, _), r in records.items():
            require(hashlib.sha256(r.kv).hexdigest() == KV[text], "readout cache")
    require(stock.keys() == STOCK.keys(), "wrong unmodified readout plan")
    for tag, r in stock.items():
        require(r.scores == runs[tag].scores, "stock trace changed the score words")

    roles, unedited = positions(runs), positions(stock)
    require(
        unedited.items() <= roles.items()
        and Counter(unedited.values()) == dict.fromkeys(roles.values(), 2)
        and Counter(roles.values())
        == {("[xd", False): 4, ("[xd", True): 64, ('."l', False): 2, ('."l', True): 4},
        "wrong prompt or position for a distinct score row",
    )
    selected = {tag: r.final for tag, r in stock.items()}
    alternatives = {t: runs[t, 3, 2, 0].final for t in KV}
    return roles, selected, alternatives


def peak_forces_index(index: int, peak: int) -> bool:
    """Serial binary32 softmax. A strictly lower word is at least 2^-23 away
    for M > 1 or M <= -1. Only a tie with an earlier token can hurt.
    """
    return index == 0 or fp.units(peak) > fp.UNIT or fp.units(peak) <= -fp.UNIT


class Margin(NamedTuple):
    leaders: tuple[int, int, int, int]
    gap: int
    earlier_gap: int


def inspect(row: bytes) -> Margin:
    words = struct.unpack(f"<{VOCAB}I", row)
    ranks = ranked(row)  # Reject nonfinite scores and identify both zero signs.
    w = ranks.index(max(ranks))
    require(w == max(range(VOCAB), key=lambda i: fp.units(words[i])), "rank ordering")
    require(w > 0 and ranks.count(ranks[w]) == 1, "unexpected peak or tie")
    peak = words[w]
    require(peak_forces_index(w, peak), "uninformative maximum")
    require(fp.sub(peak, peak - 1) == 0x36000000, "expected spacing 2^-19")
    # Check the nearest rival and the nearest one that could win a tie.
    rival = max((i for i in range(VOCAB) if i != w), key=ranks.__getitem__)
    earlier = max(range(w), key=ranks.__getitem__)
    gap, prior = fp.sub(peak, words[rival]), fp.sub(peak, words[earlier])
    require(G1 < gap <= prior, "unexpected candidate inside the tie band")
    return Margin((w, peak, rival, words[rival]), gap, prior)


def check_tag(tag, observed: Margin) -> None:
    require(observed.leaders == STOCK[tag], "wrong readout witness words")


def check_archive() -> bytes:
    roles, selected, alternatives = archive()
    margins = {row: inspect(row) for row in roles}
    check_positions(roles, {row: m.leaders[0] for row, m in margins.items()})
    for tag, row in selected.items():
        check_tag(tag, margins[row])
    for text, row in alternatives.items():
        # The wrong arm preserves both the winning index and the KV digest.
        wrong = margins[row]
        tag = text, 3, 15, 0
        require(wrong.leaders == GATE_ONLY[text], "changed gate-only arm")
        require(wrong.leaders[0] == STOCK[tag][0], "control changed the winner")
        try:
            check_tag(tag, wrong)
        except ValueError:
            continue
        raise ValueError("accepted a gate-only result as stock")

    peaks = [m.leaders[1] for m in margins.values()]
    require(
        (min(peaks), max(peaks)) == (0x41950C60, 0x41F63E24)
        and min(m.gap for m in margins.values()) == 0x38BC0000
        and min(m.earlier_gap for m in margins.values()) == 0x39C80000,
        "changed readout margins",
    )
    return selected["[xd", 3, 15, 0]


def check_weight(gap: int, weight: int) -> None:
    """Bracket exp(-x) by its alternating partial sums for x in [0,1]."""
    a, u = fp.units(gap), fp.UNIT
    require(0 <= a <= u, "calibration gap outside the Taylor bound")
    # x = a/u. Clear denominators 4! u^4 and 5! u^5 respectively.
    high = 24 * u**4 - 24 * a * u**3 + 12 * a**2 * u**2 - 4 * a**3 * u + a**4
    low = 5 * high * u - a**5
    require(
        fp.encode(low, 120 * u**4) == weight == fp.encode(high, 24 * u**3),
        "Taylor bounds do not certify the exponential",
    )


def calibration(row: bytes) -> None:
    """Post-hoc stress test. Divide every logit by an exact power of two.

    These extreme scales were chosen after inspecting gaps. They preserve
    the input ordering and the same two leading weights. The final
    division produces a tie only in the second experiment.

    The probability digests use little-endian words. For these small
    nonnegative gaps x, the alternating Taylor polynomials for exp(-x)
    through degrees five and four give matching roundings for every word.
    This gives a separate check on the oracle's reciprocal series.
    """
    raw = struct.unpack(f"<{VOCAB}I", row)
    for shift, gap, d, p28, p77, maxima, digest in (
        (
            16,
            0x33A19000,
            0x473FFEAB,
            0x37AAABD9,
            0x37AAABDA,
            (77,),
            "39de787050aea875c7069ce0eff7520e4eb6d91dd71138776c2a273bd545ca8a",
        ),
        (
            17,
            0x33219000,
            0x473FFFB6,
            0x37AAAAEC,
            0x37AAAAEC,
            (28, 77),
            "ee456c963c51cca74e0fc99519f54b7a52b44167f2aa9ed6ab22fc833f5e9a50",
        ),
    ):
        xs = tuple(fp.encode(fp.units(x), 1 << shift, x == fp.SIGN) for x in raw)
        require(
            all(
                fp.units(y) << shift == fp.units(x)
                for x, y in zip(raw, xs, strict=True)
            ),
            "inexact rescaling",
        )
        require(not peak_forces_index(77, xs[77]), "missed near-tie control")
        result = evaluate(xs)
        for g, w in zip(result.gaps, result.weights, strict=True):
            check_weight(g, w)
        require(
            result.gaps[28] == gap
            and result.gaps[77] == 0
            and (first(result.gaps, G1), first(result.gaps, G0)) == (28, 77)
            and (result.weights[28], result.weights[77]) == (fp.ONE - 1, fp.ONE)
            and result.denominator == d
            and result.winner == maxima[0]
            and tuple(i for i, p in enumerate(result.probabilities) if p == p77)
            == maxima
            and (result.probabilities[28], result.probabilities[77]) == (p28, p77),
            "changed full-vocabulary calibration",
        )
        data = struct.pack(f"<{VOCAB}I", *result.probabilities)
        require(hashlib.sha256(data).hexdigest() == digest, "changed probability row")


if __name__ == "__main__":
    # A maximum of exactly +1 is unsafe. Its predecessor can tie after
    # division, whereas the predecessor below -1 is twice as far away.
    boundary = evaluate((fp.ONE - 1, fp.ONE, fp.ONE - 8))
    require(
        boundary.winner == 0
        and not peak_forces_index(1, fp.ONE)
        and peak_forces_index(1, fp.SIGN | fp.ONE),
        "wrong signed endpoint of the peak guard",
    )
    calibration(check_archive())
    print(
        "Readout, 236 traced and 16 plain output rows, 74 distinct, 2 wrong modes rejected"
    )
    print(
        "Unit scale, peak certifies 6 first and 68 final rows including 4 plain finals,"
        " minimum earlier gap 200 * 2^-19"
    )
    print(
        "Synthetic '[xd', mask 3, 49152 logits divided by 2^16 and 2^17, winners 77 and 28"
    )
