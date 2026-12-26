"""Lossless codec and offline verifier for the final-layer readout traces.

No model or driver is needed to unpack and verify. There are 74 distinct
score rows across the two streams (107,130,104 bytes traced + 3,708,240 bytes
plain). For the first prompt (`[xd`), 64 rows differ through subsets of five
BF16 coordinates under two reduction orders; second differences compress them
losslessly. SHA-256 checks cover the complete uncompressed streams, every
repeated row, every intervening tensor, and independent integer arithmetic.
"""

import argparse
import lzma
from io import BytesIO
from pathlib import Path

from greedy import STRIDE, require, state_size
from readout import CASES, PLAIN_HASH, TRACE_HASH, K, M, plans, read, verify_records
from trial import digest

DIRECTORY = Path(__file__).parent / "evidence"
EDITS = "readout-edits.xz"
BODY = "readout.xz"
OTHER = 10
SIZES = (107130104, 3708240)


def locations(trace):
    """Byte offset of each 49152-element row in the original stream."""
    at = 48 if trace else 0
    for j in range(2):
        for mask, _, _ in plans(j, trace):
            at += 20
            n = mask.bit_count()
            if trace:
                # Four matrix IDs, two epsilons; two RMSNorm inputs and
                # outputs, the four right sides, up/gate/down results, SwiGLU.
                at += 24 + n * (4 * 4 * 576 + 2 * sum(K) + 4 * sum(M[:3]) + 4 * K[2])
            for _ in range(n * (1 + trace)):
                yield at
                at += STRIDE
            at += state_size(2)
    require(at == SIZES[0 if trace else 1], "readout wire size")


def predict(rows, i):
    """Subsets use the same orientation in both halves of the table."""
    mask = i % 32
    if not mask:
        return rows[0] if i else 0
    a, b = mask & -mask, 1 << (mask.bit_length() - 1)
    return rows[i - a] + (rows[i - b] - rows[i - a - b] if a != b else 0)


def edits(data, encode):
    require(len(data) == 64 * STRIDE, "wrong subset table length")
    rows = []
    result = bytearray()
    mask = (1 << (8 * STRIDE)) - 1
    for i in range(64):
        v = int.from_bytes(data[i * STRIDE : (i + 1) * STRIDE], "little")
        p = predict(rows, i)
        out = (v - p if encode else v + p) & mask
        rows.append(v if encode else out)
        result.extend(out.to_bytes(STRIDE, "little"))
    return bytes(result)


def verify(trace, plain):
    require((len(trace), len(plain)) == SIZES, "wrong stream lengths")
    require(
        digest(trace) == TRACE_HASH and digest(plain) == PLAIN_HASH,
        "wrong readout stream hash",
    )
    return trace, plain


def encode(trace, plain):
    verify(trace, plain)
    runs = read(trace, True)
    text = CASES[0][0]
    table = {}
    for mode in (0, 15):
        for i in range(32):
            subset = 31 - i if mode else i
            r = runs[text, 3, mode, (768 | subset) if subset else 0]
            table[r.final] = len(table)
    require(len(table) == 64, "aliased edits")
    body = bytearray()
    for raw, verbose in ((trace, True), (plain, False)):
        pos = 0
        for at in locations(verbose):
            body.extend(raw[pos:at])
            row = raw[at : at + STRIDE]
            body.append(table.setdefault(row, len(table)))
            pos = at + STRIDE
        body.extend(raw[pos:])
    require(len(table) == 64 + OTHER, "changed score table cardinality")
    rows = b"".join(table)
    return {
        EDITS: lzma.compress(edits(rows[: 64 * STRIDE], True)),
        BODY: lzma.compress(rows[64 * STRIDE :] + body),
    }


def _decode(files):
    """Bind the score table and its references to both archived streams."""
    table = edits(lzma.decompress(files[EDITS]), False)
    body = BytesIO(lzma.decompress(files[BODY]))
    table += body.read(OTHER * STRIDE)
    rows = [table[i * STRIDE : (i + 1) * STRIDE] for i in range(64 + OTHER)]
    used = set()
    streams = []
    for size, verbose in zip(SIZES, (True, False)):
        raw = bytearray()
        for at in locations(verbose):
            raw.extend(body.read(at - len(raw)))
            index = body.read(1)
            require(index and index[0] < 64 + OTHER, "bad score reference")
            i = index[0]
            used.add(i)
            raw.extend(rows[i])
        raw.extend(body.read(size - len(raw)))
        streams.append(bytes(raw))
    require(not body.read(1) and len(used) == 64 + OTHER, "unconsumed readout data")
    verified = verify(*streams)
    require(len(set(rows)) == len(rows), "aliased score rows")
    return verified, rows


def decode(files):
    streams, _ = _decode(files)
    return streams


def distinct_score_rows(files=None):
    """Return the 74 distinct rows in table order after verifying both streams."""
    if files is None:
        files = {name: (DIRECTORY / name).read_bytes() for name in (EDITS, BODY)}
    _, rows = _decode(files)
    return rows


def load():
    return decode({name: (DIRECTORY / name).read_bytes() for name in (EDITS, BODY)})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    trace, plain = load()
    records = read(trace, True)
    plain_rec = read(plain, False)
    distinct = verify_records(records, plain_rec, weights=None, verbose=args.show)
    print(
        f"Readout: 2 streams ({SIZES[0]:,} + {SIZES[1]:,} B), 74 score rows, "
        f"{len(records)} traced runs, {distinct} distinct matrix rows passed"
    )


if __name__ == "__main__":
    main()
