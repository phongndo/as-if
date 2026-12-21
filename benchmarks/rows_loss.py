"""Two placements of a one-hot target, including libm and order controls."""

import argparse
import hashlib
import subprocess
from decimal import Decimal
from pathlib import Path

import rows_reference as ref
from record import require

WORDS = Path(__file__).resolve().parents[1] / "tests/kernels/loss.words"
SHA = "824378094b897c65c344c8827c2640448e7d38fb5bac669548f11086f81c596f"


def corpus():
    # m, x, RN(real), RN(exp), (sum, log) for first and last, then
    # exp and both (sum, log) pairs observed with the pinned z libm.
    data = WORDS.read_bytes()
    require(hashlib.sha256(data).hexdigest() == SHA, "altered loss controls")
    return data.decode("ascii").splitlines()


def result(log):
    # The target term is -log. A zero sum starts at +0. Multiplication
    # by -1 at the end of the single-row operator then returns -0.
    return log or 0x80000000


def controls():
    for row in corpus():
        count, *hexes = row.split()
        m = int(count)
        x, _, u, s0, l0, s1, l1, _, _, h0, _, h1 = (int(w, 16) for w in hexes)
        require(ref.transcendental(Decimal.exp, x) == u, "exp reference")
        for position, total, log, host in ((0, s0, l0, h0), (m, s1, l1, h1)):
            words, labels = [x] * m, [0] * m
            words.insert(position, 0)
            labels.insert(position, 0x3F800000)
            acc = 0
            for i in range(m + 1):
                acc = ref.dot.add(
                    acc, ref.dot.widen(0x3F800000 if i == position else u)
                )
            require(total == ref.dot.narrow(acc), "ordered sum reference")
            require(ref.transcendental(Decimal.ln, total) == log, "log reference")
            args = (
                "cross_entropy_loss",
                [(m + 1, 1)],
                ref.packed(words),
                ref.packed(labels),
            )
            expected = ref.answer(*args)[0]
            require(expected == ref.packed([result(log)]), "ordered loss reference")
            yield args, expected, ref.packed([result(host)])


def replay(program, host):
    rows = corpus()
    payload = "".join(" ".join(row.split()[:2]) + "\n" for row in rows)
    actual = subprocess.run(
        [program], input=payload.encode(), capture_output=True, check=True
    )
    require(not actual.stderr, "MPFR diagnostics")
    for row, line in zip(rows, actual.stdout.decode("ascii").splitlines(), strict=True):
        words = line.split()
        require(len(words) == 13 and words[:8] == row.split()[:8], ("MPFR", row, line))
        if host:
            require(line == row, ("libm changed", row, line))
    values = list(controls())
    require(
        len(values) == 14 and sum(y != z for _, y, z in values) == 8, "loss controls"
    )
    print("Loss controls matched MPFR real intervals and both rounded operation orders")
    if host:
        print("Local libm reproduced the recorded z controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path)
    parser.add_argument("--host", action="store_true")
    opts = parser.parse_args()
    replay(opts.program, opts.host)
