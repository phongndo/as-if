"""Compare executable Lean definitions with separate, integer-only oracles.

Read Run.lean on stdin. Reconstruct the full test order, including every
collision pair and every adaptive trace. The Lean output supplies neither
the test counts nor the expected answers.
"""

import sys
from pathlib import Path

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.observations.trace_bf16 import conversions, messages, protocols
from tests.observations.trace_lines import rows
from tests.observations.trace_mean import means
from tests.observations.trace_queries import queries
from tests.observations.trace_softmax import softmax


def check(lines):
    rows(lines)
    conversions(lines)
    messages(lines)
    protocols(lines)
    means(lines)
    softmax(lines)
    queries(lines)
    if next(lines, None) is not None:
        raise ValueError("extra observations")


if __name__ == "__main__":
    check(iter(sys.stdin))
    print(
        "Lean matched 33410 line certificates, digit images, replies and decoded partitions"
    )
    print(
        "Lean matched 5376 mixed image, pulse and parity traces and 64 early messages"
    )
    print(
        "Lean matched 65794 conversions, 1485 BF16 collisions, 5960 packed blocks, "
        "108 point tables and guard trees, 111110 triples of index searches"
    )
    print("Lean matched 1645 BF16 product decodings and 88830 preview exchanges")
    print(
        "Lean matched 133 softmax rows, 560 prefixes, 208 external denominator decisions, 1183 mask pairs and 288 tiled reductions"
    )
    print(
        "Lean matched 22252 fixed-price and 11110 robust mixtures, probe traces, costs and step allowances"
    )
