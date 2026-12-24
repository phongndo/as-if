"""The cases in which one_order.patch still gives other words in another batch, from their record.

The record comes from tests/kernels/llama_batch_gaps.py. It belongs to the program of the sessions, by its hash. With
the switch on each case has to differ and the case beside it has to agree, so a broken run does not pass as a gap.
"""

import argparse
import hashlib
import json
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parent / "evidence"
SOURCE = EVIDENCE.parents[1] / "tests/kernels/llama_batch_gaps.cpp"
WORDS = {"contiguous": 1024, "permuted": 3072}
# Type and layout of a product: do 1 column and more give other words, with the switch on and off?
PRODUCTS = {
    ("iq4_nl", "contiguous"): (True, True),
    ("iq4_nl", "permuted"): (True, True),
    ("f16", "contiguous"): (False, True),
    ("f16", "permuted"): (True, False),
    ("f32", "contiguous"): (False, True),
    ("f32", "permuted"): (True, False),
    ("bf16", "contiguous"): (False, True),
    ("bf16", "permuted"): (False, True),
}
# Logits of a model with the switch on and off. The first shape is the reference. Here a shape is a number of tokens in a
# call and f: no flash attention, w: the full cache of a sliding window. No entry: not a claim of the page
MODELS = {
    ("no flash attention", "7:f"): (True, True),
    ("no flash attention", "32:f"): (True, True),
    ("IQ4_NL", "7:-"): (True, False),
    ("sliding window", "40:w"): (False, None),
    ("sliding window", "300:-"): (True, None),
    ("sliding window", "40:-"): (True, None),
}


def need(ok, text):
    if not ok:
        raise SystemExit(f"llama-batch-gaps: {text}")


def check(record, grid):
    """Return the lines of the two tables, or stop."""
    need(
        record["one-order"] == grid["programs"]["one-order"],
        "the record belongs to another program",
    )
    source = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    need(record["source"] == source, "the record comes from another source")
    f16 = grid["models"]["smol-f16.gguf"]["sha256"]
    need(record["models"]["smol-f16"] == f16, "the record belongs to another model")
    source, digest = record["models"]["source of the window"]
    need(
        digest == grid["models"][source]["sha256"],
        "the window comes from another model",
    )
    out = [
        "product, 1 column against 7 and 16: words that differ with the switch on, and off"
    ]
    for (kind, layout), expected in PRODUCTS.items():
        counts = []
        for switch, differs in zip(("on", "off"), expected, strict=True):
            rows = [
                r
                for r in record["products"][switch]
                if (r["type"], r["layout"]) == (kind, layout)
            ]
            need(
                {(r["threads"], r["columns"]) for r in rows}
                == {(1, 7), (1, 16), (3, 7), (3, 16)}
                and len(rows) == 4,
                f"{kind} {layout}: other runs",
            )
            found = {(r["differ"], r["words"]) for r in rows}
            need(
                len(found) == 1,
                f"{kind} {layout}: the count depends on threads or columns",
            )
            count, words = found.pop()
            need(
                words == WORDS[layout] and (count > 0) == differs,
                f"{kind} {layout}, switch {switch}: {count} of {words}",
            )
            counts.append(f"{count:5,}")
        out.append(f"  {kind:7} {layout:10} {counts[0]} {counts[1]} of {words:,}")
    out.append(
        "logits of a model: words that differ from the first shape, and the first position"
    )
    for (name, shape), expected in MODELS.items():
        for switch, differs in zip(("on", "off"), expected, strict=True):
            reference = record["grids"][switch][name][0]
            (r,) = (r for r in record["grids"][switch][name] if r["shape"] == shape)
            need(
                reference["differ"] == 0 and r is not reference,
                f"{name}: no comparison",
            )
            need(
                (r["differ"] > 0) == (r["hash"] != reference["hash"]),
                f"{name}: hash and count disagree",
            )
            need(
                differs is None or (r["differ"] > 0) == differs,
                f"{name} {shape}, switch {switch}: {r['differ']} words differ",
            )
            where = f", from position {r['first']}" if r["differ"] else ""
            out.append(
                f"  {name}, switch {switch}, {shape} against {reference['shape']}: {r['differ']:,} of {r['words']:,}{where}"
            )
    return out


def main():
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument("--record", type=Path, default=EVIDENCE / "llama-batch-gaps.json")
    a = p.parse_args()
    print(
        "\n".join(
            check(
                json.loads(a.record.read_text()),
                json.loads((EVIDENCE / "llama-batch-grid.json").read_text()),
            )
        )
    )


if __name__ == "__main__":
    main()
