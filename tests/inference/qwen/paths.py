"""Verify every BF16 dot up through a pair of CPU decisions.

The legacy probe held the preceding two IDs fixed. Here the exact head also
chooses its own next input. The hidden-state calculation is still BF16.
"""

import argparse
from pathlib import Path

import checkpoint
import numpy as np  # ty: ignore[import-not-found]
import readout
import reports
import sequence
import study
import torch  # ty: ignore[import-not-found]


@torch.inference_mode()
def paths(model, spec, binary, name, plans, limit, save):
    ids = sequence.prompts()[name]["ids"]
    for plan in plans:
        prefill, cache = study.prefill(model, ids, plan)
        x = prefill.trace["final"][-1].tobytes()
        y = prefill.scores.tobytes()
        print("initial", name, plan, prefill.fingerprint())
        choices = []
        matches = True
        for step in range(limit):
            print("path", name, plan, step, "exact inputs", choices, "common", matches)
            if save:
                for tag, raw in [("hidden", x), ("scores", y)]:
                    with (save / f"{name}-{plan}-{step}.{tag}").open("xb") as f:
                        f.write(raw)
            measured = int(reports.floats(np.frombuffer(y, "<u2"), True).argmax())
            values = readout.compare(spec, x, y, binary)
            first, second = sorted(range(len(values)), key=lambda i: -values[i])[:2]
            margin = values[first] - values[second]
            print("top", name, plan, step, measured, first, second, margin / (1 << 266))
            matches = matches and measured == first
            choices.append(first)
            if step + 1 < limit:
                out = model.forward(torch.tensor([[first]]), cache)
                cache = out.cache
                x = sequence.raw(out.trace["final"][-1])
                y = sequence.raw(out.scores)
        print("exact path", name, plan, choices)


def run(base, binary, save):
    study.initialize("cpu", torch.bfloat16)
    _, config, tensors = checkpoint.inspect("8B", base)
    weights = sequence.weights(tensors, torch.bfloat16, "cpu", tied=False)
    model = sequence.Decoder(config, weights)
    if save:
        save.mkdir(exist_ok=False)
    for name, plans, limit in [
        ("sequence", ("base", "sdpa"), 3),
        ("held", ("base", "split"), 4),
        ("held", ("sdpa",), 2),
    ]:
        paths(model, tensors["lm_head.weight"], binary, name, plans, limit, save)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, default=Path(".local/refs"))
    parser.add_argument("--binary", type=Path, default=Path("build/bf16-readout"))
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    run(args.base, args.binary, args.save)
