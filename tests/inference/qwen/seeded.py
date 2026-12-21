"""Live CPU Qwen3-8B BF16 sampling with two fourth-token interventions.

At step four the same seed chooses different punctuation. Feed each of
those alternatives into BOTH states, then sample each path normally.
Check the first four calls against the previously sealed finite tree.
"""

import argparse
import struct
import subprocess
import sys
from pathlib import Path
from typing import TYPE_CHECKING

import branch
import checkpoint
import numpy as np  # ty: ignore[import-not-found]
import reports
import sequence
import study
import torch  # ty: ignore[import-not-found]
from tokenizers import Tokenizer  # ty: ignore[import-not-found]

if TYPE_CHECKING:
    from tests.inference import joint, law, seeds, test_joint
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import joint
    import law
    import seeds
    import test_joint

SEED = 6
FORCE = (11, 13)


def production(raw, step):
    item = subprocess.check_output(
        [str(seeds.EXE), "--scores"],
        input=struct.pack("<II", SEED, step) + raw,
    )
    draw, token, kept = map(int, item.split())
    dist = law.law([x << 16 for (x,) in struct.iter_unpack("<H", raw)])
    k = law.draw(0, step, SEED)
    if (draw, token, kept) != (k, law.sample(dist, k), len(dist)):
        raise ValueError("production token did not match integer counts")
    return token, dist


def row(i, h, scores, cache):
    token, dist = production(scores, len(h))
    return {
        "history": list(h),
        "token": token,
        "scores": branch.digest(scores),
        "cache": branch.cache_hash(cache),
        "counts": list(map(list, dist.items())),
        "plan": branch.PLANS[i],
    }


def compare(rows, scores):
    a, b = (dict(r["counts"]) for r in rows)
    u, v = [np.frombuffer(x, dtype="<u2") for x in scores]
    return {
        "draws": law.compare(a, b),
        "error": reports.error(u, v, True),
        "full": reports.decisions(u, v, True),
        "aligned": rows[0]["history"] == rows[1]["history"],
    }


@torch.inference_mode()
def run(args):
    study.initialize("cpu", torch.bfloat16)
    folder, config, tensors = checkpoint.inspect("8B", args.base)
    sequence.verify_tokens(folder)
    tokenizer = Tokenizer.from_file(str(folder / "tokenizer.json"))
    model = sequence.Decoder(
        config, sequence.weights(tensors, torch.bfloat16, "cpu", tied=False)
    )
    saved = test_joint.fixture()
    joint.traverse(saved)
    ids = saved["manifest"]["ids"]
    rows = {tuple(r["history"]): r for r in saved["rows"]}
    order = (1, 0) if args.reverse else (0, 1)
    prefix = []
    cache = [None, None]
    for t in range(4):
        item = rows[tuple(prefix)]
        pair = []
        for i in order:
            scores, cache[i] = branch.step(
                model, cache[i], prefix or ids, branch.PLANS[i]
            )
            got = row(i, prefix, scores, cache[i])
            if any(item[k][i] != got[k] for k in ("counts", "scores", "cache")):
                raise ValueError(f"state mismatch at {prefix}")
            pair.append((got, scores))
        if args.reverse:
            pair.reverse()
        info = [a for a, _ in pair]
        choices = [x["token"] for x in info]
        study.emit(
            "paired", step=t, choices=choices, **compare(info, [x for _, x in pair])
        )
        if t < 3:
            if choices[0] != choices[1]:
                raise ValueError("unexpected early split")
            prefix.append(choices[0])
        elif choices != list(FORCE):
            raise ValueError("did not reproduce fourth-token disagreement")
    before = [branch.cache_hash(state) for state in cache]
    results = []
    for fixed in reversed(FORCE) if args.reverse else FORCE:
        states = list(cache)
        h = [[*prefix, fixed] for _ in range(2)]
        suffix = []
        for t in range(4, args.steps):
            step = {}
            for i in order:
                if h[i][-1] == config["eos_token_id"]:
                    continue
                raw, states[i] = branch.step(model, states[i], h[i], branch.PLANS[i])
                step[i] = row(i, h[i], raw, states[i]), raw
            if not step:
                break
            diff = None
            if len(step) == 2:
                diff = compare(
                    [step[i][0] for i in range(2)], [step[i][1] for i in range(2)]
                )
            info = [step[i][0] for i in sorted(step)]
            suffix.append((t, info, diff))
            for i, (r, _) in step.items():
                h[i].append(r["token"])
        if before != [branch.cache_hash(state) for state in cache]:
            raise ValueError("intervention mutated shared parent")
        results.append((fixed, h, suffix))
    for fixed, h, suffix in sorted(results):
        for t, info, diff in suffix:
            study.emit(
                "continuation", forced=fixed, step=t, rows=info, diagnostics=diff
            )
        for i, path in enumerate(h):
            study.emit(
                "path",
                forced=fixed,
                plan=branch.PLANS[i],
                natural=fixed == FORCE[i],
                ids=path,
                text=tokenizer.decode(path, skip_special_tokens=False),
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, default=Path(".local/refs"))
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--steps", type=int, choices=range(5, 129), default=24)
    run(parser.parse_args())
