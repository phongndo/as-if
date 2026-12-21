"""Record all equal-token histories still possible on both model paths.

Two one-request CPU BF16 decoders. The only treatment is splitting off
the last prefill token. Store every scored state privately, including all
logits and per-plane KV digests. A restart skips complete subtrees and
must reproduce the ancestor states of any missing branch exactly.
"""

import argparse
import hashlib
import json
import os
import struct
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING

import checkpoint
import sequence
import study
import torch  # ty: ignore[import-not-found]

if TYPE_CHECKING:
    from tests.inference import law
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import law

PLANS = ("base", "split")
VOCAB = 151936
SOURCE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_hashes():
    paths = [
        "branch.py",
        "checkpoint.py",
        "prompts.json",
        "models.json",
        "reports.py",
        "study.py",
        "sequence.py",
        "../law.py",
        "../law.c",
        "../../cross/binary32.py",
        "../../cross/attention_word.py",
        "../../../kernels/x86_64/llm_sampling.h",
        "../../../kernels/x86_64/llm_transformer.h",
        "../../../kernels/x86_64/scale_down.h",
    ]
    return {p: digest((SOURCE / p).read_bytes()) for p in paths}


def atomic(path, data):
    # Use an atomic link so an existing checkpoint can never be replaced.
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        f.write(data)
    try:
        os.link(tmp, path)
    finally:
        tmp.unlink()


def distribution(raw):
    if len(raw) != VOCAB * 2:
        raise ValueError("short scores")
    return list(
        map(list, law.law([a << 16 for (a,) in struct.iter_unpack("<H", raw)]).items())
    )


def common(entry):
    a, b = (dict(points) for points in entry["counts"])
    return sorted(i for i in a.keys() & b.keys() if min(a[i], b[i]) > 0)


def path_for(folder, h):
    return folder / ("root" + "".join(f"-{i}" for i in h) + ".row")


def read(path, h):
    line, raw = path.read_bytes().split(b"\n", 1)
    e = json.loads(line)
    pair = (raw[: 2 * VOCAB], raw[2 * VOCAB :])
    if (
        e["history"] != list(h)
        or [digest(b) for b in pair] != e["scores"]
        or [distribution(b) for b in pair] != e["counts"]
    ):
        raise ValueError(f"inconsistent row {path}")
    return e


def cache_hash(state):
    out = []
    for plane in range(2):
        m = hashlib.sha256()
        for layer in state:
            m.update(sequence.raw(layer[plane]))
        out.append(m.hexdigest())
    return out


def step(model, parent, ids, plan):
    if parent is None:
        summary, cache = study.prefill(model, ids, plan)
        return summary.scores.tobytes(), cache
    result = model.forward(torch.tensor([[ids[-1]]]), parent, capture=False)
    return sequence.raw(result.scores), result.cache


@torch.inference_mode()
def run(args):
    study.initialize("cpu", torch.bfloat16)
    _, config, tensors = checkpoint.inspect("8B", args.base)
    params = sequence.weights(tensors, torch.bfloat16, "cpu", tied=False)
    decoder = sequence.Decoder(config, params)
    ids = sequence.prompts()[args.prompt]["ids"]
    folder = args.out
    folder.mkdir(exist_ok=True)
    meta = {
        "model": "8B",
        "prompt": args.prompt,
        "ids": ids,
        "plans": list(PLANS),
        "eos": config["eos_token_id"],
        "torch": str(torch.__version__),
        "python": sys.version.split()[0],
        "law": digest(law.PROBE.read_bytes()),
        "sources": source_hashes(),
        "reverse": args.reverse,
    }
    spec = folder / "manifest.json"
    if not spec.exists():
        if any(folder.iterdir()):
            raise ValueError("missing manifest in nonempty output")
        atomic(spec, (json.dumps(meta, sort_keys=True) + "\n").encode())
    if json.loads(spec.read_bytes()) != meta:
        raise ValueError("checkpoint identity changed")

    def pending(h):
        path = path_for(folder, h)
        if not path.exists():
            return True
        e = read(path, h)
        return len(h) + 1 < args.steps and any(
            pending((*h, i)) for i in common(e) if i != meta["eos"]
        )

    def visit(h, parents):
        order = (1, 0) if args.reverse else (0, 1)
        results = {i: step(decoder, parents[i], h or ids, PLANS[i]) for i in order}
        raw = [results[i][0] for i in range(2)]
        states = [results[i][1] for i in range(2)]
        e = {
            "history": list(h),
            "scores": list(map(digest, raw)),
            "cache": list(map(cache_hash, states)),
            "counts": list(map(distribution, raw)),
        }
        path = path_for(folder, h)
        if path.exists():
            if e != read(path, h):
                raise ValueError(f"ancestor replay changed {path}")
        else:
            atomic(
                path,
                json.dumps(e, separators=(",", ":")).encode() + b"\n" + b"".join(raw),
            )
        keys = common(e)
        print("row", h, "children", len(keys), flush=True)
        if len(h) + 1 < args.steps:
            for i in reversed(keys) if args.reverse else keys:
                child = (*h, i)
                if i != meta["eos"] and pending(child):
                    visit(child, states)
        if list(map(cache_hash, states)) != e["cache"]:
            raise ValueError(f"child overwrote parent at {path}")

    if pending(()):
        visit((), [None, None])
    print("complete", args.prompt, args.steps, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, default=Path(".local/refs"))
    parser.add_argument("--prompt", choices=list(sequence.prompts()), default="held")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--steps", type=int, choices=range(1, 9), default=4)
    run(parser.parse_args())
