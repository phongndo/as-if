"""A narrow, non-executable BF16 cache format and a crossed continuation test.

Exactly one Qwen3-8B prefix and four common teacher-forced inputs. K is
post-RoPE. All returned observations are little-endian 16-bit words.
"""

import argparse
import hashlib
import json
import math
import sys
from pathlib import Path

import checkpoint
import numpy as np  # ty: ignore[import-not-found]
import reports as rep
import sequence as seq
import torch  # ty: ignore[import-not-found]

KEY = "8B"
INPUTS = [2619, 525, 220, 17]
PREFIX = seq.prompts()["sequence"]["ids"]
REV = checkpoint.load(checkpoint.MANIFEST)[KEY]["revision"]
CACHE = (36, 2, len(PREFIX), 8, 128)
APPEND = (36, 2, len(INPUTS), 8, 128)
LOGITS = (len(INPUTS), 151936)
HIDDEN = (len(INPUTS), 4096)


def dimensions(kind):
    fields = {"cache": CACHE}
    if kind == "cpu-prefix":
        return fields
    if kind not in ("cpu", "cuda"):
        raise ValueError("unknown exchange")
    fields["prefill"] = (151936,)
    for origin in ("cpu", "cuda"):
        fields[origin + ".scores"] = LOGITS
        fields[origin + ".hidden"] = HIDDEN
        fields[origin + ".append"] = APPEND
    return fields


def header(kind):
    fields = {
        "format": "BF16-LE-v1",
        "kind": kind,
        "model": "Qwen/Qwen3-8B",
        "revision": REV,
        "prefix": PREFIX,
        "inputs": INPUTS,
        "fields": list(dimensions(kind).items()),
        "order": "layer, K after RoPE then V, token, KV head, channel",
    }
    return json.dumps(fields, separators=(",", ":")).encode("ascii") + b"\n"


def count(kind):
    return (
        len(header(kind))
        + sum(math.prod(t) * 2 for t in dimensions(kind).values())
        + 32
    )


def save(path, kind, arrays):
    shapes = dimensions(kind)
    if shapes.keys() != arrays.keys():
        raise ValueError("incomplete exchange")
    data = bytearray(header(kind))
    for name, shape in shapes.items():
        a = arrays[name]
        if a.shape != shape or a.dtype != np.dtype("<u2"):
            raise ValueError(f"{name} shape or dtype")
        rep.floats(a, True)
        data.extend(a.tobytes())
    data.extend(hashlib.sha256(data).digest())
    with path.open("xb") as f:
        f.write(data)
    check = read(path, kind)
    if any(not np.array_equal(v, check[k]) for k, v in arrays.items()):
        raise ValueError("round trip")
    print("exchange", kind, len(data), hashlib.sha256(data).hexdigest(), flush=True)


def read(path, kind):
    if sys.byteorder != "little" or path.stat().st_size != count(kind):
        raise ValueError("unexpected file size or byte order")
    data = path.read_bytes()
    if (
        not data.startswith(header(kind))
        or hashlib.sha256(data[:-32]).digest() != data[-32:]
    ):
        raise ValueError("wrong manifest or damaged data")
    start = len(header(kind))
    result = {}
    for name, shape in dimensions(kind).items():
        size = math.prod(shape)
        a = np.frombuffer(data, dtype="<u2", offset=start, count=size).reshape(shape)
        rep.floats(a, True)
        result[name] = a
        start += size * 2
    if start != len(data) - 32:
        raise ValueError("unconsumed payload")
    return result


def import_cache(data, device):
    if data.shape != CACHE or data.dtype != np.dtype("<u2"):
        raise ValueError("cache format")
    tensor = torch.from_numpy(data.copy().view("<i2")).view(torch.bfloat16).to(device)
    # Include a single request dimension and keep all live rows contiguous.
    return [
        (k.transpose(0, 1)[None].contiguous(), v.transpose(0, 1)[None].contiguous())
        for k, v in tensor
    ]


def export_cache(cache):
    return rep.words(
        torch.stack(
            [torch.stack([x[0].transpose(0, 1) for x in layer]) for layer in cache]
        )
    )


def resume(model, initial):
    rows = []
    hidden = []
    state = initial
    for token in INPUTS:
        item = model.forward(torch.tensor([[token]], device=model.device), state)
        state = item.cache
        rows.append(item.scores[0, -1])
        hidden.append(item.trace["final"][-1])
    out = export_cache(state)
    if not np.array_equal(out[:, :, : len(PREFIX)], export_cache(initial)):
        raise ValueError("old state changed")
    return {
        "scores": rep.words(torch.stack(rows)),
        "hidden": rep.words(torch.stack(hidden)),
        "append": out[:, :, len(PREFIX) :],
    }


@torch.inference_mode()
def exchange(model, path, foreign):
    if model.dtype != torch.bfloat16 or model.layers != 36 or model.width != 4096:
        raise ValueError("expected BF16 Qwen3-8B")
    device = model.device.type
    prefill = model.forward(torch.tensor([PREFIX], device=model.device))
    record = rep.collect([prefill], 0)
    original = export_cache(prefill.cache)
    if not np.array_equal(original, record.kv):
        raise ValueError("reported cache differs")
    if foreign is None:
        if device != "cpu":
            raise ValueError("generate prefix on CPU")
        save(path, "cpu-prefix", {"cache": original})
        return
    other = "cpu" if device == "cuda" else "cuda"
    kind = "cpu-prefix" if device == "cuda" else "cuda"
    imported = read(foreign, kind)["cache"]
    result = {"cache": original, "prefill": record.scores}
    reference = resume(model, prefill.cache)
    for origin, source in ((device, original), (other, imported)):
        cache = import_cache(source, model.device)
        if not np.array_equal(export_cache(cache), source):
            raise ValueError("cache transpose")
        observed = resume(model, cache)
        if not np.array_equal(export_cache(cache), source):
            raise ValueError("modified imported state")
        for field, values in observed.items():
            if origin == device and not np.array_equal(values, reference[field]):
                raise ValueError("local continuation changed after repacking")
            result[origin + "." + field] = values
        ids = rep.floats(observed["scores"], True).argmax(-1).tolist()
        print("resumed", device, origin, ids, rep.sha(source), flush=True)
    save(path, device, result)


def analyze(prefix, cpu, cuda):
    host = read(cpu, "cpu")
    gpu = read(cuda, "cuda")
    incoming = read(prefix, "cpu-prefix")
    if not np.array_equal(host["cache"], incoming["cache"]):
        raise ValueError("regenerated CPU source differs")
    for name in ("cache", "prefill"):
        print(name, rep.error(host[name], gpu[name], True))
    pairs = {
        "cpu/cpu": (host, "cpu"),
        "cpu/cuda": (host, "cuda"),
        "cuda/cpu": (gpu, "cpu"),
        "cuda/cuda": (gpu, "cuda"),
    }
    for label, (r, origin) in pairs.items():
        x = rep.floats(r[origin + ".scores"], True)
        print("greedy", label, x.argmax(-1).tolist())
    for i, (left, (a, o)) in enumerate(pairs.items()):
        for j, (right, (b, p)) in enumerate(pairs.items()):
            if j <= i:
                continue
            print("pair", left, right)
            for field in ("hidden", "append"):
                print(field, rep.error(a[o + "." + field], b[p + "." + field], True))
            for t, (x, y) in enumerate(
                zip(a[o + ".scores"], b[p + ".scores"], strict=True)
            ):
                print(
                    "step",
                    t,
                    rep.error(x, y, True),
                    json.dumps(rep.decisions(x, y, True)),
                )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("prefix", type=Path)
    parser.add_argument("cpu", type=Path)
    parser.add_argument("cuda", type=Path)
    args = parser.parse_args()
    analyze(args.prefix, args.cpu, args.cuda)
