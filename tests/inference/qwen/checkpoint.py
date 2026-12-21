"""Inspect pinned public Qwen3 BF16 checkpoints. Offline unless --fetch is explicit."""

import argparse
import hashlib
import json
import math
import re
import sys
import urllib.error
import urllib.request
from dataclasses import dataclass
from pathlib import Path

MANIFEST = Path(__file__).with_name("models.json")
ARCH = {
    # width, FFN width, query heads, layers, tied output
    "1.7B": (2048, 6144, 16, 28, True),
    "4B": (2560, 9728, 32, 36, True),
    "8B": (4096, 12288, 32, 36, False),
}
BLOCK = 1 << 22


def unique(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("duplicate JSON field")
    return result


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def check_file(path, size, digest):
    with path.open("rb") as f:
        if (
            path.stat().st_size != size
            or hashlib.file_digest(f, "sha256").hexdigest() != digest
        ):
            raise ValueError(f"checksum or size differs for {path.name}")


def prepare(key, base, fetch=False, *, only=None):
    """With only set, return a folder with just that file checked.

    The projection pilot can use the shard containing the output matrix
    alone. Whole-model inspection always processes the complete manifest.
    """
    spec = load(MANIFEST)[key]
    repo = f"Qwen/Qwen3-{key}"
    rev = spec["revision"]
    if (
        spec["repo"] != repo
        or key not in ARCH
        or not re.fullmatch(r"[a-f0-9]{40}", rev)
    ):
        raise ValueError("unexpected model")
    folder = base / repo
    files = spec["files"]
    if only is not None:
        files = {only: files[only]}
    for name, (size, digest) in files.items():
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", name):
            raise ValueError("unexpected filename")
        path = folder / name
        if fetch and not path.exists():
            folder.mkdir(exist_ok=True, parents=True)
            url = f"https://huggingface.co/{repo}/resolve/{rev}/{name}"
            part = path.with_suffix(path.suffix + ".part")
            try:
                print("fetch", name, size, flush=True)
                with (
                    urllib.request.urlopen(url, timeout=75) as response,
                    part.open("wb") as f,
                ):
                    if response.status != 200 or not response.geturl().startswith(
                        "https://"
                    ):
                        raise ValueError("unexpected response")
                    while data := response.read(BLOCK):
                        if f.tell() + len(data) > size:
                            raise ValueError("unexpected payload length")
                        f.write(data)
            except urllib.error.HTTPError as e:
                raise RuntimeError(
                    f"download failed for {name} HTTP {e.code}"
                ) from None
            check_file(part, size, digest)
            part.replace(path)
        else:
            check_file(path, size, digest)
        print("checked", name, digest, flush=True)
    return folder


def architecture(key, config):
    d, ffn, heads, layers, tied = ARCH[key]
    required = {
        "architectures": ["Qwen3ForCausalLM"],
        "model_type": "qwen3",
        "torch_dtype": "bfloat16",
        "hidden_size": d,
        "intermediate_size": ffn,
        "num_hidden_layers": layers,
        "num_attention_heads": heads,
        "num_key_value_heads": 8,
        "tie_word_embeddings": tied,
        "rms_norm_eps": 1e-6,
        "head_dim": 128,
        "vocab_size": 151936,
        "rope_theta": 1000000,
        "rope_scaling": None,
        "max_position_embeddings": 40960,
        "use_sliding_window": False,
        "attention_bias": False,
        "hidden_act": "silu",
        "bos_token_id": 151643,
        "eos_token_id": 151645,
    }
    for name, want in required.items():
        if name not in config or config[name] != want:
            raise ValueError(f"{key} disagrees on {name}")
    expected = {"model.embed_tokens.weight": [151936, d], "model.norm.weight": [d]}
    if key != "4B":
        expected["lm_head.weight"] = [151936, d]
    shapes = {
        "input_layernorm": [d],
        "post_attention_layernorm": [d],
        "self_attn.q_norm": [128],
        "self_attn.k_norm": [128],
        "self_attn.q_proj": [128 * heads, d],
        "self_attn.o_proj": [d, 128 * heads],
        "self_attn.k_proj": [1024, d],
        "self_attn.v_proj": [1024, d],
        "mlp.gate_proj": [ffn, d],
        "mlp.up_proj": [ffn, d],
        "mlp.down_proj": [d, ffn],
    }
    for i in range(layers):
        for suffix, shape in shapes.items():
            expected[f"model.layers.{i}.{suffix}.weight"] = shape
    return expected


@dataclass(frozen=True)
class Tensor:
    path: Path
    start: int
    size: int
    shape: tuple[int, ...]


def header(path):
    with path.open("rb") as f:
        length = int.from_bytes(f.read(8), "little")
        if not length or length > 1 << 22 or length % 8:
            raise ValueError("invalid header size")
        table = json.loads(f.read(length), object_pairs_hook=unique)
        if table.pop("__metadata__", None) != {"format": "pt"}:
            raise ValueError("unexpected metadata")
        last = 0
        for name, v in sorted(table.items(), key=lambda kv: kv[1]["data_offsets"][0]):
            start, end = v["data_offsets"]
            shape = tuple(v["shape"])
            if (
                v["dtype"] != "BF16"
                or start != last
                or end - start != 2 * math.prod(shape)
                or not shape
                or any(type(n) is not int or n <= 0 for n in shape)
            ):
                raise ValueError(f"bad payload for {name}")
            yield name, Tensor(path, length + 8 + start, end - start, shape)
            last = end
        if last + length + 8 != path.stat().st_size:
            raise ValueError("unexpected trailing data")


def verify_tying(key, tensors):
    a = tensors["model.embed_tokens.weight"]
    b = tensors.get("lm_head.weight")
    if b is None:
        if key != "4B":
            raise ValueError("missing separate output")
        return "embedding only"
    if a.shape != b.shape or a.size != b.size:
        raise ValueError("wrong output dimensions")
    equal = True
    hashes = hashlib.sha256(), hashlib.sha256()
    with a.path.open("rb") as f, b.path.open("rb") as g:
        f.seek(a.start)
        g.seek(b.start)
        for offset in range(0, a.size, BLOCK):
            n = min(BLOCK, a.size - offset)
            x, y = f.read(n), g.read(n)
            if len(x) != n or len(y) != n:
                raise ValueError("short tensor")
            equal &= x == y
            hashes[0].update(x)
            hashes[1].update(y)
    if equal != ARCH[key][-1]:
        raise ValueError("unexpected embedding/output identity")
    print("embedding and output SHA256", *(h.hexdigest() for h in hashes))
    return "duplicate" if equal else "distinct"


def inspect(key, base, fetch=False):
    if sys.byteorder != "little":
        raise ValueError("little endian required")
    folder = prepare(key, base, fetch)
    config = load(folder / "config.json")
    expected = architecture(key, config)
    index = load(folder / "model.safetensors.index.json")
    weights = index["weight_map"]
    if weights.keys() != expected.keys():
        raise ValueError("wrong tensor inventory")
    shards = {
        name for name in load(MANIFEST)[key]["files"] if name.endswith(".safetensors")
    }
    if set(weights.values()) != shards:
        raise ValueError("wrong set of shards")
    tensors = {}
    for shard in sorted(shards):
        for name, tensor in header(folder / shard):
            if (
                name in tensors
                or weights.get(name) != shard
                or list(tensor.shape) != expected[name]
            ):
                raise ValueError(f"wrong tensor {name}")
            tensors[name] = tensor
    total = sum(t.size for t in tensors.values())
    if tensors.keys() != expected.keys() or total != index["metadata"]["total_size"]:
        raise ValueError("incomplete checkpoint")
    tying = verify_tying(key, tensors)
    n = (total - (tensors["lm_head.weight"].size if tying == "duplicate" else 0)) // 2
    print(
        "model",
        key,
        "parameters",
        n,
        "arrays",
        len(tensors),
        "payload",
        total,
        "output",
        tying,
    )
    return folder, config, tensors


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("key", choices=ARCH)
    parser.add_argument("--base", type=Path, default=Path(".local/refs"))
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    inspect(args.key, args.base, args.fetch)
