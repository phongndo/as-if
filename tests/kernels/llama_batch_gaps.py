"""Three cases in which benchmarks/llama_batch/one_order.patch still gives other words in another batch.

run    builds llama_batch_gaps.cpp against the libraries of benchmarks/llama_batch/build.sh, runs it with the switch
       on and off, and saves the counts. The sliding window needs a model that has one: `window` renames a Llama
       file to cohere2, with the same weights. Its text has no sense, only the order of the cells matters.
read   checks the record: the hashes of the programs, the cases that differ, and beside each one a case that agrees.
"""

import argparse
import json
import os
import struct
import subprocess
import tempfile
from pathlib import Path

from llama_batch import ROOT, sha256

SOURCE = Path(__file__).with_suffix(".cpp")
SWITCH = "GGML_CPU_ONE_ORDER"
WINDOW = 200
# Name, model, positions, shapes. The first shape is the reference.
MODELS = (
    ("no flash attention", "smol-f16", 96, ("1:f", "7:f", "32:f")),
    ("IQ4_NL", "IQ4_NL", 64, ("1:-", "7:-")),
    ("sliding window", "window", 900, ("300:w", "40:w", "300:-", "40:-")),
)
SIZES = {0: 1, 1: 1, 2: 2, 3: 2, 4: 4, 5: 4, 6: 4, 7: 1, 10: 8, 11: 8, 12: 8}


def window(source, target):
    """Copy a Llama GGUF as cohere2 with a sliding window, without the tensors ffn_norm that cohere2 lacks."""
    data, at = Path(source).read_bytes(), 24
    tensors, keys = struct.unpack_from("<QQ", data, 8)

    def number(form):
        nonlocal at
        at += struct.calcsize(form)
        return struct.unpack_from(form, data, at - struct.calcsize(form))[0]

    def string():
        nonlocal at
        n = number("<Q")
        at += n
        return data[at - n : at]

    def skip(kind):
        nonlocal at
        if kind == 8:
            string()
        elif kind == 9:
            inner, n = number("<I"), number("<Q")
            for _ in range(n):
                skip(inner)
        else:
            at += SIZES[kind]

    def text(b):
        return struct.pack("<Q", len(b)) + b

    pairs, align = [], 32
    for _ in range(keys):
        name, kind = string(), number("<I")
        start = at
        skip(kind)
        value = data[start:at]
        if name == b"general.alignment":
            align = struct.unpack("<I", value)[0]
        if name == b"general.architecture":
            value = text(b"cohere2")
        if name.startswith(b"llama."):
            name = b"cohere2." + name.removeprefix(b"llama.")
        if name.endswith(b"layer_norm_rms_epsilon"):
            name = b"cohere2.attention.layer_norm_epsilon"
        pairs.append(text(name) + struct.pack("<I", kind) + value)
    pairs += [
        text(b"cohere2.attention.sliding_window") + struct.pack("<II", 4, WINDOW),
        text(b"cohere2.logit_scale") + struct.pack("<If", 6, 1.0),
    ]
    infos = []
    for _ in range(tensors):
        name, start = string(), at
        at += 4 + 8 * struct.unpack_from("<I", data, at)[0] + 4
        infos.append((name, data[start:at], number("<Q")))
    base = -(-at // align) * align
    ends = sorted(o for *_, o in infos) + [len(data) - base]
    heads, blobs, offset = [], [], 0
    for name, head, o in infos:
        if b"ffn_norm" in name:
            continue
        blob = data[base + o : base + ends[ends.index(o) + 1]]
        blob += bytes(-len(blob) % align)
        heads.append(text(name) + head + struct.pack("<Q", offset))
        blobs.append(blob)
        offset += len(blob)
    header = b"".join(
        [b"GGUF", data[4:8], struct.pack("<QQ", len(heads), len(pairs)), *pairs, *heads]
    )
    Path(target).write_bytes(b"".join([header, bytes(-len(header) % align), *blobs]))


def run(built, models, source):
    libraries = sorted(
        [*built.glob("tree/**/libllama.a"), *built.glob("tree/**/libggml*.a")]
    )
    include = [f"-I{built / 'llama' / p}" for p in ("include", "ggml/include")]
    record = {
        "one-order": sha256(built / "one-order/model"),
        "libraries": {p.name: sha256(p) for p in libraries},
        "source": sha256(SOURCE),
        "models": {},
        "products": {},
        "grids": {},
    }
    with tempfile.TemporaryDirectory(dir=built) as t:
        program = Path(t, "gaps")
        subprocess.run(
            ["g++", "-O2", "-std=c++17", "-fopenmp", "-Wall", "-Wno-deprecated-declarations", *include, SOURCE, "-o", program,
             "-Wl,--start-group", *libraries, "-Wl,--end-group", "-lpthread", "-lm", "-ldl"], check=True,
        )  # fmt: skip

        def lines(switch, *arguments):
            env = {k: v for k, v in os.environ.items() if k != SWITCH} | (
                {SWITCH: "1"} if switch == "on" else {}
            )
            out = subprocess.run(
                [program, *map(str, arguments)],
                env=env,
                check=True,
                stdout=subprocess.PIPE,
                text=True,
            ).stdout
            return [json.loads(line) for line in out.splitlines()]

        files = {
            "smol-f16": models / "smol-f16.gguf",
            "IQ4_NL": Path(t, "iq4_nl.gguf"),
            "window": Path(t, "window.gguf"),
        }
        lines("off", "quant", files["smol-f16"], files["IQ4_NL"])
        window(models / source, files["window"])
        record["models"] = {name: sha256(p) for name, p in files.items()} | {
            "source of the window": [source, sha256(models / source)]
        }
        for switch in ("on", "off"):
            record["products"][switch] = lines(switch, "products")
            record["grids"][switch] = {
                name: lines(switch, "grid", files[m], n, *shapes)
                for name, m, n, shapes in MODELS
            }
    return record


def main():
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument("--built", type=Path, default=ROOT / "build/llama-batch")
    p.add_argument("--models", type=Path, default=ROOT / ".local/refs")
    p.add_argument(
        "--window-from",
        default="smol-f16.gguf",
        help="the file to rename for the sliding window. Weights in Q8_0 hide the first differences",
    )
    p.add_argument("--save", type=Path, required=True)
    a = p.parse_args()
    record = run(a.built.resolve(), a.models.resolve(), a.window_from)
    a.save.write_text(json.dumps(record, indent=1) + "\n")
    print(a.save)


if __name__ == "__main__":
    main()
