"""Run the pinned SmolLM2 Q4_0 workload on local inputs and compare raw words."""

import argparse
import hashlib
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

MODEL = Path(".local/refs/smol-q4_0.gguf")
WEIGHTS = "dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307"
TRACE_SHA256 = "e447b7decba2ff96f8fd85bac0e45c30888e36745fb1ca50cb62159d3a479197"
VOCAB = 49152
PROMPT = [
    788,
    6530,
    28,
    253,
    9552,
    1230,
    314,
    253,
    1782,
    1230,
    2852,
    670,
    216,
    33,
    338,
    553,
    787,
    2731,
    3044,
    40520,
    550,
    670,
    216,
    33,
    284,
    2581,
    30,
    330,
    1782,
    1230,
    2852,
    670,
    216,
    33,
    338,
    314,
    441,
    9552,
    314,
    1217,
    253,
]
COUNT = 24
STRIDE = 65


def planes(stream, count=COUNT, stride=STRIDE):
    if sys.byteorder != "little":
        raise ValueError("requires little endian words")
    if not 1 <= count <= 128 or not 1 <= stride <= 1024:
        raise ValueError("invalid stream dimensions")
    words = memoryview(stream).cast("I")
    kv = 30 * 3 * stride * 64
    if len(words) != count * (VOCAB + 1) + kv * 2:
        raise ValueError(f"wrong length {len(words)} for {count=} {stride=}")
    return {
        "tokens": words[:count],
        "logits": words[count : -2 * kv],
        "K": words[-2 * kv : -kv],
        "V": words[-kv:],
    }


def finite_cache(stream, count, stride):
    arrays = planes(stream, count, stride)
    for key in ("K", "V"):
        if any((w & 0x7FFFFFFF) >= 0x7F800000 for w in arrays[key]):
            raise ValueError(f"nonfinite {key} word")
    return arrays


def controls(stream, count=COUNT, stride=STRIDE):
    arrays = finite_cache(stream, count, stride)
    for i, t in enumerate(arrays["tokens"]):
        # Check argmax at every step. Order finite binary32 without
        # depending on the host floating-point environment.
        v = arrays["logits"][i * VOCAB : (i + 1) * VOCAB]

        def key(j, v=v):
            w = v[j]
            if (w & 0x7FFFFFFF) >= 0x7F800000:
                raise ValueError("nonfinite score")
            return -(w & 0x7FFFFFFF) if w >> 31 else w

        if t != max(range(VOCAB), key=key):
            raise ValueError(f"wrong greedy token at {i}")
    return hashlib.sha256(stream).hexdigest()


def compare(expected, observed, count=COUNT, stride=STRIDE):
    a = planes(expected, count, stride)
    b = planes(observed, count, stride)
    total = 0
    for name, x in a.items():
        y = b[name]
        if x == y:
            print(f"{name} matched {len(x)}")
            continue
        bad = [i for i, (u, v) in enumerate(zip(x, y, strict=True)) if u != v]
        total += len(bad)
        i = bad[0]
        print(
            f"{name} wrong={len(bad)}/{len(x)} first [{i}] want={x[i]:08x} got={y[i]:08x}"
        )
        if name == "logits":
            print(
                "mismatches per choice",
                *[
                    sum(x[j] != y[j] for j in range(k * VOCAB, (k + 1) * VOCAB))
                    for k in range(count)
                ],
            )
    return total


def check_weight(path):
    with path.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    if digest != WEIGHTS:
        raise ValueError(f"unexpected Q4_0 file SHA-256 {digest}")


def request(prompt=PROMPT, count=COUNT, stride=STRIDE, threads=1, chunk=0):
    return struct.pack(
        f"<{5 + len(prompt)}I", len(prompt), count, stride, threads, chunk, *prompt
    )


def run(model, plan, binary):
    return subprocess.check_output([binary, str(model)], input=plan)


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("--model", type=Path, default=MODEL)
    arg.add_argument("--binary", type=Path, default=Path("build/smol-words"))
    arg.add_argument("--write", type=Path)
    arg.add_argument("--compare", type=Path, nargs="+", action="extend", default=[])
    arg.add_argument("--batch", type=int, default=0)
    arg.add_argument("--threads", type=int, default=1)
    args = arg.parse_args()
    output = args.write.resolve() if args.write else None
    if output:
        # Resolve symlinks as ordinary writes do. Hard links can have unrelated
        # names, so check the underlying file too, including a binary on PATH.
        exists = output.exists()
        if exists and not output.is_file():
            raise ValueError(f"expected a regular output file: {output}")
        binary = Path(shutil.which(str(args.binary)) or args.binary)
        for source in (args.model, binary, *args.compare):
            if output == source.resolve() or (exists and output.samefile(source)):
                raise ValueError(f"output would overwrite an input: {source}")
    check_weight(args.model)
    data = run(args.model, request(threads=args.threads, chunk=args.batch), args.binary)
    digest = controls(data)
    print("reference", digest, len(data) // 4)
    if digest != TRACE_SHA256:
        raise ValueError("the C control changed, investigate before comparing")
    failed = False
    for path in args.compare:
        buf = path.read_bytes()
        print(path, controls(buf))
        failed |= compare(data, buf) != 0
    # Compare all inputs before writing. Replace only the requested output
    # name, so a failed run or a second link cannot change other evidence.
    if output and not failed:
        with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
            fresh = Path(tmp) / "reference"
            fresh.write_bytes(data)
            fresh.replace(output)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
