"""Reconstruct the BF16 readout against the checkpoint, before output rounding."""

import argparse
import hashlib
import heapq
import math
import struct
import subprocess
from pathlib import Path

import checkpoint
import dot16


def exact(spec, inputs, binary):
    rows, cols = spec.shape
    if len(inputs) != 2 * cols or spec.size != 2 * rows * cols:
        raise ValueError("readout dimensions")
    data = subprocess.check_output(
        [binary, spec.path], input=struct.pack("<QII", spec.start, rows, cols) + inputs
    )
    if len(data) != 128 * rows:
        raise ValueError("short readout")
    return [
        sum(v << (32 * i) for i, v in enumerate(terms))
        for terms in struct.iter_unpack("<16q", data)
    ]


def rounding(score):
    narrow = dot16.rounded(score, -266, 7, 127)
    wide = dot16.rounded(score, -266, 23, 127)
    if wide & 0x7FFFFFFF >= 0x7F800000:
        raise ValueError("overflowed readout")
    guard = wide & 0xFFFF
    via = (wide >> 16) + (guard > 32768 or guard == 32768 and (wide >> 16) & 1)
    return narrow, via


def compare(spec, inputs, measured, binary):
    rows, cols = spec.shape
    x = struct.unpack(f"<{cols}H", inputs)
    observed = struct.unpack(f"<{rows}H", measured)
    observed_values = [dot16.decode(z, 7, 127) for z in observed]
    scores = exact(spec, inputs, binary)
    targets = [rounding(total) for total in scores]
    rounded, via = zip(*targets, strict=True)

    def top(key):
        return heapq.nlargest(5, range(rows), key=lambda i: (key[i], -i))

    actual = top(observed_values)
    ideal = top(scores)
    differences = [i for i in range(rows) if rounded[i] != observed[i]]
    doubles = [i for i in range(rows) if rounded[i] != via[i]]
    # Alternate evaluation at all leaders, a fixed spread and a sample of
    # rounding problems. This checks the full integer total, before RN.
    extra = list(range(0, rows, max(1, rows // 16))) + differences[:32] + doubles[:32]
    sampled = sorted(set(ideal + actual + extra))

    # Independently widen BF16 into struct's IEEE binary32. Interpret
    # each product in units of the square of the BF16 subnormal quantum.
    def units(u):
        return int(math.ldexp(struct.unpack("<f", struct.pack("<I", u << 16))[0], 133))

    integers = [units(u) for u in x]
    with spec.path.open("rb") as f:
        for i in sampled:
            f.seek(spec.start + 2 * cols * i)
            w = struct.unpack(f"<{cols}H", f.read(2 * cols))
            z = sum(u * units(v) for u, v in zip(integers, w, strict=True))
            if z != scores[i] or dot16.dot(x, w, True) != targets[i]:
                raise ValueError(f"integer cross-check failed at {i}")
    # Maxima compare numerical values. Preserve the sign of each zero
    # only for word-level discrepancies and the recorded digests.
    values = [dot16.decode(w, 7, 127) for w in rounded]
    target = max(values)
    rows_of_interest = sorted(set(ideal + actual + doubles))
    print(
        "mismatch",
        len(differences),
        "via32 vs direct",
        len(doubles),
        "checked separately",
        len(sampled),
        "all",
        rows,
    )
    print(
        "leaders",
        actual,
        ideal,
        "RN16 winners",
        [i for i, v in enumerate(values) if v == target],
    )
    print(
        "digests",
        hashlib.sha256(inputs).hexdigest(),
        hashlib.sha256(measured).hexdigest(),
        hashlib.sha256(struct.pack(f"<{rows}H", *rounded)).hexdigest(),
    )
    for i in rows_of_interest:
        shift = (scores[i] & -scores[i]).bit_length() - 1 if scores[i] else 0
        print(
            "score",
            i,
            "exact",
            f"{scores[i] >> shift}*2^{shift - 266}",
            "observed",
            f"{observed[i]:04x}",
            "RN16",
            f"{rounded[i]:04x}",
            "via32",
            f"{via[i]:04x}",
        )
    return scores


def trajectory(base, binary, save):
    import reports
    import sequence
    import study
    import torch  # ty: ignore[import-not-found]

    torch.set_num_threads(1)
    key = "8B"
    _, config, tensors = checkpoint.inspect(key, base)
    weights = sequence.weights(
        tensors, torch.bfloat16, "cpu", tied=config["tie_word_embeddings"]
    )
    model = sequence.Decoder(config, weights)
    ids = sequence.prompts()["sequence"]["ids"]
    words = []
    for plan in ("base", "sdpa"):
        capture, state = study.prefill(model, ids, plan)
        print(plan, capture.fingerprint())
        choices = [int(reports.floats(capture.scores, True).argmax())]
        scores = [capture.scores.tobytes()]
        for _ in range(2):
            token = torch.tensor([[choices[-1]]], dtype=torch.long)
            item = model.forward(token, state)
            state = item.cache
            choices.append(int(item.scores[0, 0].argmax()))
            scores.append(sequence.raw(item.scores))
        print("choices", choices)
        if choices != [2619, 525, 220 if plan == "base" else 1124]:
            raise ValueError("different trajectory on this build")
        h = sequence.raw(item.trace["final"][-1])
        if save:
            save.mkdir(parents=True, exist_ok=True)
            for tag, data in [
                ("hidden", h),
                ("kv", capture.kv.tobytes()),
                ("scores", b"".join(scores)),
            ]:
                (save / f"{plan}.{tag}").write_bytes(data)
        values = compare(tensors["lm_head.weight"], h, scores[-1], binary)
        words.append(values)
    print(
        "exact top changed",
        max(range(len(words[0])), key=words[0].__getitem__)
        != max(range(len(words[1])), key=words[1].__getitem__),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, default=Path(".local/refs"))
    parser.add_argument("--binary", type=Path, default=Path("build/bf16-readout"))
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    trajectory(args.base, args.binary, args.save)
