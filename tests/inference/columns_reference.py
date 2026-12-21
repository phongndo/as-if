"""Regenerate the column benchmark's pins with different schedules and strides."""

import argparse
import hashlib
import json
import struct
from pathlib import Path

import replay
import schedules

PINS = Path("benchmarks/columns-reference.json")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(prompt, answers, stride, chunk):
    req = replay.request(prompt, answers, stride, threads=2, chunk=chunk)
    data = replay.run(replay.MODEL, req, Path("build/smol-words"))
    replay.controls(data, answers, stride)
    live = len(prompt) + answers - 1
    compact = schedules.normalize(data, answers, live, stride)
    return {k: bytes(v) for k, v in replay.planes(compact, answers, live).items()}


def references():
    replay.check_weight(replay.MODEL)
    pins = {}
    for seed, prompt in (
        (11, replay.PROMPT),
        (29, schedules.tokens(41, 29)),
        (47, [33] * 41),
    ):
        pre = run(prompt, 1, 61, 9)
        full = run(prompt, 9, 57, 13)
        if not all(full[k].startswith(pre[k]) for k in ("tokens", "logits")):
            raise ValueError("first decision changed")
        ids = struct.pack("<41I", *prompt)
        prefill = pre["tokens"] + pre["logits"] + pre["K"] + pre["V"]
        initial = pre["tokens"] + pre["K"] + pre["V"]
        decode = (
            full["tokens"][4:]
            + full["logits"][replay.VOCAB * 4 :]
            + full["K"]
            + full["V"]
        )
        # Recompute the last scores and all live K,V as an ordinary prompt
        # with the first eight choices appended. This detects an off-by-one
        # endpoint even if both modes generated the same final token.
        forced = prompt + list(struct.unpack("<9I", full["tokens"])[:-1])
        final = run(forced, 1, 64, 49)
        if not all(full[k].endswith(final[k]) for k in ("tokens", "logits")) or any(
            final[k] != full[k] for k in ("K", "V")
        ):
            raise ValueError("teacher-forced final state changed")
        replay.controls(prefill, 1, 41)
        replay.controls(decode, 8, 49)
        pins[f"prefill-{seed}"] = [digest(ids), digest(prefill)]
        pins[f"decode-{seed}"] = [digest(initial), digest(decode)]
    return json.dumps(pins, sort_keys=True, indent=2) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    text = references()
    if args.emit:
        print(text, end="")
    elif text != PINS.read_text():
        raise ValueError("column source or trace changed")
    else:
        print("Q4 timing fixtures matched padded, threaded and teacher-forced controls")


if __name__ == "__main__":
    main()
