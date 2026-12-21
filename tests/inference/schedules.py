"""Compare all words of multiple schedules and greedy continuations offline."""

import argparse
import hashlib
import json
from pathlib import Path

import replay


def tokens(n, seed):
    # Independent of model input generation and random module versions.
    out = []
    for _ in range(n):
        seed = (1664525 * seed + 1013904223) & 0xFFFFFFFF
        out.append((seed * replay.VOCAB) >> 32)
    return out


def cases():
    yield "corner", [replay.VOCAB - 1], 2
    yield "zeros", [0] * 15, 3
    yield "alternating", [0, replay.VOCAB - 1] * 8, 3
    yield "repeated", [33] * 17, 4
    yield "pinned", replay.PROMPT, replay.COUNT
    for n in (31, 32, 33, 63, 64, 65, 127, 128, 129, 257):
        yield f"seed-{n}", tokens(n, 1009 * n + 17), 3


def normalize(data, count, live, stride):
    """Require zero padding per head and remove it to compare different strides."""
    fields = replay.finite_cache(data, count, stride)
    if not count <= live <= stride:
        raise ValueError("short cache stride")
    out = bytearray(fields["tokens"])
    out.extend(fields["logits"].cast("B"))
    for name in ("K", "V"):
        x = fields[name]
        for head in range(90):
            block = x[head * stride * 64 : (head + 1) * stride * 64]
            if any(block[live * 64 :]):
                raise ValueError(f"nonzero {name} padding at head {head}")
            out.extend(block[: live * 64].cast("B"))
    return bytes(out)


def last_choice(data, count, live):
    arrays = replay.planes(data, count, live)
    return b"".join(
        p.tobytes()
        for p in (
            arrays["tokens"][-1:],
            arrays["logits"][-replay.VOCAB :],
            arrays["K"],
            arrays["V"],
        )
    )


def match(tag, expected, actual, count, live):
    if expected != actual:
        replay.compare(expected, actual, count, live)
        raise ValueError(f"schedule differs {tag}")


def check_case(args, name, prompt, count):
    n = len(prompt)
    live = n + count - 1

    def execute(ids, steps, stride, threads, chunk):
        plan = replay.request(ids, steps, stride, threads, chunk)
        stream = replay.run(args.model, plan, args.binary)
        replay.controls(stream, steps, stride)
        return normalize(stream, steps, live, stride)

    ref = execute(prompt, count, live, 1, 0)
    if name == "pinned":
        full = replay.run(args.model, replay.request(), args.binary)
        if replay.controls(full) != replay.TRACE_SHA256:
            raise ValueError("pinned prompt differs")
        match(name, ref, normalize(full, count, live, replay.STRIDE), count, live)
    path = f"{name}.words"
    if args.compare:
        match(name, (args.compare / path).read_bytes(), ref, count, live)
    if args.save:
        (args.save / path).write_bytes(ref)
    # The 64-token pinned continuation replaces 23 single-token steps
    # with a single prefill. Its final choice and both caches must agree.
    forced = prompt + list(replay.planes(ref, count, live)["tokens"][:-1])
    end = last_choice(ref, count, live)
    trials = [
        (n, 1, live + 1),
        (min(n, 7), args.threads, live + 17),
        (min(n, 16), args.threads, live),
        (n, args.threads, live + 3),
    ]
    for chunk, threads, stride in trials:
        other = execute(prompt, count, stride, threads, chunk)
        match((name, chunk, threads, stride), ref, other, count, live)
    whole = execute(forced, 1, live + 3, args.threads, live)
    match((name, "continuation"), end, whole, 1, live)
    return {
        "name": name,
        "prompt": n,
        "generated": count,
        "live": live,
        "input_sha256": hashlib.sha256(replay.request(prompt, count, live)).hexdigest(),
        "compact_sha256": hashlib.sha256(ref).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=Path, default=replay.MODEL)
    parser.add_argument("--binary", type=Path, default=Path("build/smol-words"))
    parser.add_argument("--threads", type=int, choices=range(1, 17), default=2)
    parser.add_argument("--save", type=Path, help="retain compact serial traces")
    parser.add_argument(
        "--compare", type=Path, help="compare to another directory's serial traces"
    )
    parser.add_argument("--only", choices=[name for name, _, _ in cases()])
    args = parser.parse_args()
    replay.check_weight(args.model)
    if args.save:
        if args.compare and args.save.resolve() == args.compare.resolve():
            parser.error("save and compare must be distinct")
        args.save.mkdir(parents=True, exist_ok=True)
    for name, prompt, count in cases():
        if not args.only or args.only == name:
            print(
                json.dumps(check_case(args, name, prompt, count), sort_keys=True),
                flush=True,
            )


if __name__ == "__main__":
    main()
