"""Identify the live BF16 matrix path and compare batch and row orders."""

import argparse
from hashlib import sha256

from llama import MODEL, WEIGHTS, digest, driver

SWEEP = {
    "tokens": "461f89134501a140c906cf91a5ec7f06d34df4196f5f7c5f3818d753e599c605",
    "stock": "ab187491967ed835436cd135aea3d606306bf5085ab345446dd93424df617efe",
    "rows": "0b8a1faf86b6272407654beac131f25cc2069d9da09615fe2e132d3c4fcbd3bd",
    "serial": "ec46eb4746bdabfc92044cf368720ab5a81022f5737edcad29ed85a25009db2b",
}

# S is the serial command in the all-position build. Only request the
# single-column policies when at least one such product occurs.
WIDE = "567ABCDGHILMNUV"
ONE = "EFJKO"
BATCH = "89PQRT"


def differences(left, right):
    if len(left) != len(right):
        raise ValueError("logit sizes")
    if left == right:
        return "identical"
    a, b = memoryview(left).cast("I"), memoryview(right).cast("I")
    first = next(i for i in range(len(a)) if a[i] != b[i])
    diff = sum(x != y for x, y in zip(a, b))
    return (
        f"{diff}/{len(a)} changed, first position={first // 49152} "
        f"index={first % 49152} {a[first]:08x}/{b[first]:08x}"
    )


def greedy(data):
    width = 49152
    words = memoryview(data).cast("f")
    for i in range(0, len(words), width):
        row = words[i : i + width]
        yield max(range(width), key=row.__getitem__)


def changes(left, right):
    return [
        (i, a, b) for i, (a, b) in enumerate(zip(greedy(left), greedy(right))) if a != b
    ]


def serial_logits(prompt, steps, seed, tokens, all_logits=False):
    with driver("smol-all", prompt, steps, seed, all_logits=True) as (other, run):
        if other != tokens:
            raise ValueError("serial tokens")
        _, data = run("S")
        return data if all_logits else data[-49152 * 4 * (steps + 1) :]


def witness(tokens, stock, rows, serial, all_logits):
    if (
        digest(tokens)
        != "ec252fd4a263ce8134d3d76f2f2ddfab0a66402d2ba7f0557bc16b07b83c7d57"
    ):
        raise ValueError("unexpected 41-token sequence")
    expected = (
        "a35b708dbd7d455f1653d30c5789baf86c2e1b24db17150dc3fcb76aa0673842"
        if all_logits
        else "cebeaf78669f713472268c1a1ba51c423547144c3649fead5fa6a642cda2a989"
    )
    if rows != serial or changes(stock, rows) != [
        (40 if all_logits else 0, 3711, 2049)
    ]:
        raise ValueError("41-token greedy witness did not reproduce")
    stock, rows = stock[-49152 * 4 :], rows[-49152 * 4 :]
    if (
        digest(stock) != expected
        or digest(rows)
        != "623a9f01581fd776173431b3726389f2e4574623f30deebb0eb89b3a1bbe8565"
    ):
        raise ValueError("41-token final logit bits changed")
    for name, data in (("batch", stock), ("one at a time", rows)):
        scores = memoryview(data).cast("f")
        print(f"{name}: 3711={scores[3711]} 2049={scores[2049]}", flush=True)


def check(prompt, steps, seed, all_logits):
    name = "matrix-all" if all_logits else "matrix-trace"
    plain = "smol-all" if all_logits else "smol-stock"
    with driver(plain, prompt, steps, seed, all_logits=all_logits) as (tokens, run):
        _, expected = run(0)
    serial = serial_logits(prompt, steps, seed, tokens, all_logits)
    with driver(name, prompt, steps, seed, all_logits=all_logits) as (other, run):
        if tokens != other:
            raise ValueError("tokens")
        _, stock = run(0)
        _, rows = run(1)
        if stock != expected:
            raise ValueError("interposition changed baseline")
        print(
            f"seed={seed} batch={prompt}+{steps} all={all_logits} tokens={digest(tokens)} "
            f"stock={digest(stock)} row={digest(rows)} {differences(stock, rows)}",
            flush=True,
        )
        print(
            f"greedy changes (output index, stock, row): {changes(stock, rows)}",
            flush=True,
        )
        _, both = run(2)
        if serial != both:
            raise ValueError("unexplained difference from one-token evaluation")
        if all_logits:
            _, attention = run(3)
            print(
                f"serial={digest(serial)} vs stock: {differences(serial, stock)} "
                f"vs row: {differences(serial, rows)}",
                flush=True,
            )
            print(
                f"vs attention: {differences(serial, attention)} "
                f"vs both: {differences(serial, both)}",
                flush=True,
            )
            print(
                f"greedy (output index, serial, stock): {changes(serial, stock)}",
                flush=True,
            )
            if prompt < 64 and (rows != both or stock != attention):
                raise ValueError("attention path changed below tile size")
        if (prompt, steps, seed) == (41, 0, 29):
            witness(tokens, stock, rows, serial, all_logits)
        modes = WIDE + (ONE if steps or prompt == 1 or not all_logits else "")
        for commands, want in (("4", rows), (modes, serial), (BATCH, expected)):
            for mode in commands:
                _, got = run(mode)
                if got != want:
                    raise ValueError(f"matrix mode {mode}: {differences(want, got)}")
        print(
            f"matched {len(serial) // 4} logits per mode: 4 row; {modes} serial; {BATCH} stock",
            flush=True,
        )
        return {
            k: sha256(b).digest()
            for k, b in (
                ("tokens", tokens),
                ("stock", stock),
                ("rows", rows),
                ("serial", serial),
            )
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sweep", action="store_true")
    args = parser.parse_args()
    if digest(MODEL.read_bytes()) != WEIGHTS:
        raise ValueError("weights")
    combined = {k: sha256() for k in SWEEP}
    for seed in (11, 29, 47):
        if args.sweep:
            for prompt in (2, 3, 4, 5, 7, 8, 16, 32, 41, 63, 64, 128):
                for key, value in check(prompt, 0, seed, True).items():
                    combined[key].update(value)
            continue
        check(64, 0, seed, False)
        check(16, 4, seed, False)
        check(1, 0, seed, False)
        check(1, 7, seed, False)
        check(8, 0, seed, True)
    check(41, 0, 29, False)
    if args.sweep:
        for key, h in combined.items():
            if h.hexdigest() != SWEEP[key]:
                raise ValueError(f"changed {key} sweep digest: {h.hexdigest()}")
        print("36-case sweep: token and three reference logit digests reproduced")
    else:
        check(64, 0, 29, True)
        check(65, 0, 29, False)
        check(41, 0, 29, True)


if __name__ == "__main__":
    main()
