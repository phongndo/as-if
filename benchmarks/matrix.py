"""Identify the live BF16 matrix path and compare batch and row orders."""

import argparse
from llama import MODEL, WEIGHTS, digest, driver


def differences(left, right):
    if len(left) != len(right):
        raise ValueError("logit sizes")
    if left == right:
        return "identical"
    a, b = memoryview(left).cast("I"), memoryview(right).cast("I")
    first = next(i for i in range(len(a)) if a[i] != b[i])
    diff = sum(x != y for x, y in zip(a, b))
    return (f"{diff}/{len(a)} changed, first position={first//49152} "
            f"index={first%49152} {a[first]:08x}/{b[first]:08x}")


def greedy(data):
    width = 49152
    words = memoryview(data).cast("f")
    for i in range(0, len(words), width):
        row = words[i:i+width]
        yield max(range(width), key=row.__getitem__)


def changes(left, right):
    return [(i, a, b) for i, (a, b) in enumerate(zip(greedy(left), greedy(right))) if a != b]


def witness(tokens, stock, rows, serial):
    if digest(tokens) != "ec252fd4a263ce8134d3d76f2f2ddfab0a66402d2ba7f0557bc16b07b83c7d57":
        raise ValueError("unexpected 41-token sequence")
    if rows != serial[-49152*4:] or changes(stock, rows) != [(0, 3711, 2049)]:
        raise ValueError("41-token greedy witness did not reproduce")
    for name, data in (("batch", stock), ("one at a time", rows)):
        scores = memoryview(data).cast("f")
        print(f"{name}: 3711={scores[3711]} 2049={scores[2049]}", flush=True)


def check(prompt, steps, seed, all_logits):
    name = "matrix-all" if all_logits else "matrix-trace"
    plain = "smol-all" if all_logits else "smol-stock"
    with driver(plain, prompt, steps, seed, all_logits=all_logits) as (tokens, run):
        _, expected = run(0)
        if all_logits:
            _, serial = run("S")
    with driver(name, prompt, steps, seed, all_logits=all_logits) as (other, run):
        if tokens != other:
            raise ValueError("tokens")
        _, stock = run(0)
        _, rows = run(1)
        if stock != expected:
            raise ValueError("interposition changed baseline")
        print(f"seed={seed} batch={prompt}+{steps} all={all_logits} tokens={digest(tokens)} "
              f"stock={digest(stock)} row={digest(rows)} {differences(stock, rows)}", flush=True)
        print(f"greedy changes (output index, stock, row): {changes(stock, rows)}", flush=True)
        if all_logits:
            _, both = run(2)
            _, attention = run(3)
            print(f"serial={digest(serial)} vs stock: {differences(serial, stock)} "
                  f"vs row: {differences(serial, rows)}", flush=True)
            print(f"vs attention: {differences(serial, attention)} "
                  f"vs both: {differences(serial, both)}", flush=True)
            print(f"greedy (output index, serial, stock): {changes(serial, stock)}", flush=True)
            if serial != both:
                raise ValueError("unexplained difference from one-token evaluation")
            if prompt < 64 and (rows != both or stock != attention):
                raise ValueError("attention path changed below tile size")
        elif (prompt, steps, seed) == (41, 0, 29):
            with driver("smol-all", prompt, steps, seed, all_logits=True) as (ids, run_serial):
                if ids != tokens:
                    raise ValueError("serial tokens")
                witness(tokens, stock, rows, run_serial("S")[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sweep", action="store_true")
    args = parser.parse_args()
    if digest(MODEL.read_bytes()) != WEIGHTS:
        raise ValueError("weights")
    for seed in (11, 29, 47):
        if args.sweep:
            for prompt in (2, 3, 4, 5, 7, 8, 16, 32, 41, 63, 64, 128):
                check(prompt, 0, seed, True)
            continue
        check(64, 0, seed, False)
        check(16, 4, seed, False)
        check(8, 0, seed, True)
    check(41, 0, 29, False)
    if not args.sweep:
        check(64, 0, 29, True)


if __name__ == "__main__":
    main()
