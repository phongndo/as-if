"""Adversarial word tests for the arithmetic used in the JAX workload."""

import argparse
import hashlib
import importlib.util
import sys
from pathlib import Path
from struct import pack, unpack

import binary32 as ref
import jax  # ty: ignore[import-not-found]
import jax.numpy as jnp  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]
from float_cases import triples


def word(x):
    return unpack("<I", pack("<f", x))[0]


def vectors(path):
    result = {f: [] for f in ("exp2f", "sinpif", "cospif")}
    count = 0
    with path.open() as stream:
        for line in stream:
            parts = line.split()
            if parts[0] == "end":
                if len(parts) != 2 or int(parts[1]) != count or stream.read():
                    raise ValueError("bad oracle trailer")
                break
            name, x, y = parts
            if name in result:
                result[name].append((int(x, 16), int(y, 16)))
            count += 1
        else:
            raise ValueError("missing oracle trailer")
    if any(len(values) < 1000 for values in result.values()):
        raise ValueError("incomplete oracle vectors")
    for i in range(-151, 130):
        result["exp2f"].append(
            (word(i), ref.encode(1 << max(i + 149, 0), 1 << max(-149 - i, 0)))
        )
    return result


def run(module, path, verbose=False):
    primitives = module.jax_primitives()
    print(jax.__version__, jax.default_backend(), jax.devices())
    raw = list(triples())
    print(
        "triples", hashlib.sha256(b"".join(pack("<III", *v) for v in raw)).hexdigest()
    )
    print("vectors", hashlib.sha256(path.read_bytes()).hexdigest())
    cases = vectors(path)
    failed = 0

    def check(label, fn, rows, expected):
        nonlocal failed
        inputs = [
            jnp.asarray(np.array(c, dtype=np.uint32).view(np.float32))
            for c in zip(*rows, strict=True)
        ]
        for mode, method in (("eager", fn), ("jit", jax.jit(fn))):
            got = np.asarray(method(*inputs)).view(np.uint32).tolist()
            bad = [
                i
                for i, (a, b) in enumerate(zip(got, expected, strict=True))
                if not ref.matches(a, b)
            ]
            failed += len(bad)
            print(f"{label} {mode} checked={len(got)} wrong={len(bad)}")
            for i in bad if verbose else bad[:3]:
                line = " ".join(f"{x:08x}" for x in rows[i])
                print(f"  {line} got={got[i]:08x} want={expected[i]:08x}")

    for name, arity, oracle in (
        ("fma", 3, ref.fma),
        ("divide", 2, ref.divide),
        ("rsqrt", 1, ref.rsqrt),
        ("add", 2, ref.add),
        ("sub", 2, ref.sub),
        ("mul", 2, ref.mul),
    ):
        rows = [t[:arity] for t in raw]
        check(
            name, getattr(primitives, name), rows, [oracle(*values) for values in rows]
        )
    for name, fn in (
        ("exp2f", primitives.exp2),
        ("sinpif", lambda x: primitives.sincospi(x)[1]),
        ("cospif", lambda x: primitives.sincospi(x)[0]),
    ):
        check(name, fn, [(x,) for x, _ in cases[name]], [y for _, y in cases[name]])
    return failed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--module", type=Path, default=Path("kernels/tpu/asif_scilin_tpu.py")
    )
    ap.add_argument("--vectors", type=Path, default=Path("build/oracle.vectors"))
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    spec = importlib.util.spec_from_file_location("workload", args.module)
    if spec is None or spec.loader is None:
        raise ValueError("missing JAX module")
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(args.module.resolve().parent))
    spec.loader.exec_module(module)
    if run(module, args.vectors, args.verbose):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
