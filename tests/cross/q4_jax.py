"""Reproduce Q4 contraction with the suite's own arrays and JIT expression.

The exact oracle uses the nibble layout, binary32 input words and specified
block order. It does not use a floating-point accumulator.
"""

import argparse
import ast
import copy
import hashlib
import sys
from pathlib import Path

import binary32 as ref
import jax  # ty: ignore[import-not-found]
import jax.numpy as jnp  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]
from jax import lax  # ty: ignore[import-not-found]

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "kernels/tpu/asif_tpu_v6e.py"


def digest(words):
    h = 14695981039346656037
    for w in words:
        h = ((h ^ int(w)) * 1099511628211) & ((1 << 64) - 1)
    return f"{h:016x}"


def rounded_scale(index, activation):
    # Round each decimal constant from its rational definition.
    if activation:
        start, step = ref.encode(ref.UNIT, 250), ref.encode(ref.UNIT, 40)
    else:
        start, step = ref.encode(ref.UNIT, 200), ref.encode(3 * ref.UNIT, 100)
    return ref.add(start, ref.mul(ref.encode((index & 65535) << 133), step))


def mix(x):
    mask = (1 << 32) - 1
    x &= mask
    for shift, prime in ((16, 0x7FEB352D), (15, 0x846CA68B)):
        x = ((x ^ (x >> shift)) * prime) & mask
    return x ^ (x >> 16)


def oracle(inputs):
    sw, w, sx, x = inputs
    m, blocks = sw.shape
    if (m, blocks, w.shape, sx.shape, x.shape) != (
        1024,
        128,
        (1024, 128, 16),
        (1, 128),
        (1, 128, 32),
    ):
        raise ValueError("unexpected input dimensions")
    sw = sw.view(np.uint32).tolist()
    sx = sx.view(np.uint32).tolist()[0]
    x = x[0].tolist()
    w = w.tolist()
    for j in range(blocks):
        seed = 0xCAFEBABE
        v = [int(mix(j * 67 + k + seed * 131) & 255) - 128 for k in range(32)]
        if sx[j] != rounded_scale(mix(j * 2246822519 + seed), True) or x[j] != v:
            raise ValueError(f"activation generation differs at {j}")
    strict = []
    fused = []
    first = None
    for i in range(m):
        a = b = 0
        for j in range(blocks):
            n = i * blocks + j
            if sw[i][j] != rounded_scale(mix(n * 2654435761 + 0x1234567), False):
                raise ValueError(f"weight scale differs at {i} {j}")
            u = w[i][j]
            if u != [mix(n * 31 + k + 0x9E3779B9) & 255 for k in range(16)]:
                raise ValueError(f"weight bytes differ at {i} {j}")
            d = sum(
                ((u[k % 16] >> (4 * (k // 16)) & 15) - 8) * x[j][k] for k in range(32)
            )
            scale = ref.mul(sw[i][j], sx[j])
            dot = ref.encode(d * ref.UNIT)
            prev = a
            a = ref.add(a, ref.mul(scale, dot))
            b = ref.fma(scale, dot, b)
            if first is None and a != b:
                first = (i, j, scale, d, prev, a, b)
        strict.append(a)
        fused.append(b)
    print("first difference", first)
    if first != (0, 2, 0x3A66310D, 4710, 0x3E8679AA, 0x408CC0EF, 0x408CC0EE):
        raise ValueError("unexpected first differing prefix")
    print("exact separate", digest(strict), "fused", digest(fused))
    return np.array(strict, np.uint32), np.array(fused, np.uint32)


def suite(source):
    # Extract only the local kernel and the original fixed data generator.
    body = next(
        fn.body
        for fn in ast.parse(source.read_text()).body
        if isinstance(fn, ast.FunctionDef) and fn.name == "run_jax_tpu_suite"
    )
    kernel = next(
        fn
        for fn in body
        if isinstance(fn, ast.FunctionDef) and fn.name == "q4_q8_linear_jax"
    )
    start = next(
        i
        for i, node in enumerate(body)
        if isinstance(node, ast.Assign)
        and ast.unparse(node.targets[0]) == "(m_q4, nb_q4)"
    )
    end = next(
        i
        for i, node in enumerate(body)
        if isinstance(node, ast.Assign) and ast.unparse(node.targets[0]) == "y_q4"
    )
    env = {"jax": jax, "jnp": jnp, "np": np, "lax": lax}
    setup = [fn for fn in body if isinstance(fn, ast.FunctionDef) and fn.name == "sep"]
    exec(compile(ast.Module([*setup, *body[start:end]], []), str(source), "exec"), env)  # noqa: S102
    return (
        kernel,
        env,
        tuple(env[n] for n in ("w_sc_np", "w_qs_np", "x_sc_np", "x_qs_np")),
    )


def run(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--explore", action="store_true", help="also lower experimental controls"
    )
    parser.add_argument("--source", type=Path, default=SOURCE)
    args = parser.parse_args(argv)
    jax.config.update("jax_default_matmul_precision", "highest")
    jax.config.update("jax_enable_x64", True)
    print(jax.__version__, jax.devices(), jax.config.x64_enabled)
    kernel, env, inputs = suite(args.source)
    print("arrays", hashlib.sha256(b"".join(a.tobytes() for a in inputs)).hexdigest())
    strict, fused = oracle(inputs)
    print("separate vs fused", np.count_nonzero(strict != fused))
    variants = {"suite": None}
    if args.explore:
        variants.update(
            {
                "plain": "lax.mul(sc, d_bm)",
                "barrier": "lax.optimization_barrier(lax.mul(sc, d_bm))",
                "wide": "(sc.astype(jnp.float64)*d_bm.astype(jnp.float64)).astype(jnp.float32)",
            }
        )
    failed = False
    for label, expr in variants.items():
        fn = copy.deepcopy(kernel)
        fn.name = "projection_" + label
        if expr is not None:
            step = next(
                node
                for node in fn.body
                if isinstance(node, ast.FunctionDef) and node.name == "step"
            )
            if not isinstance(step.body[-1], ast.Return):
                raise ValueError("unexpected accumulation code")
            step.body[-1] = ast.parse(f"return lax.add(acc, {expr}), None").body[0]
        exec(  # noqa: S102
            compile(
                ast.fix_missing_locations(ast.Module([fn], [])),
                str(args.source),
                "exec",
            ),
            env,
        )
        result = env[fn.name](*(jnp.asarray(a) for a in inputs))
        got = np.asarray(result).view(np.uint32)
        if got.shape != (1, 1024):
            raise ValueError("unexpected output shape")
        n = np.count_nonzero(strict != got[0])
        nf = np.count_nonzero(fused != got[0])
        print(label, digest(got[0]), "vs separate", n, "vs fused", nf)
        if label == "suite" and n:
            failed = True
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    run()
