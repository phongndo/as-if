"""Probe the local functions without loading models or clouds."""

import argparse
import ast
import hashlib
import importlib
import subprocess
import sys
from pathlib import Path

import jax  # ty: ignore[import-not-found]
import jax.numpy as jnp  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]
from jax import lax  # ty: ignore[import-not-found]


def scales(path):
    required = {"f2u", "u2f", "scale_pow2_down_jax", "ldexp_jax"}
    nodes = [
        fn
        for fn in ast.walk(ast.parse(path.read_text()))
        if isinstance(fn, ast.FunctionDef) and fn.name in required
    ]
    if len(nodes) != 4 or {fn.name for fn in nodes} != required:
        raise ValueError(f"cannot identify scale helpers in {path}")
    env = {"jnp": jnp, "lax": lax, "words": importlib.import_module("binary32_jax")}
    # Only the four definitions above from the two tracked source files.
    exec(compile(ast.Module(list(nodes), []), str(path), "exec"), env)  # noqa: S102
    return env["scale_pow2_down_jax"], env["ldexp_jax"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-dir", type=Path, default=Path("kernels/tpu"))
    args_cli = parser.parse_args()
    raw = subprocess.check_output(["build/scale-reference"])
    rows = np.frombuffer(raw, dtype=np.uint32).reshape((-1, 3))
    print(len(rows), hashlib.sha256(raw).hexdigest())
    if len(rows) != 3439444:
        raise ValueError("incomplete reference stream")
    sys.path.insert(0, str(Path("kernels/tpu").resolve()))
    print(jax.__version__, jax.default_backend(), jax.devices())
    errors = 0
    for module in ("asif_smol_tpu", "asif_tpu_v6e"):
        path = args_cli.source_dir / (module + ".py")
        down, shift = scales(path)
        for name, method in (("ldexp", shift), ("down", down)):
            if name == "down":
                s = rows[:, 1].view(np.int32)
                data = rows[(s <= 0) & (s > -(1 << 31))]
                args = -data[:, 1].view(np.int32)
            else:
                data = rows
                args = data[:, 1].view(np.int32)
            inputs = (jnp.asarray(data[:, 0].view(np.float32)), jnp.asarray(args))
            for mode, call in (("eager", method), ("jit", jax.jit(method))):
                out = np.asarray(call(*inputs)).view(np.uint32)
                # Contract for already encoded words. Avoid host NaN conversions.
                special = np.array(
                    [
                        0x7F800000,
                        0x7F800001,
                        0x7FC01234,
                        0xFF800000,
                        0xFFA54321,
                        0xFFFFFFFF,
                    ],
                    np.uint32,
                )
                for exponent in (-(1 << 31), -1, 0, 1, (1 << 31) - 1):
                    got = call(
                        jnp.asarray(special.view(np.float32)), jnp.int32(exponent)
                    )
                    if not np.array_equal(np.asarray(got).view(np.uint32), special):
                        print(
                            module, name, mode, "nonfinite encoding changed", exponent
                        )
                        errors += 1
                bad = np.flatnonzero(out != data[:, 2])
                print(module, name, mode, len(data), "wrong", len(bad))
                errors += len(bad)
                for i in bad[:2]:
                    w, _, want = data[i]
                    print(f"{w:08x} arg={args[i]} want={want:08x} got={out[i]:08x}")
    if errors:
        sys.exit(1)


if __name__ == "__main__":
    main()
