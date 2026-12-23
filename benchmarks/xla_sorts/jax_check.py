"""Check jax-sort.patch on the CPU against NumPy, and its path on named GPUs.

usage: jax_check.py [wrong]
It copies the installed JAX, applies the patch to the copy and imports that.
"wrong" gives lexsort its keys in the opposite order, which must be seen.
The last line is a record in JSON.
"""

import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIG = 1 << 17  # from here on the patched default is one key for each sort
CUB = 'custom_call_target="xla.gpu.ext.cub_sort'


def patched(folder):
    """Import a copy of the installed JAX with the patch."""
    spec = importlib.util.find_spec("jax")
    assert spec and spec.origin
    shutil.copytree(Path(spec.origin).parent, folder / "jax")
    with (HERE / "jax-sort.patch").open() as patch:
        subprocess.run(["patch", "-s", "-p1", "-d", folder], stdin=patch, check=True)
    sys.path.insert(0, str(folder))
    os.environ["JAX_PLATFORMS"] = "cpu"
    import jax  # ty: ignore[import-not-found]

    assert Path(jax.__file__).is_relative_to(folder)
    return jax


def check(jax, wrong):
    import jax.numpy as jnp  # ty: ignore[import-not-found]
    import numpy as np  # ty: ignore[import-not-found]

    rng = np.random.default_rng(3)
    rows = []

    def same(name, got, want):
        got = np.asarray(got)
        rows.append([name, int(got.shape == want.shape and np.array_equal(got, want))])

    def key(kind, shape):
        few = rng.integers(0, 6, shape)
        if kind == "f4":
            return np.choose(
                few, np.array([0.0, -0.0, np.nan, -1.5, np.inf, 2], np.float32)
            )
        return few.astype(kind)

    def ordered(k):
        return np.where(k == 0, np.float32(0), k) if k.dtype == np.float32 else k

    def keys(ks):
        return ks[::-1] if wrong else ks

    shapes = [((BIG,), 0), ((3, BIG), 1), ((BIG, 2), 0), ((2, BIG, 2), 1)]
    shapes += [((7,), 0), ((5, 9), 0), ((BIG - 1,), -1)]
    kinds = ["i4 i4", "f4 f4", "i4 f4 u1", "? i2 i4 f4", "i4"]
    for shape, axis in shapes:
        for text in kinds:
            ks = tuple(key(k, shape) for k in text.split())
            want = np.lexsort(tuple(map(ordered, ks)), axis=axis)
            name = f"lexsort {shape} {axis} {text}"
            same(name, jnp.lexsort(keys(ks), axis=axis), want)
            if len(set(text.split())) == 1:
                stack = np.stack(keys(ks))
                same(name + " array", jnp.lexsort(stack, axis=axis), want)
    x = np.where(np.isnan(t := key("f4", (BIG,))), 3, t)
    c = rng.standard_normal(BIG, np.float32)
    for axis, shape in ((0, (BIG,)), (0, (-1, 8)), (1, (8, -1))):
        a, b = x.reshape(shape), c.reshape(shape)
        order = np.argsort(ordered(a), axis=axis, kind="stable")
        want = np.empty_like(b)
        np.put_along_axis(want, order, b, axis)

        def f(v, axis=axis):
            return jnp.sort(v, axis=axis)

        same(f"vjp {shape} {axis}", jax.vjp(f, a)[1](b)[0], want)
        want = np.take_along_axis(b, order, axis)
        same(f"jvp {shape} {axis}", jax.jvp(f, (a,), (b,))[1], want)
    return rows


def sorts(jax):
    """Operands of the sort for two keys, and whether the gradient has a U32 index."""
    import jax.numpy as jnp  # ty: ignore[import-not-found]

    def spec(n, kind=jnp.int32):
        return jax.ShapeDtypeStruct((n,), kind)

    def two(a, b):
        return jnp.lexsort((a, b))

    def slope(v, c):
        return jax.jvp(jnp.sort, (v,), (c,))[1]

    out = {}
    for n in (BIG - 1, BIG):
        text = jax.jit(two).lower(spec(n), spec(n)).as_text()
        found = re.findall(r'"stablehlo\.sort"\(([^)]*)\)', text)
        out[str(n)] = [len(operands.split(",")) for operands in found]
    x = spec(BIG, jnp.float32)
    out["u32 in the derivative"] = int("u32" in str(jax.make_jaxpr(slope)(x, x)))
    return out


def paths(jax):
    """CUB calls and other sorts in both programs, compiled for a card without one."""
    import jax.numpy as jnp  # ty: ignore[import-not-found]
    from jax.experimental import topologies  # ty: ignore[import-not-found]
    from jax.sharding import make_single_device_sharding  # ty: ignore[import-not-found]

    def slope(v, c):
        return jax.jvp(jnp.sort, (v,), (c,))[1]

    rows = []
    for card in ("t4", "l4"):
        config = (HERE / "cards" / f"{card}.txtpb").read_text()
        device = topologies.get_topology_desc(
            platform="cuda", target_config=config, topology="1x1x1"
        ).devices[0]
        where = make_single_device_sharding(device)
        for n in (BIG // 2, BIG):
            i = jax.ShapeDtypeStruct((n,), jnp.int32, sharding=where)
            f = jax.ShapeDtypeStruct((n,), jnp.float32, sharding=where)
            for name, function, args in (
                ("lexsort", lambda a, b: jnp.lexsort((a, b)), (i, i)),
                ("gradient", slope, (f, f)),
            ):
                text = jax.jit(function).lower(*args).compile().as_text()
                rows.append([card, name, n, text.count(CUB), text.count(" sort(")])
    return rows


def main():
    wrong = sys.argv[1:] == ["wrong"]
    with tempfile.TemporaryDirectory(prefix="xla-sorts-") as folder:
        jax = patched(Path(folder))
        rows = check(jax, wrong)
        out = {"rows": rows}
        if not wrong:
            out |= {"sorts": sorts(jax), "paths": paths(jax)}
        print(len(rows), "comparisons", [r for r in rows if not r[1]])
        print(json.dumps(out))


if __name__ == "__main__":
    main()
