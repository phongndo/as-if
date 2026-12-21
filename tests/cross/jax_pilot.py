"""No downloads. Report actual JAX devices, integer checks, native controls and HLO."""

import hashlib
import platform
import re
import sys
import time
from importlib import metadata

import binary32 as ref
import binary32_jax as soft  # ty: ignore[import-not-found]
import jax  # ty: ignore[import-not-found]
import jax.numpy as jnp  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]
import q4_jax
from float_cases import triples
from jax import lax  # ty: ignore[import-not-found]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def show_device(required):
    print(platform.system(), platform.machine(), sys.version)
    for package in ("jax", "jaxlib", "libtpu", "numpy", "jax-cuda13-plugin"):
        try:
            print(package, metadata.version(package))
        except metadata.PackageNotFoundError:
            pass
    devices = jax.devices()
    target = devices[0]
    print("device", target.platform, target.device_kind, "count", len(devices))
    print("driver/runtime", target.client.platform_version)
    print(
        "x64",
        jax.config.x64_enabled,
        "precision",
        jax.config.jax_default_matmul_precision,
    )
    if required != target.platform or sys.byteorder != "little":
        raise ValueError("wrong backend or byte order")
    stats = target.memory_stats() or {}
    print(
        "memory",
        {
            k: v
            for k, v in stats.items()
            if k in ("bytes_limit", "bytes_in_use", "peak_bytes_in_use")
        },
    )


def execute(label, fn, *args):
    """Compile variants separately. The optimized program may differ from StableHLO."""
    start = time.monotonic()
    lowered = jax.jit(fn).lower(*args)
    program = lowered.compile()
    result = program(*args)
    jax.block_until_ready(result)
    print(
        label,
        "devices",
        sorted(d.device_kind for d in result.devices()),
        "shape",
        result.shape,
        "setup_and_call_s",
        round(time.monotonic() - start, 3),
    )
    if result.devices() != {jax.devices()[0]}:
        raise ValueError("unexpected result placement")
    for stage, hlo in (("stable", lowered.as_text()), ("optimized", program.as_text())):
        if not hlo:
            print(label, stage, "unavailable")
            continue
        ops = re.findall(
            r"(?:stablehlo\.|= [a-z0-9_]+\[\S* )(rsqrt|sqrt|divide|add|multiply|optimization[_-]barrier|opt-barrier|dot|dot_general)\b",
            hlo,
        )
        print(
            label,
            stage,
            sha(hlo.encode()),
            {op: ops.count(op) for op in sorted(set(ops))},
        )
        if stage == "optimized" and label in ("divroot", "guarded", "plain", "barrier"):
            for line in [
                l
                for l in hlo.splitlines()
                if re.search(r"(rsqrt|sqrt|divide|multiply|add|opt-barrier)\(", l)
            ][:8]:
                print("HLO", label, line.strip().split(", metadata=")[0][:155])
    return np.asarray(result)


def compare(label, got, reference):
    x = np.ascontiguousarray(got).view(np.uint32)
    y = np.asarray(reference, dtype=np.uint32)
    if x.shape != y.shape or not x.size:
        raise ValueError("bad output dimensions")
    nan = (x & ref.MASK) > ref.INF
    bad = np.flatnonzero((x != y) & ~(nan & ((y & ref.MASK) > ref.INF)))
    samples = [(int(i), f"{x[i]:08x}", f"{y[i]:08x}") for i in bad[:3]]
    print(
        "words", label, x.size, "wrong", len(bad), "sha256", sha(x.tobytes()), samples
    )
    return len(bad)


def arithmetic():
    rows = list(triples())
    a, b, c = [np.array(u, np.uint32) for u in zip(*rows, strict=True)]
    print("triples", len(rows), sha(np.array(rows, "<u4").tobytes()))
    # Give the checker nonzero signed subnormals and an intentionally damaged word.
    if (
        compare(
            "negative-control", np.array([0, 0x80000001], np.uint32), [1, 0x80000001]
        )
        != 1
    ):
        raise ValueError("word check failed to detect corruption")
    errors = 0
    separate = [ref.add(ref.mul(x, y), z) for x, y, z in rows]
    fused = [ref.fma(*row) for row in rows]
    for name, fn, expected, args in [
        ("identity", lambda x: x, a, (a,)),
        ("fma", soft.fma, fused, (a, b, c)),
        ("split", lambda x, y, z: soft.add(soft.mul(x, y), z), separate, (a, b, c)),
        ("div", soft.divide, [ref.divide(x, y) for x, y, _ in rows], (a, b)),
        ("rsqrt", soft.rsqrt, [ref.rsqrt(x) for x, _, _ in rows], (a,)),
    ]:
        errors += compare(name, execute(name, fn, *args), expected)
    for name, fn in [
        ("plain", lambda x, y, z: x * y + z),
        ("barrier", lambda x, y, z: lax.optimization_barrier(x * y) + z),
    ]:
        got = execute(name, fn, *(u.view(np.float32) for u in (a, b, c)))
        compare(name + "-vs-fused", got, fused)
        compare(name + "-vs-split", got, separate)
    return errors


def roots():
    u = np.arange(0x3F800000, 0x3F810000, dtype=np.uint32)
    x = u.view(np.float32)
    square = [ref.root(i) for i in u.tolist()]
    direct = [ref.rsqrt(i) for i in u.tolist()]
    staged = [ref.divide(ref.ONE, z) for z in square]
    inv = [ref.divide(ref.ONE, i) for i in u.tolist()]
    compare("native-sqrt", execute("sqrt", lax.sqrt, x), square)
    compare("native-inv", execute("reciprocal", lambda v: 1 / v, x), inv)
    outputs = []
    for label, fn in [
        ("native-rsqrt", lax.rsqrt),
        ("divroot", lambda v: 1 / lax.sqrt(v)),
        ("guarded", lambda v: 1 / lax.optimization_barrier(lax.sqrt(v))),
    ]:
        got = execute(label, fn, x)
        compare(label + "-vs-direct", got, direct)
        compare(label + "-vs-staged", got, staged)
        outputs.append(got.view(np.uint32))
    print(
        "native-rsqrt differences",
        [int(np.count_nonzero(y != outputs[0])) for y in outputs[1:]],
    )
    return compare("software-rsqrt", execute("software-rsqrt", soft.rsqrt, u), direct)


def matmul():
    rng = np.random.Generator(np.random.PCG64(0xA51F))
    w = rng.uniform(-1, 1, (576, 576)).astype(np.float32)
    x = rng.uniform(-1, 1, (64, 576)).astype(np.float32)
    print("input arrays", sha(w.tobytes() + x.tobytes()))
    errors = 0
    for mode in ("default", "highest", "int8"):
        if mode == "int8":
            a = np.rint(x * 127).astype(np.int8)
            b = np.rint(w * 127).astype(np.int8)

            def mm(u, v):
                return jnp.matmul(u, v, preferred_element_type=jnp.int32)
        else:
            a, b = x, w

            def mm(u, v, precision=mode):
                return jnp.matmul(u, v, precision=precision)

        words = []
        for n in (1, 41, 64):
            got = execute(mode + str(n), mm, a[:n], b)
            if got.shape != (n, 576) or got.dtype != (
                np.int32 if mode == "int8" else np.float32
            ):
                raise ValueError("matmul output")
            if mode == "int8":
                exact = a[:n].astype(np.int64) @ b.astype(np.int64)
                errors += int(np.count_nonzero(got != exact))
            words.append(got[0].view(np.uint32))
        print(
            "row0",
            mode,
            [sha(z.tobytes()) for z in words],
            [int(np.count_nonzero(z != words[0])) for z in words[1:]],
        )
    print("int8 vs int64 wrong", errors)
    return errors


def main():
    show_device(sys.argv[1] if len(sys.argv) > 1 else "tpu")
    errors = 0
    for check in (arithmetic, roots, matmul):
        print("BEGIN", check.__name__)
        try:
            errors += check()
        except (ValueError, RuntimeError, TypeError, AttributeError) as exc:
            print(
                "FAILED",
                check.__name__,
                type(exc).__name__,
                str(exc).splitlines()[0][:180],
            )
            errors += 1
    print("integer check errors", errors)
    q4_jax.run(["--source", "asif_tpu_v6e.py", "--explore"])
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
