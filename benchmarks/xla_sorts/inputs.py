"""Save the HLO that XLA's passes get and print, from stock JAX, without a GPU.

usage: inputs.py OUT [CASE ...]
Writes OUT/in/CASE-SIZE.in.hlo, what XLA's own passes made of it, and OUT/ordinary/NAME.hlo.
It compiles for an L4 from its description. The input of the passes does not
depend on the card. Needs the JAX nightly of the archived session, see docs/xla-sorts.md.
"""

import os
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]).resolve()
DUMP = tempfile.TemporaryDirectory(prefix="xla-sorts-")
ROWS = any(case.startswith("rows") for case in sys.argv[2:])
os.environ["JAX_PLATFORMS"] = "cpu"
os.environ["XLA_FLAGS"] = (
    f"--xla_dump_to={DUMP.name} --xla_dump_hlo_as_text --xla_dump_large_constants "
    "--xla_dump_hlo_pass_re=.*(sort-rewriter|scatter.determinism).*"
    + (" --xla_gpu_deterministic_ops=true" if ROWS else "")
)
sys.path.insert(0, str(OUT / "session"))

import jax  # ty: ignore[import-not-found]
import jax.numpy as jnp  # ty: ignore[import-not-found]
import sorts  # ty: ignore[import-not-found]
from jax import lax  # ty: ignore[import-not-found]
from jax.experimental import topologies  # ty: ignore[import-not-found]
from jax.sharding import make_single_device_sharding  # ty: ignore[import-not-found]

F, I = jnp.float32, jnp.int32
POWERS = [str(m) for m in (*range(12, 19), 20, 22, 24)]
SHAPES = [
    "9x8",
    "10x8",
    "11x8",
    "12x8",
    "13x8",
    "14x8",
    "15x8",
    "17x8",
    "19x8",
    "21x8",
    "8x64",
    "11x64",
    "14x64",
    "16x64",
    "18x64",
    "14x52",
    "14x53",
    "16x36",
    "16x37",
    "18x24",
    "18x25",
    "19x1",
    "20x3",
]
CUBES = [m for m in POWERS if int(m) % 3 == 0]


def of_session(case, arm):
    return sorts.programs(case)[0][arm]


def flat(n, *kinds):
    return [((n,), k) for k in kinds]


def cube(n, kind):
    side = round(n ** (1 / 3))
    assert side**3 == n
    return [((side,) * 3, kind)]


def rows(n):
    return [((n // sorts.COLS,), I), ((n // sorts.COLS, sorts.COLS), F)]


# case: (function, sizes, shapes of the arguments)
CASES = {
    "lex2i": (of_session("lex2-small", "S0"), POWERS, lambda n: flat(n, I, I)),
    "lex2f": (of_session("lex2-float", "S0"), POWERS, lambda n: flat(n, F, F)),
    "lex3i": (of_session("lex3-small", "S0"), POWERS, lambda n: flat(n, I, I, I)),
    "grad": (of_session("grad", "G0"), POWERS, lambda n: flat(n, F, F)),
    "bcoo": (of_session("bcoo", "B0"), POWERS, lambda n: [((n,), F), ((n, 2), I)]),
    "major": (lambda x: jnp.sort(x, axis=0), SHAPES, lambda n: [(n, I)]),
    "majorf": (lambda x: jnp.argsort(x, axis=0), SHAPES, lambda n: [(n, F)]),
    "cube": (lambda x: jnp.sort(x, axis=0), CUBES, lambda n: cube(n, I)),
    "cubef": (lambda x: jnp.argsort(x, axis=0), CUBES, lambda n: cube(n, F)),
    "rows": (of_session("rows", "D0"), POWERS, rows),
    "rowsD1": (of_session("rows", "D1"), POWERS, rows),
}


def attention(q, k, v):
    weights = jax.nn.softmax(jnp.einsum("bqhd,bkhd->bhqk", q, k) / 8.0)
    return weights @ jnp.moveaxis(v, 2, 1)


def mlp(a, b, x, y):
    def loss(w):
        return jnp.mean((jnp.tanh(x @ w[0]) @ w[1] - y) ** 2)

    return jax.value_and_grad(loss)((a, b))


def lstm(w, x):
    def step(h, row):
        new = jnp.tanh(jnp.concatenate([h, row], -1) @ w)
        return new, new

    return lax.scan(step, jnp.zeros((x.shape[1], 32)), x)


def conv(x, k):
    layout = ("NHWC", "HWIO", "NHWC")
    return lax.conv_general_dilated(x, k, (2, 2), "SAME", dimension_numbers=layout)


def pool(x):
    window = (1, 2, 2, 1)
    return lax.reduce_window(x, -jnp.inf, lax.max, window, window, "VALID")


def loop(x):
    def body(c):
        return jnp.sin(c[0]), c[1] + 1

    return lax.while_loop(lambda c: c[1] < 10, body, (x, 0))


def update(x, i):
    return lax.dynamic_update_slice(x, lax.dynamic_slice(x, (i,), (10,)) * 2, (i,))


def entropy(x, y):
    return -jnp.mean(jnp.sum(jax.nn.log_softmax(x) * y, -1))


V, M = ((1000,), F), ((64, 100), F)
IMAGE, KERNEL, SCAN = (
    ((8, 32, 32, 3), F),
    ((3, 3, 3, 16), F),
    [((48, 32), F), ((20, 8, 16), F)],
)
WAVES = [jnp.sin, jnp.cos, jnp.tanh]
# Modules without a sort and without a scatter.
ORDINARY = {
    "attention": (attention, [((4, 64, 8, 32), F)] * 3),
    "mlp-grad": (mlp, [(s, F) for s in ((64, 128), (128, 10), (256, 64), (256, 10))]),
    "scan": (lstm, SCAN),
    "scan-grad": (jax.grad(lambda w, x: lstm(w, x)[1].sum()), SCAN),
    "conv": (conv, [IMAGE, KERNEL]),
    "conv-grad": (jax.grad(lambda k, x: conv(x, k).sum()), [KERNEL, IMAGE]),
    "norm": (lambda x: (x - x.mean(0)) / jnp.sqrt(x.var(0) + 1e-5), [((512, 64), F)]),
    "pool": (pool, [IMAGE]),
    "cumsum": (jnp.cumsum, [V]),
    "fft": (jnp.fft.rfft, [((8, 1024), F)]),
    "while": (loop, [V]),
    "cond": (lambda p, x: lax.cond(p, *WAVES[:2], x), [((), jnp.bool_), V]),
    "switch": (lambda i, x: lax.switch(i, WAVES, x), [((), I), V]),
    "gather": (lambda x, i: x[i], [((1000, 8), F), ((300,), I)]),
    "slices": (update, [V, ((), I)]),
    "one-hot": (lambda i: jax.nn.one_hot(i, 100), [((64,), I)]),
    "compare": (lambda x, y: jnp.where((x < y) | ((x == y) & (y > 0)), x, y), [V, V]),
    "argmax": (lambda x: jnp.argmax(x, 1), [M]),
    "logsumexp": (jax.scipy.special.logsumexp, [M]),
    "cross-entropy": (jax.grad(entropy), [M, M]),
    "random": (
        lambda k: jax.random.normal(jax.random.wrap_key_data(k), (1000,)),
        [((2,), jnp.uint32)],
    ),
    "transpose": (
        lambda x: jnp.transpose(x, (2, 0, 1)).reshape(8, -1) + 1,
        [((4, 6, 8), F)],
    ),
    "integers": (lambda x, y: (x << 3) ^ (y >> 2) % 7, [((1000,), I)] * 2),
    "bf16": (
        lambda x, y: (x.astype(jnp.bfloat16) @ y.astype(jnp.bfloat16)).astype(F),
        [((64, 64), F)] * 2,
    ),
    "bytes": (lambda x: jnp.bitwise_count(x).sum(), [((4096,), jnp.uint8)]),
    "pad-clip": (lambda x: jnp.clip(jnp.pad(x, 3), -1, 1), [((30, 30), F)]),
    "cholesky": (jnp.linalg.cholesky, [((16, 16), F)]),
    "empty-result": (lambda x: x[:0], [V]),
    "bessel": (jax.scipy.special.i0e, [V]),
    "three-results": (lambda x: (x.sum(), x.max(), x.min()), [V]),
}


def card(name):
    config = (HERE / "cards" / f"{name}.txtpb").read_text()
    topology = topologies.get_topology_desc(
        platform="cuda", target_config=config, topology="1x1x1"
    )
    return topology.devices[0]


def clean(text):
    """Drop source locations and metadata, which hold paths of this host."""
    tables = r"\n(FileNames|FunctionNames|FileLocations|StackFrames)\n(?:\d.*\n)*"
    text = re.sub(tables, "\n", text)
    text = re.sub(r", metadata=\{(?:[^{}\"]|\"[^\"]*\")*\}", "", text)
    one = r", sharding=\{mesh\[\], (?:\[(?:\{\}(?:, )?)*\]|replicated)\}"
    text = re.sub(one, "", text)
    assert "{...}" not in text, "a shortened constant"
    for word in ("/home", "metadata", "sharding={"):
        assert word not in text, word
    return re.sub(r"\n{3,}", "\n\n", text)


def dumps(name, function, shapes, device):
    """The HLO before and after each run of a pass, in the order of the passes."""
    for old in Path(DUMP.name).iterdir():
        old.unlink()

    def f(*x):
        return function(*x)

    f.__name__ = name
    where = make_single_device_sharding(device)
    args = [jax.ShapeDtypeStruct(s, k, sharding=where) for s, k in shapes]
    jax.jit(f).lower(*args).compile()
    found = sorted(Path(DUMP.name).glob(f"*.jit_{name}.0*"))
    assert found, name
    return found


def main():
    device = card("l4")
    names = sys.argv[2:] or [c for c in CASES if not c.startswith("rows")]
    (OUT / "in").mkdir(exist_ok=True)
    for case in names:
        function, sizes, shapes = CASES[case]
        for size in sizes:
            m, _, columns = size.partition("x")
            n = (1 << int(m), int(columns)) if columns else 1 << int(m)
            found = dumps(f"{case}_{size}", function, shapes(n), device)
            last = "scatter_determinism_expander" if ROWS else "sort-rewriter"
            for tag, part in (("in", f"before_{last}"), ("xla", f"after_{last}")):
                texts = [p for p in found if part in p.name]
                if texts:
                    text = clean(texts[0].read_text())
                    (OUT / "in" / f"{case}-{size}.{tag}.hlo").write_text(text)
            assert (OUT / "in" / f"{case}-{size}.in.hlo").exists(), (case, size)
    if not sys.argv[2:]:
        (OUT / "ordinary").mkdir(exist_ok=True)
        for name, (function, shapes) in ORDINARY.items():
            found = dumps(f"o_{name.replace('-', '_')}", function, shapes, device)
            text = next(
                p for p in found if "before_sort-rewriter" in p.name
            ).read_text()
            assert not re.search(r" (sort|scatter)\(", text), name
            (OUT / "ordinary" / f"{name}.hlo").write_text(clean(text))
    print(len(list((OUT / "in").glob("*.in.hlo"))), "inputs saved")


if __name__ == "__main__":
    main()
