"""Audit the contents and reachability of the scalar correction dictionaries."""

import ast
import re
from pathlib import Path

from cases import ALIASES, SOURCE, corrections


def name(key):
    return ALIASES.get(key, key.lower() + "f")


def words(body):
    body = re.sub(r"/\*.*?\*/|//[^\n]*", "", body, flags=re.DOTALL)
    return [int(x, 16) for x in re.findall(r"0x([a-fA-F0-9]+)", body)]


def audit_tables(source, expected):
    # Metal flattens some [n][2] arrays to [2*n].
    arrays = re.findall(
        r"\b(?:uint32_t|uint) ASIF_HARD_(\w+)\[(\d+)\](\[2\])?\s*=\s*\{([^;]*)\};",
        source,
    )
    tables = {}
    for key, n, pairs, body in arrays:
        data = words(body)
        if len(data) != int(n) * (2 if pairs else 1) or name(key) in tables:
            raise ValueError(f"bad table declaration: {key}")
        tables[name(key)] = list(zip(data[::2], data[1::2], strict=True))
    if tables != expected:
        raise ValueError("correction arrays do not match scalar manifest")

    seen = set()
    pattern = r"\b(uint32_t|uint64_t|uint|ulong) ASIF_BLOOM([12])_(\w+)(?:\[(\d+)\])?\s*=\s*([^;]+);"
    for ty, number, key, size, body in re.findall(pattern, source):
        fn = name(key)
        salt = 0x9E3779B1 if number == "1" else 0x85EBCA6B
        width = 32 if ty in ("uint32_t", "uint") else 64
        n = width * int(size or 1)
        data = words(body)
        if n not in (64, 256) or len(data) * width != n or (fn, number) in seen:
            raise ValueError(f"unexpected filter declaration: {key} {number}")
        # The two multiplicative hashes use the high 6 or 8 bits of the low
        # 32-bit product. Recompute the complete filter, including unused bits.
        shift = 26 if n == 64 else 24
        mask = [0] * len(data)
        for word, _ in tables[fn]:
            bit = ((word * salt) & 0xFFFFFFFF) >> shift
            mask[bit // width] |= 1 << (bit % width)
        if data != mask:
            raise ValueError(f"bad membership filter: {key} {number}")
        seen.add((fn, number))
    if seen != {(fn, i) for fn in expected for i in ("1", "2")}:
        raise ValueError("missing membership filter")


def scaling_code(source):
    # Check both normalizing and rounding operations including their bit casts.
    start = source.index("asif_mc_up64(")
    end = source.index("\n}", source.index("asif_mc_scale_df_pow2(", start))
    return (
        source[start:end]
        .replace("uint32_t", "uint")
        .replace("__builtin_clz(", "clz(")
        .replace("asif_clz32(", "clz(")
        .replace("ASIF_HD ", "")
    )


def audit():
    source = SOURCE.read_text()
    expected = {}
    for fn, x, out in corrections(source):
        expected.setdefault(fn, []).append((x, out))
    audit_tables(source, expected)
    metal = Path("kernels/metal/asif_math_core_cr.metal").read_text()
    cuda = Path("kernels/cuda/asif_math_sci_cuda.cu").read_text()
    for other in (metal, cuda):
        if scaling_code(source) != scaling_code(other):
            raise ValueError("scaled-pair rounding code differs across backends")
    audit_tables(metal, expected)
    suite = {"exp2f", "log2f", "sinf", "cosf", "tanhf", "erff"}
    audit_tables(
        cuda,
        {fn: expected[fn] for fn in suite},
    )
    tree = ast.parse(Path("kernels/tpu/asif_scilin_tpu.py").read_text())
    jax_tables = {
        target.id: ast.literal_eval(node.value)
        for node in tree.body
        if isinstance(node, ast.Assign)
        for target in node.targets
        if isinstance(target, ast.Name) and target.id.startswith("HARD_")
    }
    if set(jax_tables) != {"HARD_EXP2", "HARD_SINPI", "HARD_COSPI"}:
        raise ValueError("unexpected JAX correction manifest")
    for key, entries in jax_tables.items():
        if expected[name(key.removeprefix("HARD_"))] != entries:
            raise ValueError(f"bad JAX table: {key}")
    print(
        f"{len(expected)} scalar and Metal dictionaries, {len(suite)} CUDA, "
        f"{len(jax_tables)} JAX. All stored pairs and filters match."
    )


if __name__ == "__main__":
    audit()
