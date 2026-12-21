"""Check all decoded tensor bytes against the pinned Q4_0 file, offline."""

import importlib
import math
import sys
from pathlib import Path

import numpy as np  # ty: ignore[import-not-found]


def main():
    sys.path.insert(0, str(Path("kernels/tpu").resolve()))
    driver = importlib.import_module("asif_smol_tpu")
    bf = Path(".local/refs/smol-bf16.gguf")
    q4 = Path(".local/refs/smol-q4_0.gguf")
    if sys.byteorder != "little":
        raise ValueError("little endian required")
    try:
        driver.ensure_gguf(__file__)
    except ValueError as e:
        if "SHA-256" not in str(e):
            raise
    else:
        raise ValueError("accepted the test source as weights")
    for path, expected in [(bf, driver.SMOL_BF16_SHA256), (q4, driver.SMOL_Q4_SHA256)]:
        # The check must never initiate a download.
        print(path, driver.check_gguf(path, (expected,)))
    _, q, start = driver.parse_gguf_header(q4)
    _, b, offset = driver.parse_gguf_header(bf)
    if q.keys() != b.keys() or len(q) != 272:
        raise ValueError("different tensor sets")
    blocks = floats = 0
    qread = driver.tensor_readers(q, start)
    bread = driver.tensor_readers(b, offset)
    with q4.open("rb") as ref, bf.open("rb") as raw:
        for name, (size, t, pos) in sorted(q.items()):
            dims, kind, _ = b[name]
            if (*dims, *((1,) * (4 - len(dims)))) != size:
                raise ValueError(f"dimensions for {name}")
            n = math.prod(size)
            if (t, kind) == (0, 0):
                num = n * 4
                floats += n
            elif (t, kind) == (2, 30) and n % 32 == 0:
                num = n // 32 * 18
                blocks += n // 32
            else:
                raise ValueError(f"unexpected types for {name}")
            ref.seek(start + pos)
            want = ref.read(num)
            for stream, (read_quant, read_norm) in ((ref, qread), (raw, bread)):
                if t == 0:
                    got = read_norm(stream, name, n).tobytes()
                else:
                    scale, vals = read_quant(stream, name, size[1], size[0] // 32)
                    if (
                        np.any(vals < -8)
                        or np.any(vals > 7)
                        or not np.all(np.isfinite(scale))
                    ):
                        raise ValueError(f"invalid data in {name}")
                    half = scale.astype("<f2")
                    if not np.array_equal(
                        half.astype("<f4").view("<u4"), scale.view("<u4")
                    ):
                        raise ValueError(f"inexact half in {name}")
                    u = (vals.reshape((-1, 32)) + 8).astype("u1")
                    encoded = np.empty((len(u), 18), "u1")
                    encoded[:, :2] = half.view("u1").reshape((-1, 2))
                    encoded[:, 2:] = u[:, :16] | (u[:, 16:] << 4)
                    got = encoded.tobytes()
                if len(want) != num or want != got:
                    first = next(
                        (
                            i
                            for i, (x, y) in enumerate(zip(want, got, strict=False))
                            if x != y
                        ),
                        min(len(want), len(got)),
                    )
                    raise ValueError(f"{stream.name} {name} differs at byte {first}")
    print(
        "matched tensors",
        len(q),
        "blocks",
        blocks,
        "FP32",
        floats,
        "bytes",
        18 * blocks + 4 * floats,
    )


if __name__ == "__main__":
    main()
