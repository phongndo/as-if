"""Compare the actual JIT wrapper for both signs through the first failure."""

import hashlib
import subprocess
import sys
from pathlib import Path

import jax  # ty: ignore[import-not-found]
import jax.numpy as jnp  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from kernels.tpu.asif_scilin_tpu import jax_primitives

END = 0x33FC1538 + 1
CHUNK = 1 << 19


def main():
    evaluate = jax.jit(jax_primitives().sincospi)
    print(jax.__version__, jax.devices(), "x64", jax.config.x64_enabled)
    if sys.byteorder != "little":
        raise ValueError("little-endian reference stream required")
    digest = hashlib.sha256()
    with subprocess.Popen(["build/tiny-sine"], stdout=subprocess.PIPE) as proc:
        stream = proc.stdout
        if stream is None:
            raise ValueError("missing reference")
        for start in range(0, END, CHUNK):
            stop = min(start + CHUNK, END)
            raw = stream.read(4 * (stop - start))
            if len(raw) != 4 * (stop - start):
                raise ValueError(f"short stream in block {start:08x}")
            digest.update(raw)
            expected = np.frombuffer(raw, dtype=np.uint32)
            mag = np.arange(start, stop, dtype=np.uint32)
            for sign in (np.uint32(0), np.uint32(0x80000000)):
                x = (mag | sign).view(np.float32)
                cos, sin = evaluate(jnp.asarray(x))
                for name, got, want in (
                    ("sinpi", sin, expected | sign),
                    ("cospi", cos, np.full_like(mag, 0x3F800000)),
                ):
                    bits = np.asarray(got).view(np.uint32)
                    if bits.shape != want.shape:
                        raise ValueError("bad output shape")
                    bad = np.flatnonzero(bits != want)
                    if len(bad):
                        i = bad[0]
                        raise ValueError(
                            f"{name} x={mag[i] | sign:08x} got={bits[i]:08x} "
                            f"want={want[i]:08x}"
                        )
            if stop % (1 << 27) == 0:
                print(f"through {stop - 1:08x} both signs")
        if stream.read(1) or proc.wait() != 0:
            raise ValueError("bad reference trailer or exit")
    print(f"matched {2 * END} words per function. Positive sine {digest.hexdigest()}")


if __name__ == "__main__":
    main()
