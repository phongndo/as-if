"""Direct CPU-library probes for llama.cpp 1579b02.

Use a trusted local shared object built for the running CPU. Calls only
the two row primitives. No inference or accelerator is required here.
"""

import argparse
import ctypes as c
import hashlib
import struct
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


class Library:
    def __init__(self, path):
        obj = c.CDLL(str(path.resolve(strict=True)))
        obj.ggml_cpu_init.argtypes = []
        obj.ggml_cpu_init.restype = None
        obj.ggml_cpu_init()
        self.encode = obj.quantize_row_q8_0
        self.encode.argtypes = [c.c_void_p, c.c_void_p, c.c_int64]
        self.encode.restype = None
        self.dot = obj.ggml_vec_dot_nvfp4_q8_0
        self.dot.argtypes = [
            c.c_int,
            c.c_void_p,
            c.c_size_t,
            c.c_void_p,
            c.c_size_t,
            c.c_void_p,
            c.c_size_t,
            c.c_int,
        ]
        self.dot.restype = None

        # Pin both calls to the dispatched CPU type traits. These are
        # the leading fields in ggml-cpu.h at the indicated version.
        class Traits(c.Structure):
            _fields_ = [
                ("from_float", c.c_void_p),
                ("vec_dot", c.c_void_p),
                ("dot_type", c.c_int),
                ("nrows", c.c_int64),
            ]

        obj.ggml_get_type_traits_cpu.argtypes = [c.c_int]
        obj.ggml_get_type_traits_cpu.restype = c.POINTER(Traits)
        q8, nv = (obj.ggml_get_type_traits_cpu(t).contents for t in (8, 40))
        require(
            q8.from_float == c.cast(self.encode, c.c_void_p).value, "Q8_0 conversion"
        )
        require(
            nv.vec_dot == c.cast(self.dot, c.c_void_p).value
            and nv.dot_type == 8
            and nv.nrows == 1,
            "NVFP4 dot",
        )

    def convert(self, data):
        n, r = divmod(len(data), 128)
        require(n and not r and n <= 128, "Q8_0 input")
        out = c.create_string_buffer(34 * n)
        self.encode(data, out, n * 32)
        return out.raw

    def project(self, weights, activation, outer=1.0):
        """Contiguous GGUF rows, followed by a separate rounded outer product."""
        groups, r = divmod(len(activation), 68)
        require(groups and not r and groups <= 64, "Q8_0 blocks")
        stride = groups * 36
        count, r = divmod(len(weights), stride)
        require(count and not r, "weight length")
        w = c.create_string_buffer(weights)
        y = c.c_float()
        out = bytearray()
        for i in range(count):
            self.dot(
                64 * groups, c.byref(y), 0, c.byref(w, i * stride), 0, activation, 0, 1
            )
            out.extend(struct.pack("<f", y.value * outer))
        return bytes(out)


def cases():
    # The two RN divisions and the direct division straddle an integer
    # rounding boundary. Only the second code enters this dot.
    x = [11.0, float.fromhex("0x1.62c58cp-5")] + [0.0] * 62
    w = bytearray(36)
    w[0], w[5] = 56, 2
    yield "inverse", struct.pack("<64f", *x), bytes(w)
    # Three nonzero products +341376, +2^-10, -341376. Quantization is
    # exact. Grouping the small value with either large one loses it.
    x = [0.0] * 64
    x[0], x[16], x[32] = 127.0, 1.0, 127.0
    w = bytearray(36)
    w[0], w[1], w[2] = 126, 1, 126
    w[4], w[12], w[20] = 7, 1, 15
    yield "tree", struct.pack("<64f", *x), bytes(w)


def write_inputs(path, slices, captures):
    """Write the verified GGUF rows and F32 activations, with no answers."""
    import weights
    from experts import pinned_routes

    pinned_routes(captures, "CPU")
    items = weights.plan()
    with path.open("xb") as f:
        for key in ("w13", "w2"):
            name = f"gg-{key}-47"
            f.write(weights.region(slices, False, name, items[name]))
            for _, tensors in captures.values():
                f.write(tensors[key][0])
    print("GGML input", hashlib.sha256(path.read_bytes()).hexdigest())


def batches(data):
    p = 0
    out = []
    for width in (2304, 1152):
        n = 2304 * width * 9 // 16
        w = data[p : p + n]
        p += n
        n = 4 * width
        out.append((w, [data[p + i * n : p + (i + 1) * n] for i in range(18)]))
        p += 18 * n
    require(p == len(data), "probe length")
    return out


def run(lib, data):
    out = bytearray()
    for w, vectors in batches(data):
        for x in vectors:
            activation = lib.convert(x)
            out.extend(activation)
            out.extend(lib.project(w, activation))
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path)
    p.add_argument("--batch", nargs=2, metavar=("INPUT", "OUTPUT"), type=Path)
    a = p.parse_args()
    lib = Library(a.path)
    print(a.path.name, hashlib.sha256(a.path.read_bytes()).hexdigest())
    for label, x, w in cases():
        y = lib.convert(x)
        z = lib.project(w, y)
        print(
            label,
            y[:4].hex(),
            hashlib.sha256(y).hexdigest(),
            f"{int.from_bytes(z, 'little'):08x}",
        )
    if a.batch:
        path, result = a.batch
        data = path.read_bytes()
        print("GGML input", hashlib.sha256(data).hexdigest())
        out = run(lib, data)
        with result.open("xb") as f:
            f.write(out)
        print("GGML output", hashlib.sha256(out).hexdigest())


if __name__ == "__main__":
    main()
