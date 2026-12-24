"""Compile the PTX modules with NVIDIA's tools and run them on a GPU. Runs on the VM, beside its files.

  python3 ptx64_device.py compile ARCH...     ptxas and nvlink, and a listing of the native code
  python3 ptx64_device.py run BLOCKS [MODULE...]
                                              the plan in plan.json, on the GPU of this machine, with
                                              at most that many blocks of 2^20 pseudorandom inputs

Python loads the driver library itself, so no C++ and no CUDA header is between the PTX text and the
device. The native code that runs is the one that `compile` listed. Each result is one line of JSON.
"""

import collections
import ctypes
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from ctypes import byref, c_int, c_size_t, c_uint, c_uint32, c_uint64, c_void_p
from pathlib import Path

REDIST = "https://developer.download.nvidia.com/compute/cuda/redist/"
# From redistrib_13.0.2.json. A VM without a GPU has no CUDA tools, and compiling there is cheaper.
ARCHIVES = {
    "cuda_nvcc/linux-x86_64/cuda_nvcc-linux-x86_64-13.0.88-archive.tar.xz":
        "48e35be3cfbf4b4fbc16828eaec8a7048ee789403049dc409f7b643d6259cf7a",
    "cuda_cuobjdump/linux-x86_64/cuda_cuobjdump-linux-x86_64-13.0.85-archive.tar.xz":
        "bd624dcb2089842add8f293efab1d21aa076c98b36d8dcb64347fe08fb03315d",
    "cuda_nvdisasm/linux-x86_64/cuda_nvdisasm-linux-x86_64-13.0.85-archive.tar.xz":
        "0541e0230f724a43d67288ef882c63351d0c302bf567591b7620d40f93c2c93c",
}  # fmt: skip
BITS = 20
BLOCK = 1 << BITS


def say(**row):
    print(json.dumps(row), flush=True)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tool(*command):
    start = time.perf_counter()
    run = subprocess.run(command, capture_output=True, text=True, check=False)
    seconds = round(time.perf_counter() - start, 1)
    if run.returncode:
        say(failed=command, output=(run.stdout + run.stderr)[-3000:])
        raise SystemExit(1)
    return run.stdout, run.stderr, seconds


def fetch_tools():
    """Get NVIDIA's own archives if the VM has no ptxas."""
    if shutil.which("ptxas"):
        return
    folder = Path("cuda").resolve()
    folder.mkdir()
    for path, want in ARCHIVES.items():
        with urllib.request.urlopen(REDIST + path) as reply:
            data = reply.read()
        if sha(data) != want:
            raise SystemExit(f"{path} has another hash")
        archive = folder / Path(path).name
        archive.write_bytes(data)
        tool("tar", "xJf", str(archive), "-C", str(folder), "--strip-components=1")
    os.environ["PATH"] = f"{folder / 'bin'}:{os.environ['PATH']}"


def compile_modules(archs):
    fetch_tools()
    plan = json.loads(Path("plan.json").read_text())
    for name in ("ptxas", "nvlink", "cuobjdump"):
        out, _, _ = tool(name, "--version")
        say(tool=name, version=out.strip().splitlines()[-1])
    objects = {}
    for arch in archs:
        for name, module in plan["modules"].items():
            parts = []
            for source in module["ptx"]:
                part = Path(f"{Path(source).stem}.{arch}.o")
                if part not in objects:
                    command = ["ptxas", f"-arch={arch}", "-c", source, "-o", str(part)]
                    _, err, seconds = tool(*command)
                    objects[part] = seconds
                    say(command=" ".join(command), seconds=seconds, ptx=sha(Path(source).read_bytes()),
                        object=sha(part.read_bytes()), bytes=part.stat().st_size,
                        warnings=err.strip()[-500:])  # fmt: skip
                    if source in plan["listed"]:
                        listing(part)
                parts.append(str(part))
            out = f"{name}.{arch}.cubin"
            command = ["nvlink", f"-arch={arch}", *parts, "-o", out]
            _, err, seconds = tool(*command)
            say(command=" ".join(command), seconds=seconds, cubin=sha(Path(out).read_bytes()),
                bytes=Path(out).stat().st_size, warnings=err.strip()[-500:])  # fmt: skip


def listing(part):
    """The native code as cuobjdump prints it. Its encoding has no public specification."""
    text, _, _ = tool("cuobjdump", "-sass", str(part))
    names = re.findall(r"/\*[0-9a-f]{4,}\*/\s+(?:@!?U?P\w+\s+)?([A-Z][A-Z0-9_]*)", text)
    functions = re.findall(r"^\s*Function : (\S+)", text, re.MULTILINE)
    marks = {
        m: len(re.findall(rf"\.{m}\b", text)) for m in ("FTZ", "SAT", "RM", "RP", "RZ")
    }
    say(sass=str(part), sha256=sha(text.encode()), lines=text.count("\n"), functions=len(functions),
        instructions=len(names), marks=marks, counts=dict(collections.Counter(names).most_common()))  # fmt: skip


class Device:
    """The few calls of the driver API that the test needs."""

    def __init__(self):
        self.lib = ctypes.CDLL("libcuda.so.1")
        self.lib.cuGetErrorName.argtypes = [c_int, c_void_p]
        self.call("cuInit", c_uint(0))
        device, major, minor, version = c_int(), c_int(), c_int(), c_int()
        self.call("cuDeviceGet", byref(device), c_int(0))
        name = ctypes.create_string_buffer(100)
        self.call("cuDeviceGetName", name, c_int(100), device)
        self.call("cuDeviceGetAttribute", byref(major), c_int(75), device)
        self.call("cuDeviceGetAttribute", byref(minor), c_int(76), device)
        self.call("cuDriverGetVersion", byref(version))
        self.name = name.value.decode()
        self.arch = f"sm_{major.value}{minor.value}"
        self.driver_api = version.value
        self.context = c_void_p()
        self.call("cuCtxCreate_v2", byref(self.context), c_uint(4), device)
        self.heap = 1 << 30
        self.call("cuCtxSetLimit", c_int(2), c_size_t(self.heap))

    def call(self, name, *args):
        code = getattr(self.lib, name)(*args)
        if code:
            text = ctypes.c_char_p()
            self.lib.cuGetErrorName(code, byref(text))
            raise RuntimeError(f"{name}: {code} {(text.value or b'').decode()}")

    def load(self, path):
        module = c_void_p()
        self.call("cuModuleLoad", byref(module), str(path).encode())
        return module

    def symbol(self, module, name):
        address, size = c_uint64(), c_size_t()
        self.call(
            "cuModuleGetGlobal_v2", byref(address), byref(size), module, name.encode()
        )
        return address, size.value

    def memory(self, size):
        address = c_uint64()
        self.call("cuMemAlloc_v2", byref(address), c_size_t(size))
        return address

    def free(self, address):
        self.call("cuMemFree_v2", address)

    def clear(self, address, size):
        self.call("cuMemsetD8_v2", address, ctypes.c_ubyte(0), c_size_t(size))

    def put(self, address, data):
        self.call(
            "cuMemcpyHtoD_v2", address, ctypes.c_char_p(data), c_size_t(len(data))
        )

    def get(self, address, size):
        data = ctypes.create_string_buffer(size)
        self.call("cuMemcpyDtoH_v2", data, address, c_size_t(size))
        return data.raw

    def launch(self, module, name, threads, *args, block=256):
        function = c_void_p()
        self.call("cuModuleGetFunction", byref(function), module, name.encode())
        pointers = (c_void_p * len(args))(
            *(ctypes.cast(byref(a), c_void_p) for a in args)
        )
        grid = (threads + block - 1) // block
        self.call("cuLaunchKernel", function, c_uint(grid), c_uint(1), c_uint(1), c_uint(block),
                  c_uint(1), c_uint(1), c_uint(0), c_void_p(), pointers, c_void_p())  # fmt: skip
        self.call("cuCtxSynchronize")


def mix(z):
    import numpy as np  # ty: ignore[import-not-found]

    z = (z ^ (z >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
    z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
    return z ^ (z >> np.uint64(31))


def list_sums(columns, words):
    """asif_digest of ptx64_inputs.h for each 1,024 rows."""
    import numpy as np  # ty: ignore[import-not-found]

    h = mix(mix(mix(mix(columns[2]) + columns[1]) + columns[0]) + words)
    return np.add.reduceat(h, np.arange(0, len(h), 1024))


def run_lists(gpu, module, label, name, entry):
    import numpy as np  # ty: ignore[import-not-found]

    for kind, item in entry["lists"].items():
        flat = np.fromfile(f"{name}.{kind}", dtype=np.uint64).reshape(
            entry["arguments"], -1
        )
        count = flat.shape[1]
        columns = [*flat, *[np.zeros(count, np.uint64)] * (3 - len(flat))]
        places = [gpu.memory(8 * count) for _ in range(4)]
        for place, column in zip(places, columns, strict=False):
            gpu.put(place, column.tobytes())
        gpu.clear(places[3], 8 * count)
        start = time.perf_counter()
        gpu.launch(
            module, f"{name}_list", count, places[3], *places[:3], c_uint64(count)
        )
        seconds = time.perf_counter() - start
        words = np.frombuffer(gpu.get(places[3], 8 * count), np.uint64)
        for place in places:
            gpu.free(place)
        want = np.fromfile(f"{name}.{kind}.sums", dtype=np.uint64)
        bad = np.flatnonzero(list_sums(columns, words) != want)
        row = {"module": label, "function": name, "inputs": kind, "count": count, "wrong_blocks": len(bad),
               "digest": f"{int(np.add.reduce(want)):016x}", "seconds": round(seconds, 3)}  # fmt: skip
        if len(bad):
            first = int(bad[0])
            row["block"] = first
            row["words"] = f"{label}.{name}.{kind}.{first}.bad"
            words[1024 * first : 1024 * first + 1024].tofile(row["words"])
        if count != item["count"]:
            raise SystemExit(f"{name}.{kind} has {count} rows")
        say(**row)


def run_random(gpu, module, label, name, blocks):
    import numpy as np  # ty: ignore[import-not-found]

    want = np.fromfile(f"{name}.digests", dtype=np.uint64)[:blocks]
    if len(want) != blocks:
        raise SystemExit(f"{name}: no digests for {blocks} blocks")
    each, step = 256, 64
    sums, got, seen, start = gpu.memory(8 * (step + 1)), [], 0, time.perf_counter()
    for first in range(0, blocks, step):
        size = min(step, blocks - first)
        gpu.clear(sums, 8 * (step + 1))
        gpu.launch(module, f"{name}_digest", size * BLOCK // each, sums, c_uint64(first << BITS),
                   c_uint32(each), c_uint32(BITS), c_uint32(size))  # fmt: skip
        part = np.frombuffer(gpu.get(sums, 8 * (size + 1)), np.uint64)
        got.append(part[:-1])
        seen += int(part[-1])
    seconds = time.perf_counter() - start
    gpu.free(sums)
    bad = np.flatnonzero(np.concatenate(got) != want)
    row = {"module": label, "function": name, "inputs": "random", "count": seen, "wrong_blocks": len(bad),
           "digest": f"{int(np.add.reduce(want)):016x}", "seconds": round(seconds, 3)}  # fmt: skip
    if len(bad):
        row["block"] = int(bad[0])
        row["words"] = f"{label}.{name}.random.{row['block']}.bad"
        out = gpu.memory(8 * BLOCK)
        gpu.launch(
            module,
            f"{name}_random",
            BLOCK,
            out,
            c_uint64(row["block"] << BITS),
            c_uint64(BLOCK),
        )
        Path(row["words"]).write_bytes(gpu.get(out, 8 * BLOCK))
        gpu.free(out)
    say(**row)


def run_sweep(gpu, module, label, name, planted=None):
    """All 2^32 words, with the digest and the line of tests/oracle/neon_sweep.c."""
    import numpy as np  # ty: ignore[import-not-found]

    sums, start = gpu.memory(16), time.perf_counter()
    gpu.clear(sums, 16)
    for part in range(16):
        gpu.launch(module, f"{name}_sweep", (1 << 28) // 256, sums, c_uint32(part << 28), c_uint32(256),
                   c_uint32(planted is not None), c_uint32(planted or 0))  # fmt: skip
    digest, seen = np.frombuffer(gpu.get(sums, 16), np.uint64)
    gpu.free(sums)
    say(module=label, sweep=f"{name} inputs={seen} scalar={digest:016x}",
        planted=None if planted is None else f"{planted:08x}",
        seconds=round(time.perf_counter() - start, 3))  # fmt: skip


def run_plan(most, labels):
    plan = json.loads(Path("plan.json").read_text())
    index = json.loads(Path("index.json").read_text())
    query = "--query-gpu=name,compute_cap,driver_version,memory.total"
    info, _, _ = tool("nvidia-smi", query, "--format=csv,noheader")
    gpu = Device()
    say(device=gpu.name, arch=gpu.arch, driver=info.strip(), driver_api=gpu.driver_api,
        python=platform.python_version(), heap=gpu.heap)  # fmt: skip
    for label, module in plan["modules"].items():
        if labels and label not in labels:
            continue
        path = Path(f"{label}.{gpu.arch}.cubin")
        start = time.perf_counter()
        loaded = gpu.load(path)
        say(
            module=label,
            cubin=sha(path.read_bytes()),
            load_seconds=round(time.perf_counter() - start, 3),
        )
        if module.get("counters"):
            address, size = gpu.symbol(loaded, "asif_cover")
            gpu.clear(address, size)
        for name in module.get("functions", []):
            run_lists(gpu, loaded, label, name, index["functions"][name])
            run_random(gpu, loaded, label, name, min(most, module["blocks"]))
            if module.get("counters"):
                counts = gpu.get(address, size)
                gpu.clear(address, size)
                Path(f"{label}.{name}.{gpu.arch}.counts").write_bytes(counts)
        for name, planted in module.get("sweeps", []):
            run_sweep(gpu, loaded, label, name, planted)
        gpu.call("cuModuleUnload", loaded)
    say(done=True)


def main():
    if sys.argv[1] == "compile":
        compile_modules(sys.argv[2:])
        say(done=True)
    else:
        run_plan(int(sys.argv[2]), sys.argv[3:])


if __name__ == "__main__":
    main()
