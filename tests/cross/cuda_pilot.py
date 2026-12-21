"""Execute the T4 pilot. The host mode runs the same RMSNorm fixtures locally."""

import hashlib
import json
import platform
import re
import subprocess
import sys
import time
from array import array
from collections import Counter
from pathlib import Path

from binary32 import ONE, UNIT, divide, encode, fma, mul, root
from rms_rows import EPS, check, split_witness


def run(*args: str, timeout: int = 90) -> int:
    print("RUN", *args)
    start = time.perf_counter()
    result = subprocess.run(args, check=False, timeout=timeout)
    print("EXIT", result.returncode, "elapsed_s", round(time.perf_counter() - start, 3))
    return result.returncode


def words(binary: str) -> int:
    split_witness()
    passed = [check([binary], d) for d in (32, 96, 576)]
    # A reset between the first and second blocks changes both nonzero outputs.
    want = array("I", [0]) * (5 * 64)
    for row, a in enumerate((ONE, 1, 0x80000001, 0x80000000, 0x007FFFFF)):
        b = 0x3F800801 if row == 0 else 0
        s = fma(b, b, mul(a, a))
        inv = divide(ONE, root(fma(s, encode(UNIT, 64), EPS)))
        want[row * 64], want[row * 64 + 32] = mul(a, inv), mul(b, inv)
    raw = subprocess.check_output([binary, "--sparse", "64"], timeout=30)
    got = memoryview(raw).cast("I")
    bad = [
        (i, hex(x), hex(y))
        for i, (x, y) in enumerate(zip(got, want, strict=True))
        if x != y
    ]
    print(
        "d=64",
        len(got),
        "mismatches",
        len(bad),
        bad[:6],
        hashlib.sha256(raw).hexdigest(),
    )
    print("selected", [f"{got[i]:08x}" for i in (0, 32, 64, 128, 192, 256)])
    return int(bool(bad) or not all(passed))


def main() -> int:
    print(platform.system(), platform.machine(), sys.version)
    if sys.byteorder != "little":
        raise ValueError("little-endian runner required")
    if sys.argv[1:] == ["host"]:
        return run(
            "clang++",
            "-std=c++17",
            "-x",
            "c++",
            "-O3",
            "-fno-fast-math",
            "-ffp-contract=off",
            "-DASIF_HOST_ONLY",
            "rms_cuda.cu",
            "-o",
            "rms",
        ) or words("./rms")
    info = subprocess.check_output(
        [
            "nvidia-smi",
            "--query-gpu=name,compute_cap,memory.total,driver_version",
            "--format=csv,noheader",
        ],
        text=True,
    ).strip()
    print("GPU", info)
    sm = info.split(",")[1].strip().replace(".", "")
    if not sm.isdigit():
        raise ValueError("bad device")
    run("nvcc", "--version")
    run("g++", "--version")
    compiler = [
        "nvcc",
        "-std=c++17",
        "-O3",
        "-arch=sm_" + sm,
        "--fmad=false",
        "--ftz=false",
        "--prec-div=true",
        "--prec-sqrt=true",
        "-Xcompiler=-ffp-contract=off",
    ]
    status = run(*compiler, "--keep", "rms_cuda.cu", "-lcublas", "-o", "rms")
    if not status:
        status |= words("./rms")
        for path in Path.cwd().glob("*.ptx"):
            ptx = path.read_bytes()
            print("ptx_sha256", path.name, hashlib.sha256(ptx).hexdigest())
            for section in ptx.decode().split(".entry "):
                if "k_smol_rmsnorm32" in section.split("\n")[0]:
                    for inst in section.split("}", 1)[0].splitlines():
                        if re.search(r"(div|sqrt|fma|add|mul)\.[\w.]*f32\b", inst):
                            print("PTX", inst.strip())
        dump = subprocess.check_output(["cuobjdump", "--dump-sass", "rms"], timeout=30)
        print("sass_sha256", hashlib.sha256(dump).hexdigest())
        (function,) = [
            s
            for s in dump.decode().split("Function : ")
            if "k_smol_rmsnorm32" in s.split("\n")[0]
        ]
        print(
            "sass_counts",
            Counter(
                re.findall(
                    r"/\*[0-9a-f]+\*/\s+(?:@!?P\w+\s+)?([A-Z][A-Z0-9_.]*)", function
                )
            ),
        )
        for line in function.splitlines():
            if re.search(r"\b(MUFU|FCHK|FSET|FFMA|FMUL|FADD|BAR)\b", line):
                print(line.strip())
        ftz = ["--ftz=true" if a == "--ftz=false" else a for a in compiler]
        status |= run(*ftz, "rms_cuda.cu", "-lcublas", "-o", "flushed")
        if not status:
            raw = subprocess.check_output(["./flushed", "--sparse", "64"], timeout=30)
            probe = memoryview(raw).cast("I")
            print(
                "FTZ control", [f"{probe[i]:08x}" for i in (0, 32, 64, 128, 192, 256)]
            )
            if len(probe) != 320 or probe[64] != 0 or probe[128] != 0x80000000:
                status |= 1
    suite = run(*compiler, "asif_h100.cu", "-o", "math")
    if not suite:
        path = Path("result.json")
        path.unlink(missing_ok=True)
        suite |= run("./math", "--all-2p32", "--json", "result.json", timeout=125)
        summary = json.loads(path.read_text())
        print("RESULT", summary)
        expected = {
            "failures": 0,
            "root_reference": "integer-midpoints-v1",
            "cbrt_tested": 1 << 32,
            "rsqrt_tested": 1 << 32,
            "cbrt_err_asif": 0,
            "rsqrt_err_asif": 0,
            "rsqrt_err_divsqrt": 556013448,
        }
        if any(summary.get(k) != v for k, v in expected.items()):
            suite |= 1
    print("STATUS", status, suite)
    return int(bool(status or suite))


if __name__ == "__main__":
    sys.exit(main())
