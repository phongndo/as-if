"""Rebuild standalone CUDA source from tracked inputs and try stale copies."""

from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

GENERATOR = Path("tools/gen_cuda_math_sci.py").resolve()
HEADERS = Path("kernels/x86_64")
OUTPUT = Path("kernels/cuda/asif_math_sci_cuda.cu")


def check(root):
    target = root / OUTPUT
    expected = OUTPUT.read_bytes()
    target.parent.mkdir(parents=True)
    (root / HEADERS).mkdir(parents=True)
    for name in ("math_core_cr.h", "rsqrt_cr.h", "scale_down.h"):
        path = HEADERS / name
        (root / path).write_bytes(path.read_bytes())

    def generate(*args):
        return run(
            [executable, "-BO", GENERATOR, *args],
            cwd=root,
            check=False,
            capture_output=True,
            text=True,
            timeout=20,
        )

    report = generate()
    report.check_returncode()
    if target.read_bytes() != expected:
        raise ValueError("standalone CUDA source differs after clean generation")
    if report.stdout != f"Generated {OUTPUT} ({len(expected)} bytes)\n":
        raise ValueError(("incorrect output byte count", report.stdout))
    generate("--check").check_returncode()

    def stale():
        before = target.read_bytes()
        failure = generate("--check")
        if (
            failure.returncode != 1
            or failure.stderr.strip()
            != "refresh with python3 tools/gen_cuda_math_sci.py"
            or target.read_bytes() != before
        ):
            raise ValueError(
                ("stale source accepted, overwritten or wrong failure", failure)
            )

    for broken in (expected.replace(b"\n", b"\r\n", 1), expected[:-1]):
        target.write_bytes(broken)
        stale()
    target.write_bytes(expected)
    for name, old, new in (
        ("rsqrt_cr.h", b"/*", b"/* stale contract "),
        ("math_core_cr.h", b"as_if_exp2f_cr(", b"as_if_exp2f_changed("),
        ("scale_down.h", b"if (k > 24)", b"if (k > 23)"),
    ):
        path = root / HEADERS / name
        original = path.read_bytes()
        if old not in original:
            raise ValueError(("injection site disappeared", name))
        path.write_bytes(original.replace(old, new, 1))
        stale()
        path.write_bytes(original)
    generate("--check").check_returncode()


if __name__ == "__main__":
    with TemporaryDirectory(dir="build") as directory:
        check(Path(directory).resolve())
    print(
        "CUDA science source rebuilt from three headers and rejected byte and dependency drift"
    )
