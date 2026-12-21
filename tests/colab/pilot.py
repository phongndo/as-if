"""Private synthetic experiments. Keep successful output if a peer test fails."""

import subprocess
import sys
import time
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from tests.inference.qwen import t4
else:
    import t4

PROBES = "3d884d0b38ad079a9a7a80066c833ce7360c0a97139920bd25d83a72df1c5cb6"


def sparse(dest):
    data = (dest / "asif-cubic-probes.bin").read_bytes()
    if t4.digest(data) != PROBES or len(data) != 196560:
        raise ValueError("probe transfer")
    print("input", PROBES)
    Path("probes.bin").write_bytes(data)
    args = [*t4.COMPILER, "sparse.cu", "-lcublas", "-o", "sparse"]
    print("compile", *args)
    subprocess.run(args, check=True, timeout=60)
    print("host_binary", t4.digest(Path("sparse").read_bytes()))
    job = subprocess.run(["./sparse"], check=False, timeout=55)
    if Path("scores.bin").is_file():
        t4.export(dest, "scores", Path("scores.bin").read_bytes())
    job.check_returncode()


def cubic(dest):
    t4.build(dest, "cubic.cu", "cubic")
    job = subprocess.run(["./cubic"], check=False, timeout=90)
    if Path("cubic.csv").is_file():
        t4.export(dest, "cubic-times", Path("cubic.csv").read_bytes())
    job.check_returncode()


def main():
    print("python", sys.version)
    t4.identify()
    failed = []
    for experiment in (sparse, cubic):
        start = time.perf_counter()
        try:
            experiment(Path(sys.argv[1]))
        except (RuntimeError, ValueError, OSError, subprocess.SubprocessError) as exc:
            print("failed", experiment.__name__, type(exc).__name__, str(exc))
            failed.append(experiment.__name__)
        print("elapsed", experiment.__name__, time.perf_counter() - start)
    if failed:
        raise RuntimeError(failed)


if __name__ == "__main__":
    main()
