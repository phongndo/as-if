"""Compile and run only the private positive-domain direct-root pilot."""

import subprocess
import sys
import time
from pathlib import Path

import t4


def main():
    destination = Path(sys.argv[1])
    print("python", sys.version)
    t4.identify()
    start = time.perf_counter()
    t4.build(destination, "direct.cu", "direct")
    print("built", time.perf_counter() - start, flush=True)
    try:
        subprocess.run(["./direct"], check=True, timeout=120)
    finally:
        for name in ("direct-check", "direct-times"):
            path = Path(name + ".csv")
            if path.exists():
                t4.export(destination, name, path.read_bytes())
        print("elapsed", time.perf_counter() - start)


if __name__ == "__main__":
    main()
