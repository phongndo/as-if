"""Instrument the production hint sites, then challenge the observer."""

import subprocess
import tempfile
from pathlib import Path

from state import require

SRC = Path("kernels/x86_64/nv_q8_stream.h")


def main():
    source = SRC.read_text()
    require(source.count("__builtin_prefetch(") == 4, "hint sites")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        d = Path(tmp)
        for compiler in ("clang", "gcc"):
            for old, new in [
                ("", ""),
                ("p + 64,", "p + 63,"),
                ("phase >= 48", "phase > 48"),
                ("last && phase > 48", "last && phase >= 48"),
                ("phase >= 48 || last", "phase >= 48"),
                ("rows >= 12", "rows >= 13"),
                ("8 * stride", "4 * stride"),
                ("0, 3);", "0, 2);"),
            ]:
                text = source
                if old:
                    require(old in source, old)
                    text = text.replace(old, new, 1)
                (d / "observed.h").write_text(
                    text.replace("__builtin_prefetch(", "observe_hint(")
                )
                exe = d / "test"
                subprocess.run(
                    [
                        compiler,
                        "-Wall",
                        "-Wextra",
                        "-Werror",
                        "-std=c11",
                        "-O3",
                        "-fno-fast-math",
                        "-ffp-contract=off",
                        "-fno-lto",
                        "-march=x86-64-v4",
                        "-mavx512vnni",
                        "-mavx512vbmi",
                        "-mf16c",
                        "-Ikernels",
                        "-Ikernels/x86_64",
                        f"-I{d}",
                        "tests/inference/nv_hints.c",
                        "-o",
                        exe,
                    ],
                    check=True,
                )
                p = subprocess.run([exe], capture_output=True, check=False)
                if not old:
                    require(
                        p.returncode == 0
                        and not p.stderr
                        and p.stdout == b"NV Q8 hint addresses 407680 611520 464814\n",
                        (compiler, p.returncode, p.stdout, p.stderr),
                    )
                else:
                    require(
                        p.returncode == 2
                        and p.stderr.startswith(b"wrong hint ")
                        and not p.stdout,
                        (compiler, old, new, p.returncode, p.stdout, p.stderr),
                    )
            print(
                "NV Q8 stream hints",
                compiler,
                "407680 611520 464814 addresses, seven mutations rejected",
            )


if __name__ == "__main__":
    main()
