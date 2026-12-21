"""Inject reachable arithmetic errors into the C kernel in an isolated build."""

import subprocess
import tempfile
from pathlib import Path

from ordered_sum import packet
from square_mean import verify

# Every substitution must apply once. A compiler failure, a crash or a
# short write does not count as detecting the error in a numerical trace.
FAULTS = (
    ("uint64_t d = n - 1;", "uint64_t d = n;"),
    ("d * (UINT64_C(16777216) + d)", "d * UINT64_C(16777216)"),
    ("n >= 32", "n >= 31"),
    ("n <= (1u << 26)", "n <= (1u << 26) + 1"),
    ("(double)(x[i] * y[i])", "(double)x[i] * (double)y[i]"),
    ("return (double)x[i] * (double)y[i];", "return (double)(x[i] * y[i]);"),
    ("fma(-c, r.norm, r.sum)", "(r.sum - c * r.norm)"),
    ("fma(c, r.norm, r.sum)", "(r.sum + c * r.norm)"),
    ("lo != hi || lo == 0", "lo != hi"),
    ("x, y, i + j);", "x, y, i + (j & 30));"),
    (
        "double t = as_if_signed_term(op, x, y, i);",
        "double t = as_if_signed_term(op, x, y, 0);",
    ),
    ("m[j] += fabsf((float)t);", "m[j] += isnan(t) ? 0 : fabsf((float)t);"),
    ("s[j] += s[k + j];", "s[j] += s[k + (k - 1 - j)];"),
    ("m[j] += m[k + j];", "m[j] += m[k + (k - 1 - j)];"),
    ("w[j] += fabs(t);", "w[j] += fabsf((float)t);"),
    (
        "return (float)as_if_signed_serial(op, x, y, n);",
        "return (float)as_if_signed_tree(op, x, y, n).sum;",
    ),
    ("r.norm >= 0x1p-126", "r.norm >= 0"),
)


def main():
    source = Path("kernels/ordered_sum.h").read_text()
    data, expected, nan32, nan64, _, _ = packet("portable", 3)
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        exe = Path(tmp) / "probe"

        def probe(text):
            (Path(tmp) / "ordered_sum.h").write_text(text)
            subprocess.run(
                [
                    "clang",
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-fno-fast-math",
                    "-ffp-contract=off",
                    "-DAS_IF_SIGNED_FMA=3",
                    "-fno-math-errno",
                    "-fno-lto",
                    "-I" + tmp,
                    "-Ikernels",
                    "tests/kernels/ordered_sum.c",
                    "-lm",
                    "-o",
                    exe,
                ],
                check=True,
            )
            result = subprocess.check_output([exe], input=data, timeout=45)
            if (
                len(result) != len(expected)
                or not result.startswith(b"portable\n")
                or result[-4:] != expected[-4:]
            ):
                raise RuntimeError("invalid probe frame")
            return result

        verify(probe(source), expected, nan32, nan64)
        for old, new in FAULTS:
            if source.count(old) != 1:
                raise RuntimeError(("stale fault injection", old))
            out = probe(source.replace(old, new))
            try:
                verify(out, expected, nan32, nan64)
            except ValueError:
                continue
            raise ValueError(("kernel mutation survived", old, new))
    print("Ordered sums detected all injected C arithmetic, traversal and guard faults")


if __name__ == "__main__":
    main()
