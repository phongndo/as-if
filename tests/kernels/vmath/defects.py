"""Plant one defect at a time in the vector kernels. The check must find each.

    python3 -B tests/kernels/vmath/defects.py avx2 avx512          # by the lists
    python3 -B tests/kernels/vmath/defects.py avx2 avx512 --all 32  # by all words

Run from the repository root after `make build/vmath/lists`.
"""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

KERNELS = Path("kernels/x86_64")
HERE = Path("tests/kernels/vmath")
LEVEL = {"avx2": "x86-64-v3", "avx512": "x86-64-v4"}


def bump(table, row, change):
    """Change one number of a generated table by about 2^-40 of its value."""

    def edit(text):
        at = text.index(f" {table}[")
        found = list(
            re.finditer(r"0x[0-9a-f.]+(p[-+]\d+)?", text[text.index("= {", at) :])
        )
        old = found[row]
        start = text.index("= {", at) + old.start()
        return text[:start] + change(old[0]) + text[start + len(old[0]) :]

    return edit


def double(x):
    changed = float.fromhex(x) * (1 + 2.0**-40)
    return float(changed).hex()


def low_word(x):  # the low half of a double, by 2^12 units in the last place
    return f"0x{int(x, 16) ^ 0x1000:08x}"


def replace(old, new):
    def edit(text):
        if text.count(old) != 1:
            raise ValueError(f"expected one {old!r}")
        return text.replace(old, new)

    return edit


GELU_TIE = "#define VM_GELU_TIE 0x1.0000000000000p-172"

# Instruction set, function, file, description, edit.
DEFECTS = (
    # The first two are defects that this code once had.
    ("avx512", "tanhf", "h", "work on x, not |x|",
     replace("__m512 a = _mm512_min_ps(_mm512_set1_ps(20), _mm512_abs_ps(x));",
             "__m512 a = _mm512_min_ps(_mm512_set1_ps(20), x);")),
    ("avx2", "cbrtf", "h", "4/9 for 5/9",
     replace("0x1.1c71c71c71c72p-1", "0x1.c71c71c71c71cp-2")),
    ("avx512", "cbrtf", "h", "4/9 for 5/9",
     replace("0x1.1c71c71c71c72p-1", "0x1.c71c71c71c71cp-2")),
    ("avx512", "geluf", "inc", "no tie constant",
     replace(GELU_TIE, "#define VM_GELU_TIE 0.0")),
    ("avx2", "geluf", "inc", "no tie constant",
     replace(GELU_TIE, "#define VM_GELU_TIE 0.0")),
    ("avx2", "softplusf", "h", "NaN bits lost",
     replace("_mm256_max_ps(_mm256_setzero_ps(), x)", "_mm256_max_ps(x, _mm256_setzero_ps())")),
    # A lane that takes the table entry of another one.
    ("avx2", "cbrtf", "h", "lanes left in the wrong order",
     replace("_mm256_castps_pd(p), 0xd8)", "_mm256_castps_pd(p), 0xe4)")),
    ("avx512", "tanhf", "h", "one cell for two lanes",
     replace("_mm512_castpd_si512(cell), _mm512_load_pd(t));",
             "_mm512_castpd_si512(_mm512_movedup_pd(cell)), _mm512_load_pd(t));")),
    # One table entry changed by 2^-40 of its value.
    ("avx512", "tanhf", "inc", "tanh_poly", bump("vm16_tanh_poly", 0, double)),
    ("avx512", "softplusf", "inc", "softplus_poly", bump("vm16_softplus_poly", 0, double)),
    ("avx512", "erff", "inc", "erf_poly", bump("vm16_erf_poly", 16, double)),
    ("avx512", "geluf", "inc", "gelu_poly", bump("vm16_gelu_poly", 0, double)),
    ("avx2", "tanhf", "inc", "tanh_poly", bump("vm8_tanh_poly", 0, double)),
    ("avx2", "softplusf", "inc", "softplus_poly", bump("vm8_softplus_poly", 0, double)),
    ("avx2", "erff", "inc", "erf_poly", bump("vm8_erf_poly", 0, low_word)),
    ("avx2", "geluf", "inc", "gelu_poly", bump("vm8_gelu_poly", 3, low_word)),
)  # fmt: skip


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("isa", nargs="+", choices=sorted(LEVEL))
    parser.add_argument("--all", type=int, metavar="THREADS")
    a = parser.parse_args()
    lists = Path("build/vmath").resolve()
    planted = 0
    for isa, function, end, label, edit in DEFECTS:
        if isa not in a.isa:
            continue
        with tempfile.TemporaryDirectory(dir="build") as tmp:
            tree = Path(tmp)
            for path in (*KERNELS.glob("vmath_*"), *HERE.glob("*.[ch]"),
                         Path("tests/sweep_threads.h"), Path("tests/oracle/functions.inc")):  # fmt: skip
                (tree / path).parent.mkdir(parents=True, exist_ok=True)
                (tree / path).write_bytes(path.read_bytes())
            target = tree / KERNELS / f"vmath_{isa}.{end}"
            target.write_text(edit(target.read_text()))
            subprocess.run(
                ["clang", "-std=c11", "-O2", "-ffp-contract=off", f"-march={LEVEL[isa]}",
                 "-pthread", tree / HERE / "check.c", "build/oracle-candidate.o", "-lm",
                 "-o", tree / "check"], check=True,
            )  # fmt: skip
            how = ["all", str(a.all)] if a.all else ["list", lists]
            run = subprocess.run(
                [tree / "check", *how, function],
                capture_output=True,
                text=True,
                check=False,
            )
        found = re.search(r"wrong=([1-9]\d*)$", run.stdout.strip())
        if run.returncode != 1 or not found:
            raise SystemExit(
                f"missed: {function} {isa}, {label}: {run.stdout}{run.stderr}"
            )
        print(f"found: {function} {isa}, {label}: {found[1]} words wrong")
        planted += 1
    if not planted:
        raise SystemExit("no defect was planted")


if __name__ == "__main__":
    main()
