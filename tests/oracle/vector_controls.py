"""Adversarial checks of the AVX-512 sweep driver on three chunks.

All faults are confined to a temporary build. Each case selects one fault,
and must produce the exact diagnostic, comparison count and exit status.
"""

import os
import subprocess

from sweep_record import ORACLE, SCALAR
from vector_record import BUILD, SWEEP

ARGS = ("2", "exp2f")
ROW = "exp2f avx512 all threads=2 lanes=16 inputs=196608 wrong="
# Scalar word, vector word, and whether they should compare equal.
PAIRS = {
    "quiet": (0x7FC00001, 0xFFC00002, True),
    "same-signaling": (0x7F800001, 0x7F800001, False),
    "signaling-scalar": (0xFF800001, 0x7FC00002, False),
    "signaling-vector": (0x7FC00001, 0x7F800002, False),
    "infinity": (0x7FC00001, 0x7F800000, False),
    "zero": (0x80000000, 0x00000000, False),
}


def plant(text):
    # Build the large header only once. Switch one fault on per process.
    words = "\n".join(
        f'if (PLANT("{label}")) {{ want = {a:#x}u; got[k] = {b:#x}u; }}'
        for label, (a, b, _) in PAIRS.items()
    )
    edits = (
        ("Chunks = 1 << 16", "Chunks = 3"),
        ("Domain = UINT64_C(1) << 32", "Domain = 196608"),
        (
            "chunk += threads) {",
            'chunk += threads) { if (chunk == 2 && PLANT("worker")) break;',
        ),
        ("(uint32_t)(i + k)", '(uint32_t)((i == Lanes && PLANT("batch") ? 0 : i) + k)'),
        (
            "k < Lanes; k++) {",
            'k < Lanes; k++) { if (!i && k == Lanes - 1 && PLANT("lane")) continue;',
        ),
        (
            "memcpy(&want, &x, 4);",
            "memcpy(&want, &x, 4); if (!in[k]) {\n" + words + "\n}",
        ),
    )
    for old, new in edits:
        if text.count(old) != 1:
            raise ValueError(f"expected one occurrence of {old!r}")
        text = text.replace(old, new)
    return '#define PLANT(s) (strcmp(getenv("AS_IF_VECTOR_TEST"), s) == 0)\n' + text


def cases():
    yield "clean", ARGS, 0, ROW + "0\n", ""
    yield "selector", ("2", "absent"), 2, "", "Unknown function absent\n"
    yield "extra", (*ARGS, "extra"), 2, "", ""
    yield "threads", ("2x", "exp2f"), 2, "", ""
    for label, why in (
        ("lane", "worker 0 expected word 15, got 16"),
        ("batch", "worker 0 expected word 16, got 0"),
        ("worker", "compared 131072 of 196608"),
    ):
        yield label, ARGS, 1, "", f"Incomplete sweep (exp2f {why})\n"
    for label, (want, got, equal) in PAIRS.items():
        detail = f"exp2f x=00000000 vector={got:08x} scalar={want:08x}\n"
        yield (
            label,
            ARGS,
            int(not equal),
            ROW + ("0\n" if equal else "1\n"),
            "" if equal else detail,
        )


def main():
    rejected = 0
    with SWEEP.workspace() as root:
        source = root / ORACLE / "vector_sweep.c"
        source.write_text(plant(source.read_text()))
        subprocess.run(SCALAR, cwd=root, check=True)
        subprocess.run(BUILD, cwd=root, check=True)
        for label, args, status, out, err in cases():
            result = subprocess.run(
                ["./vector-sweep", *args],
                env={**os.environ, "AS_IF_VECTOR_TEST": label},
                cwd=root,
                capture_output=True,
                text=True,
                check=False,
            )
            if (result.returncode, result.stdout, result.stderr) != (status, out, err):
                raise SystemExit(
                    f"{label} expected {(status, out, err)!r}, got {result!r}"
                )
            rejected += status != 0
    print(
        f"AVX-512 sweep controls accepted distinct quiet NaNs and rejected {rejected} faults"
    )


if __name__ == "__main__":
    main()
