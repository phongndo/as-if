"""Challenge the sweep driver with missing and repeated work on a short sample.

Run from the repository root on an AVX2 and AVX-512 host. No archive is read
or written. A crash or a numerical mismatch cannot pass a coverage control.
"""

import subprocess

from record import HERE, SWEEP

from tests.oracle.sweep_record import SCALAR

# Two whole chunks and a tail of five. Worker zero owns the first and last.
STRIDE = 32767
TOTAL = (2**32 + STRIDE - 1) // STRIDE


def mutations(lanes):
    loop = "for (unsigned k = 0; k < used; k++) {"
    yield (
        "miss one lane",
        loop,
        loop + " if (!i && k + 1 == used) continue;",
        f"worker 0 expected index {lanes - 1}, got index {lanes}",
    )
    yield (
        "return a short worker",
        "chunk += threads) {",
        "chunk += threads) { if (chunk == 2) break;",
        f"compared {2**17} of {TOTAL}",
    )
    yield (
        "drop the last real lane",
        loop,
        loop + " if (i + k + 1 == total) continue;",
        f"compared {TOTAL - 1} of {TOTAL}",
    )
    yield (
        "repeat the first batch in place of the second",
        "j * stride",
        "(i == Lanes ? j - Lanes : j) * stride",
        f"index {lanes} expected word {lanes * STRIDE:08x}, got 00000000",
    )


def run(root, driver, failure=None):
    isa = driver.isa
    subprocess.run(driver.build, cwd=root, check=True)
    cmd = [f"./check-{isa}", "sample", str(STRIDE), "2", "tanhf"]
    proc = subprocess.run(cmd, cwd=root, capture_output=True, text=True, check=False)
    if failure:
        want = (1, "", f"Incomplete sweep (tanhf {isa} {failure})\n")
    else:
        want = (0, f"tanhf {isa} inputs={TOTAL} wrong=0\n", "")
    if (proc.returncode, proc.stdout, proc.stderr) != want:
        raise SystemExit(f"expected {want!r}, got {proc!r}")


def main():
    rejected = 0
    with SWEEP.workspace() as root:
        subprocess.run(SCALAR, cwd=root, check=True)
        source = root / HERE / "check.c"
        clean = source.read_text()
        for driver in SWEEP.drivers:
            source.write_text(clean)
            run(root, driver)
            for label, before, after, failure in mutations(driver.lanes):
                if clean.count(before) != 1:
                    raise ValueError(f"{label} needs one occurrence of {before!r}")
                source.write_text(clean.replace(before, after))
                run(root, driver, failure)
                rejected += 1
    print(
        f"Vector math controls rejected {rejected} coverage faults across AVX2 and AVX-512"
    )


if __name__ == "__main__":
    main()
