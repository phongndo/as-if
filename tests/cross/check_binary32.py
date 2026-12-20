"""Cross-check the integer word oracle, including nonfinite results."""

import subprocess
import sys

import binary32 as ref
from float_cases import triples


def main():
    cases = list(triples())
    data = "".join(f"{a:x} {b:x} {c:x}\n" for a, b, c in cases)
    output = subprocess.run(
        [sys.argv[1]], input=data, text=True, stdout=subprocess.PIPE, check=True
    )
    errors = 0
    for (a, b, c), line in zip(cases, output.stdout.splitlines(), strict=True):
        words = [int(v, 16) for v in line.split()]
        actual = [
            ref.divide(a, b),
            ref.root(a),
            ref.rsqrt(a),
            ref.add(a, b),
            ref.sub(a, b),
            ref.mul(a, b),
            ref.fma(a, b, c),
        ]
        for i, (x, y) in enumerate(zip(actual, words, strict=True)):
            if not ref.matches(x, y):
                if errors < 10:
                    print(f"op={i} {a:08x} {b:08x} {c:08x} got={x:08x} want={y:08x}")
                errors += 1
    print(f"MPFR triples={len(cases)} mismatches={errors}")
    if errors or len(cases) != 57816:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
