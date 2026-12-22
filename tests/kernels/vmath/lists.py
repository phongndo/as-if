"""List the inputs closest to a rounding boundary: build/vmath/FUNCTION.pairs.

Each file holds pairs of binary32 words, an input and the scalar core's result.
generate.py fits to them and `check list` tests them. They are not a proof. A
kernel that was right on such a list was still wrong on 29 of 252,645,135 other
words, so the verdict comes from the comparison of all inputs.
"""

import struct
import subprocess
from pathlib import Path

BUILD = Path("build/vmath")
# Function, B, from, to, signs: |x| in [from, to), and the exact result within
# 2^-B half units in the last place of a boundary. The second list of erf covers
# a range where a fit to the first one drifted between the listed words.
LISTS = (
    ("tanhf", 15, "0x1p-13", "9.02", "both"),
    ("softplusf", 15, "0x1p-26", "104", "both"),
    ("cbrtf", 15, "1", "8", "both"),
    ("erff", 15, "0x1p-26", "3.92", "both"),
    ("erff", 11, "0.5", "3.92", "positive"),
    ("geluf", 15, "0x1p-26", "14.6", "both"),
)


def main():
    pairs = {}
    for name, *arguments in LISTS:
        out = subprocess.run(
            [BUILD / "hard", name, *map(str, arguments)],
            check=True,
            capture_output=True,
        ).stdout
        pairs.setdefault(name, {}).update(struct.iter_unpack("<2I", out))
    for name, found in pairs.items():
        data = b"".join(struct.pack("<2I", *p) for p in sorted(found.items()))
        (BUILD / f"{name}.pairs").write_bytes(data)
        print(f"{name}: {len(found)} inputs close to a rounding boundary")


if __name__ == "__main__":
    main()
