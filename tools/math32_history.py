"""Recover the exact input files of the pre-fix cube-root experiments.

A live build must use the checked-out header. Only the readers of the
earlier experiments and the negative control need the previous bytes.
"""

import hashlib
from pathlib import Path

SCALAR = Path("kernels/x86_64/math_core_cr.h")
METAL = Path("kernels/metal/asif_math_core_cr.metal")
ORIGINAL = {
    SCALAR: (
        "uint32_t",
        "3cae6cd2cd9eea84ef326b9473d1c1bae73915e61ea10dea990ec54ad7515544",
    ),
    METAL: ("uint", "e6d2b0c9a3ac315bee6a7706c071c18fe32ed075696e3a612dccbd64a17ac9ac"),
}


def before_shift(path, data):
    path = Path(path)
    if path not in ORIGINAL:
        return data
    word, expected = ORIGINAL[path]
    new = (
        "    /* q can be below 50. Convert before the shift for arithmetic modulo 2^32. */\n"
        f"    {word} out_u = asif_mc_f2u(yf) + (({word})(q - 50) << 23);"
    ).encode()
    old = f"    {word} out_u = asif_mc_f2u(yf) + ({word})((q - 50) << 23);".encode()
    if data.count(new) != 1:
        raise ValueError(f"expected one unsigned cube-root shift in {path}")
    historical = data.replace(new, old)
    if hashlib.sha256(historical).hexdigest() != expected:
        raise ValueError(f"cannot reconstruct the pre-fix header {path}")
    return historical


def old_scalar(sources):
    """Reconstruct just the input header. Keep live object hashes intact."""
    data = SCALAR.read_bytes()
    if sources[str(SCALAR)] != hashlib.sha256(data).hexdigest():
        raise ValueError("inconsistent live scalar source")
    old = before_shift(SCALAR, data)
    return {**sources, str(SCALAR): hashlib.sha256(old).hexdigest()}
