"""Portable independent controls on the exponential degree certificates."""

import hashlib
import re
import struct
import subprocess
from pathlib import Path
from unittest.mock import patch

import design as d

SITES = d.HERE / "sites.txt"
SITE_HASH = "1f43d32a58b6ca7ae425e1faf747125cd3cf1f6b6a1f2c284d6faae96143b110"
DATA_HASH = "022ad83f58c8c2d150f148ff9b8672f40179134d6007b95faf872ca195c6c029"


def reject(action, why):
    try:
        action()
    except ValueError as err:
        if not str(err).startswith(why):
            raise
    else:
        raise RuntimeError(f"accepted mutant {why}")


def compare(words, data):
    for k in range(1, 6):
        n = 1 << k
        table = data.split(f"as_if_expf_t{n}[")[1].split("};")[0]
        actual = [float.fromhex(x) for x in re.findall(r"0x[0-9a-f.p+-]+", table)]
        if actual != words[:: 32 // n]:
            raise ValueError(f"MPFR disagreement in N={n} table")


def cross(groups, data):
    # Independently re-evaluate every expected word and every table entry
    # via MPFR. design.py used rational Taylor enclosures and integer roots.
    points = sorted({(u, v) for rows in groups.values() for u, v, _ in rows})
    for u, v in points:
        raw = subprocess.check_output(["build/expf-oracle", f"{u:x}", f"{u + 1:x}"])
        if raw != struct.pack("=I", v):
            raise ValueError(f"MPFR disagreement at {u:08x}")
    values = subprocess.check_output(["build/expf-table"], text=True)
    words = [float.fromhex(x) for x in values.strip().rstrip(",").split(",")]
    if len(words) != 32:
        raise ValueError("incomplete MPFR table")
    compare(words, data)
    words[1] = words[0]
    reject(lambda: compare(words, data), "MPFR disagreement in N=32")
    print(f"MPFR confirmed {len(points)} distinct exponential witnesses and all scales")


def controls(groups):
    rows = groups[3, "exclude"]
    u, v, h = rows[0]
    reject(lambda: d.cell(u, v + 1), "wrong exp")

    def check(w):
        return d.obstruction(3, w, "fused")

    reject(lambda: check(rows[1:]), "wrong rank")
    reject(lambda: check([(u, v, -h)] + rows[1:]), "nonpositive weight")
    w = d.weights
    intact = []

    def damage(*args):
        values = w(*args)
        intact.extend(values)
        values[0] += 1
        return values

    with patch.object(d, "weights", damage):
        reject(lambda: check(rows), "polynomial moment")
    # Keep the signs positive while destroying a table moment. Testing
    # only the positional moments of the polynomial would miss this.
    original = d.constraints

    def moved(*args):
        a = list(original(*args))
        h, r, j, e = a[0]
        a[0] = h, r, j, e + 1
        return a

    with (
        patch.object(d, "constraints", moved),
        patch.object(d, "weights", return_value=intact),
    ):
        reject(lambda: check(rows), "reciprocal scale moment")
    reject(lambda: d.envelope(3, groups[3, "node"][:-1], "fused"), "wrong rank")
    print(
        "Rejected changed target, sign, weight, scale and incomplete exponential systems"
    )


def main():
    groups = d.sites(SITES)
    source = d.render(groups)
    if (
        d.OUTPUT.read_bytes() != source
        or hashlib.sha256(source).hexdigest() != DATA_HASH
    ):
        raise ValueError("generated coefficients changed")
    if hashlib.sha256(Path(SITES).read_bytes()).hexdigest() != SITE_HASH:
        raise ValueError("degree witnesses changed")
    print(f"Exponential degree certificates 10 8 7 6 6 5 data={DATA_HASH}")
    cross(groups, source.decode())
    controls(groups)


if __name__ == "__main__":
    main()
