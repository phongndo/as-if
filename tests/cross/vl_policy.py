"""Independent host model of the two e32,m1 policies used in QEMU.

One call per row, including requests that return zero. Keep the raw length
trace separate from the scalar comparison, whose loop uses that length.
"""

import re
from functools import cache

NORM_ROWS = 4096
REQUESTS = 33


@cache
def expected_lengths(cpu):
    """QEMU's two configured e32,m1 choices, independent of the leaf."""
    match = re.fullmatch(
        r"rv64,v=true,vlen=(128|256|512),elen=64,vext_spec=v1\.0,rvv_vl_half_avl=(true|false)",
        cpu,
    )
    if not match:
        raise ValueError(f"unexpected CPU configuration {cpu}")
    capacity = int(match[1]) // 32

    def active(n):
        if n <= capacity:
            return n
        if match[2] == "true" and n < 2 * capacity:
            return (n + 1) // 2
        return capacity

    return bytes(active(row % REQUESTS) for row in range(NORM_ROWS))


def split_lengths(output):
    rows, sep, digits = output.rpartition("hypot_vl ")
    if (
        not sep
        or not rows.endswith("\n")
        or not re.fullmatch(rf"[0-9a-f]{{{2 * NORM_ROWS}}}\n", digits)
    ):
        raise ValueError("missing or malformed norm lengths")
    return rows, bytes.fromhex(digits)


def check_lengths(cpu, lengths):
    want = expected_lengths(cpu)
    if len(lengths) != NORM_ROWS:
        raise ValueError("incomplete norm returns")
    if lengths != want:
        for row, (a, b) in enumerate(zip(lengths, want, strict=True)):
            if a != b:
                raise ValueError(
                    f"{cpu}: norm row {row}, request {row % REQUESTS}, returned {a}, expected {b}"
                )


def observe(cpu, output, truncated=None):
    rows, lengths = split_lengths(output)
    if truncated is None:
        check_lengths(cpu, lengths)
        return rows
    # Require the mask report to miss exactly the planted error.
    clean, _ = split_lengths(truncated)
    if rows != clean or lengths != bytes(
        int(row % REQUESTS != 0) for row in range(NORM_ROWS)
    ):
        raise ValueError("unexpected effect of the length control")
    try:
        check_lengths(cpu, lengths)
    except ValueError as error:
        if "norm row 2, request 2, returned 1, expected 2" not in str(error):
            raise
    else:
        raise ValueError("accepted truncated norm return")
    return rows


def check_matrix(cpus):
    """Name each choice even if a mistaken CPU string would still run."""
    # First entry is also used for every arithmetic mutation.
    if len(cpus) != 6 or len(set(cpus)) != 6:
        raise ValueError("need six distinct RVV configurations")
    answers = [expected_lengths(cpu) for cpu in cpus]
    if [(a[5], a[9], a[17]) for a in answers] != [
        (4, 4, 4),
        (3, 4, 4),
        (5, 8, 8),
        (5, 5, 8),
        (5, 9, 16),
        (5, 9, 9),
    ]:
        raise ValueError("wrong RVV configuration order or policy")
