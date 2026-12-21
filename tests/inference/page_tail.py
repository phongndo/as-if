"""Invoke the runtime-size one-head caller separately for each case."""

import itertools
import re
import subprocess
import sys


def unit_result(n):
    """Check RN32(n * RN32(1/n)) == 1 in integers, including ties."""
    scale = 1 << (23 + (n - 1).bit_length())
    q, rem = divmod(scale, n)
    q += int(2 * rem > n or (2 * rem == n and q % 2))
    # Midpoint below one is 1-2^-25. Above it is 1+2^-24.
    return -scale <= (n * q - scale) * (1 << 25) <= 2 * scale


def run(binary):
    passed = 0
    for page, live in itertools.product(range(1, 33), repeat=2):
        cmd = [binary, str(page), str(live)]
        p = subprocess.run(cmd, check=False, stdout=subprocess.PIPE, text=True)
        m = re.fullmatch(
            rf"block={page} live={live} actual=(\S+) expected=(\S+)\n", p.stdout
        )
        if (
            p.returncode
            or not m
            or not unit_result(live)
            or any(float.fromhex(x) != 1 for x in m.groups())
        ):
            raise SystemExit(f"failed {cmd} status={p.returncode} stdout={p.stdout!r}")
        passed += 1
    if passed != 1024:
        raise SystemExit("incomplete runtime-size matrix")
    print("paged single head pages=1..32 live=1..32 cases=1024 errors=0")


if __name__ == "__main__":
    (path,) = sys.argv[1:]
    run(path)
