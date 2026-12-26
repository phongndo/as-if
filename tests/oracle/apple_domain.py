"""Count quiet results by input range, independently of any device output.

The conventions are those of domain.h. Each batch in apple_direct.m
has 2^24 slots. The high byte of a slot XOR bits 4..11 of its low
part give the high byte of the input. The lower 24 bits are unchanged.
"""

BATCH = 1 << 24
SIGN = 1 << 31
INF = 0x7F800000
ONE = 0x3F800000
TWO = 0x40000000


def before(batch, upper):
    """Number of encodings in this batch strictly below the unsigned bound."""
    high, low = divmod(upper, BATCH)
    full, tail = divmod(low, 4096)
    start = (batch ^ high) << 4
    return high * 65536 + full * 16 + min(16, max(0, tail - start))


def poles(batch):
    """Negative integers and negative infinity, excluding negative zero."""
    # Every finite magnitude from 2^23 on is integral.
    count = before(batch, SIGN + INF + 1) - before(batch, 0xCB000000)
    # Each smaller exponent bin spans half a high byte's range.
    # In each 4096 consecutive words the batch includes a run of 16.
    # Only multiples of spacing within this bin are integers.
    for exponent in range(23):
        spacing = 1 << (23 - exponent)
        high = (127 + exponent) // 2 + 128
        if ((batch ^ high) << 4) % spacing == 0:
            periods = (1 << 23) // max(4096, spacing)
            count += periods * max(1, 16 // spacing)
    return count


def quiet(name, batch):
    def interval(start, stop):
        return before(batch, stop) - before(batch, start)

    def absolute(first):
        return interval(first, INF + 1) + interval(SIGN + first, SIGN + INF + 1)

    # Each input NaN produces one quiet NaN. The other sources are
    # domain errors, including a few functions at infinity or a pole.
    count = interval(INF + 1, SIGN) + interval(SIGN + INF + 1, SIGN * 2)
    if name in ["sinf", "cosf", "tanf", "sinpif", "cospif", "tanpif"]:
        count += absolute(INF)
    elif name in [
        "asinf",
        "acosf",
        "asinpif",
        "acospif",
        "atanhf",
        "erfinvf",
        "lorentz_gammaf",
    ]:
        count += absolute(ONE + 1)
    elif name in [
        "log2f",
        "logf",
        "log10f",
        "y0f",
        "y1f",
        "log1mexpf",
        "invsoftplusf",
        "rsqrtf",
        "k0f",
        "k1f",
        "k0ef",
        "k1ef",
        "e1f",
        "e1ef",
    ]:
        count += interval(SIGN + 1, SIGN + INF + 1)
    elif name in ["normcdfinvf", "cloglogf", "logitf", "erfcinvf"]:
        upper = TWO if name == "erfcinvf" else ONE
        count += interval(SIGN + 1, SIGN + INF + 1) + interval(upper + 1, INF + 1)
    elif name in [
        "log1pf",
        "log2p1f",
        "log10p1f",
        "sqrt1pm1f",
        "rsqrt1pf",
        "log1p_div_xf",
    ]:
        count += interval(SIGN + ONE + 1, SIGN + INF + 1)
    elif name == "acoshf":
        count += interval(0, ONE) + interval(SIGN, SIGN + INF + 1)
    elif name in {"tgammaf", "digammaf"}:
        count += poles(batch)
    elif name == "trigammaf":
        count += interval(SIGN + INF, SIGN + INF + 1)
    elif name == "lambert_w0f":
        # First magnitude strictly greater than 1/e.
        count += interval(0xBEBC5AB2, SIGN + INF + 1)
    return count
