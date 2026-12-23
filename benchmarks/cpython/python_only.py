"""Exact mean and stdev without new C code: the strongest alternative we know.

math.fsum rounds an exact sum once. Adding its result with the other sign and
calling it again gives the rest, until nothing is left. A square is the sum of its
rounded value and the error that math.fma returns.

It is a baseline and not a proposal. It takes finite floats only, and squares must
neither overflow nor lose bits below 2**-1074.
"""

from fractions import Fraction
from itertools import chain
from math import fsum
from operator import mul

try:
    from math import fma  # ty: ignore[missing-module-member]
except ImportError:  # Python 3.12, where the tests of the reader import the driver

    def fma(x, y, z):
        raise NotImplementedError("math.fma needs Python 3.13")


def exact(*parts):
    rest = []
    while x := fsum(chain(*parts, rest)):
        rest.append(-x)
    return -sum(map(Fraction, rest), Fraction())


def mean(data):
    return float(exact(data) / len(data))


def stdev(data, root):
    """root is statistics._float_sqrt_of_frac."""
    n = len(data)
    high = list(map(mul, data, data))
    low = map(fma, data, data, [-x for x in high])
    sx, sxx = exact(data), exact(high, list(low))
    v = (n * sxx - sx * sx) / (n * (n - 1))
    return root(v.numerator, v.denominator)
