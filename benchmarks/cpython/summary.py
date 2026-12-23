"""Print the median, the standard deviation and the mean of the numbers on stdin."""

import statistics
import sys


def number(text):
    try:
        return int(text)
    except ValueError:
        return float(text)


data = [number(line) for line in sys.stdin]
for name in "median", "stdev", "mean":
    print(name, repr(getattr(statistics, name)(data)))
