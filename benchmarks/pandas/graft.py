"""Put the functions of shared_corr.pyx into a copy of pandas/_libs/algos.pyx.

usage: python3 graft.py ALGOS.pyx OUT.pyx [end]
They replace nancorr and nancorr_spearman where these stand. With `end` they go behind
the last function, which moves them in the module. Every anchor must occur once.
"""

import re
import sys
from pathlib import Path

FLAGS = (
    "@cython.boundscheck(False)\n@cython.wraparound(False)\n@cython.cdivision(True)\n"
)
RULE = "# " + "-" * 70 + "\n"


def functions():
    text = (Path(__file__).parent / "shared_corr.pyx").read_text()
    text = text[text.index("cdef enum:\n") :]
    return re.sub(r"^(?=cdef (?!enum)|def )", FLAGS, text, flags=re.MULTILINE)


def graft(source, end=False):
    first, last = FLAGS + "def nancorr(", RULE + "\ndef validate_limit("
    for anchor in (first, last):
        if source.count(anchor) != 1:
            raise ValueError(f"{source.count(anchor)} times {anchor!r}")
    head, rest = source.split(first)
    old, tail = rest.split(last)
    if "def nancorr_spearman(" not in old or old.count("\ndef ") != 1:
        raise ValueError("other functions between the anchors")
    new = functions().rstrip() + "\n"
    if end:
        return head + last + tail.rstrip() + "\n\n\n" + new
    return head + new + "\n\n" + last + tail


if __name__ == "__main__":
    source, out = map(Path, sys.argv[1:3])
    out.write_text(graft(source.read_text(), sys.argv[3:] == ["end"]))
