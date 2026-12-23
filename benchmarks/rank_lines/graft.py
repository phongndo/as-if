"""Put the dispatch of lines.py.in into SciPy's _filters.py.

usage: graft.py IN OUT [end]     with `end`, the new function stands at the end of the module
"""

import sys
from pathlib import Path

LINES = Path(__file__).with_name("lines.py.in").read_text()
CALL = "            _nd_image.rank_filter(input, rank, footprint, output, mode, cval, origins)\n"
OLD = "        else:\n" + CALL
NEW = (
    """\
        elif (footprint.size < _RANK_FILTER_LINES_MIN_WINDOW
              or input.size < _RANK_FILTER_LINES_MIN_INPUT
              or not _rank_filter_lines(input, rank, footprint, output, mode, cval,
                                        origins)):
"""
    + CALL
)
START = "@_ni_docstrings.docfiller\ndef _rank_filter("


def graft(source, lines=LINES, end=False):
    for text in (OLD, START):
        if source.count(text) != 1:
            raise ValueError(f"expected once: {text!r}")
    source = source.replace(OLD, NEW)
    if end:
        return source.rstrip("\n") + "\n\n\n" + lines
    return source.replace(START, f"{lines}\n\n{START}")


if __name__ == "__main__":
    text = graft(Path(sys.argv[1]).read_text(), end="end" in sys.argv[3:])
    Path(sys.argv[2]).write_text(text)
