"""Put the functions of scikit-learn's draft pull request 34520 into the release's file.

usage: draft.py RELEASE DRAFT OUT
The draft is from July 2026. The rest of its file is older than the release, so only the
functions that it changes are taken, with the names that they import.
"""

import ast
import sys
from pathlib import Path

FUNCTIONS = (
    *("_dcg_sample_scores", "_tie_averaged_dcg", "dcg_score"),
    *("_ndcg_sample_scores", "ndcg_score"),
)


def function(text, name):
    (node,) = (n for n in ast.parse(text).body if getattr(n, "name", None) == name)
    first = min([node.lineno, *(d.lineno for d in node.decorator_list)])
    return "".join(text.splitlines(keepends=True)[first - 1 : node.end_lineno])


def main():
    release, draft = (Path(p).read_text() for p in sys.argv[1:3])
    out = release
    for name in FUNCTIONS:
        old = function(release, name)
        if out.count(old) != 1:
            raise SystemExit(f"{name} is not in the release once")
        out = out.replace(old, function(draft, name))
    (names,) = (
        n
        for n in ast.parse(draft).body
        if isinstance(n, ast.ImportFrom) and n.module == "sklearn.utils._array_api"
    )
    start = "\nimport numpy as np\n"  # in a docstring it is indented
    if out.count(start) != 1:
        raise SystemExit("the imports of the release changed")
    Path(sys.argv[3]).write_text(
        out.replace(start, f"\nimport math{start}{ast.unparse(names)}\n")
    )


if __name__ == "__main__":
    main()
