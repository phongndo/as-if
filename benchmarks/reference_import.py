"""Load the selected checkout's numerical references in a single-threaded driver."""

import sys
from contextlib import contextmanager
from pathlib import Path


@contextmanager
def references(relative, *names):
    """Bound the search-path change and guard against a cached namesake.

    Declare the full local dependency set, including indirect imports. The
    driver retains its imported objects. Remove new short names from the
    module cache to avoid shadowing modules in later benchmark studies.
    """
    folder = Path(__file__).resolve().parents[1] / "tests" / relative
    original = sys.path.copy()
    fresh = {name for name in names if name not in sys.modules}

    def check(name):
        src = getattr(sys.modules.get(name), "__file__", None)
        if not src or Path(src).resolve() != folder / (name + ".py"):
            raise ImportError(f"wrong reference for {name}: {src}")

    for name in set(names) - fresh:
        check(name)
    try:
        sys.path.insert(0, str(folder))
        yield
        for name in names:
            check(name)
    finally:
        sys.path[:] = original
        for name in fresh:
            sys.modules.pop(name, None)
