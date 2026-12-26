"""Static import paths for review. Never import or run an evidence script."""

import ast
from collections import defaultdict, deque
from functools import cache
from pathlib import Path

if __package__:
    from tools import lean_sources
else:
    import lean_sources


def python_modules(path: Path):
    """Yield possible module paths, including imports in conditional branches.

    Consider the script directory and checkout root for absolute names.
    A from-import can name a module in a package or an attribute in a file.
    The caller keeps existing local files only.
    """
    try:
        tree = ast.parse(path.read_bytes(), filename=str(path))
    except SyntaxError as error:
        raise ValueError(f"cannot index imports in {path}: {error}") from error
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                yield 0, alias.name
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                yield node.level, node.module
            for alias in node.names:
                if alias.name != "*":
                    name = f"{node.module}.{alias.name}" if node.module else alias.name
                    yield node.level, name


def candidates(root: Path, path: Path):
    if path.suffix == ".lean":
        for module in lean_sources.imports(root / path):
            package = module.partition(".")[0]
            if package in {"AsIf", "AsIfReal"} and all(
                part.isidentifier() for part in module.split(".")
            ):
                library = Path("real") if package == "AsIfReal" else Path()
                yield library / (module.replace(".", "/") + ".lean")
    elif path.suffix == ".py":
        for level, name in python_modules(root / path):
            if level > len(path.parents):
                continue
            bases = (path.parents[level - 1],) if level else (path.parent, Path())
            for base in bases:
                module = base.joinpath(*name.split("."))
                yield module.with_suffix(".py")
                for package in (module, *module.parents):
                    if package == base:
                        break
                    yield package / "__init__.py"


def import_paths(
    root: Path, changed: Path, cited: set[Path]
) -> dict[Path, tuple[Path, ...]]:
    """One shortest path from a cited source to a changed file or directory.

    Resolve the two Lean libraries and Python imports reachable from the
    register. This is a review aid. A module may be unused and dynamic
    loading, subprocesses and custom search paths can introduce more inputs.
    """
    root = root.resolve()

    @cache
    def local(file):
        path = root / file
        return path.is_file() and path.resolve() == path

    users: dict[Path, list[Path]] = defaultdict(list)
    paths = {}
    todo = deque(sorted(cited))
    visited = set(cited)
    while todo:
        path = todo.popleft()
        if path == changed or changed in path.parents:
            paths[path] = (path,)
        for dep in sorted(set(candidates(root, path))):
            if not local(dep):
                continue
            users[dep].append(path)
            if dep not in visited:
                visited.add(dep)
                todo.append(dep)

    pending = deque(sorted(paths))
    while pending:
        dep = pending.popleft()
        for path in users[dep]:
            if path not in paths:
                paths[path] = (path, *paths[dep])
                pending.append(path)
    return paths
