"""Static import paths for review. Never import or run an evidence script."""

import ast
import os
import re
from collections import defaultdict, deque
from functools import cache
from pathlib import Path

if __package__:
    from tools import leaf_contracts, lean_sources
else:
    import leaf_contracts
    import lean_sources


NATIVE = frozenset(
    [
        ".c",
        ".cc",
        ".cpp",
        ".cxx",
        ".cu",
        ".cuh",
        ".h",
        ".hh",
        ".hpp",
        ".inc",
        ".m",
        ".metal",
        ".mm",
        ".s",
        ".S",
    ]
)
SOURCES = NATIVE | {".py", ".lean"}
INCLUDE = re.compile(
    rb'^[ \t]*(?:#[ \t]*(?:include|import)|\.include)[ \t]*"([a-zA-Z0-9_+./-]+)"',
    re.MULTILINE,
)

# Some drivers prepend a source directory to sys.path or stage scripts
# together. Keep these search roots scoped to that package or script. A
# checkout-wide basename search would couple unrelated modules named record.
SEARCH_PATHS = {
    "benchmarks/folds_arm.py": ("tests/colab",),
    "benchmarks/numpy_accumulate": ("benchmarks",),
    "benchmarks/pandas_windows.py": ("benchmarks/pandas",),
    "benchmarks/scipy_ndimage": ("benchmarks",),
    "benchmarks/timed_code.py": ("tools",),
    "benchmarks/xla_sorts": ("benchmarks",),
    "tests/colab": ("benchmarks",),
    "tests/cross": ("tools", "kernels/tpu"),
    "tests/inference": ("benchmarks",),
    "tests/inference/inkling": ("tools",),
    "tests/isa": ("tools", "tests/cross"),
    "tests/kernels": ("benchmarks", "benchmarks/duckdb", "tools"),
    "tests/machine": ("tools",),
    "tests/morphology_bits.py": ("benchmarks/scipy_ndimage",),
    "tests/ndimage_zoom.py": ("benchmarks",),
    "tests/rank_lines.py": ("benchmarks/rank_lines",),
    "tools/certify_readout.py": ("benchmarks",),
    "tools/check_readout_bindings.py": ("benchmarks",),
    "tools/hlo64.py": ("kernels/tpu",),
}


def is_source(path: Path) -> bool:
    return path.suffix in SOURCES or path == leaf_contracts.TABLE


def source_directory(name):
    return not name.startswith(".") and name != "build"


def includes(root: Path, path: Path, index):
    """Resolve literal includes without invoking a compiler or evaluating macros.

    Prefer the including file's directory. For include search paths and
    staged builds retain every in-tree match of the requested suffix.
    """
    for match in INCLUDE.finditer((root / path).read_bytes()):
        name = Path(match[1].decode("ascii"))
        if name.is_absolute() or name.suffix not in NATIVE:
            continue
        local = Path(os.path.normpath(path.parent / name))
        if ".." in local.parts:
            continue
        if (root / local).is_file():
            yield local
        elif ".." not in name.parts:
            for candidate in index.get(name.name, ()):
                if candidate.parts[-len(name.parts) :] == name.parts:
                    yield candidate


def native_index(root: Path):
    files = defaultdict(list)
    for folder, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if source_directory(d)]
        for filename in names:
            if Path(filename).suffix in NATIVE:
                files[filename].append((Path(folder) / filename).relative_to(root))
    return files


def python_modules(path: Path):
    """Yield possible module paths, including imports in conditional branches.

    Consider the script directory, checkout root and reviewed search
    paths for absolute names. Relative names stay within their package.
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
    if path == leaf_contracts.TABLE:
        for contract in leaf_contracts.read(root).values():
            yield contract.source
            yield contract.proof
    elif path.suffix == ".lean":
        for module in lean_sources.imports(root / path):
            package = module.partition(".")[0]
            if package in {"AsIf", "AsIfReal"} and all(
                part.isidentifier() for part in module.split(".")
            ):
                library = Path("real") if package == "AsIfReal" else Path()
                yield library / (module.replace(".", "/") + ".lean")
    elif path.suffix == ".py":
        extra = SEARCH_PATHS.get(str(path), SEARCH_PATHS.get(str(path.parent), ()))
        absolute = (path.parent, Path(), *map(Path, extra))
        for level, name in python_modules(root / path):
            if level > len(path.parents):
                continue
            bases = (path.parents[level - 1],) if level else absolute
            for base in bases:
                module = base.joinpath(*name.split("."))
                yield module.with_suffix(".py")
                for package in (module, *module.parents):
                    if package == base:
                        break
                    yield package / "__init__.py"


def graph(root: Path, cited: set[Path]) -> dict[Path, tuple[Path, ...]]:
    """Read each reachable source once for both the inventory and impact report.

    This is a static approximation. Conditional code may be unused and
    generated sources or custom loaders can add other inputs.
    """
    root = root.resolve()

    @cache
    def local(file):
        if not all(source_directory(d) for d in file.parent.parts):
            return False
        path = root / file
        return path.is_file() and path.resolve() == path

    @cache
    def index():
        return native_index(root)

    edges = {}
    todo = deque(sorted(cited))
    visited = set(cited)
    while todo:
        path = todo.popleft()
        dependencies = (
            includes(root, path, index())
            if path.suffix in NATIVE
            else candidates(root, path)
        )
        edges[path] = tuple(dep for dep in sorted(set(dependencies)) if local(dep))
        for dep in edges[path]:
            if dep not in visited:
                visited.add(dep)
                todo.append(dep)
    return edges


def reachable(edges, files) -> list[Path]:
    """The direct files and all their dependencies, including cycles only once."""
    seen = set(files)
    todo = list(seen)
    while todo:
        for dep in edges.get(todo.pop(), ()):
            if dep not in seen:
                seen.add(dep)
                todo.append(dep)
    return sorted(seen)


def import_paths(
    root: Path, changed: Path, cited: set[Path]
) -> dict[Path, tuple[Path, ...]]:
    """One shortest path from a cited source to a changed file or directory."""
    users: dict[Path, list[Path]] = defaultdict(list)
    paths = {}
    for path, dependencies in graph(root, cited).items():
        if path == changed or changed in path.parents:
            paths[path] = (path,)
        for dep in dependencies:
            users[dep].append(path)

    pending = deque(sorted(paths))
    while pending:
        dep = pending.popleft()
        for path in users[dep]:
            if path not in paths:
                paths[path] = (path, *paths[dep])
                pending.append(path)
    return paths
