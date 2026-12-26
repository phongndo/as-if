"""Lean source imports for replay planning and locating claims for review.

This scans the project's line-oriented imports. It is a source index.
The artifact verifier checks actual Lake dependencies independently.
"""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def imports(path: Path) -> list[str]:
    text = path.read_text(encoding="utf-8")
    return re.findall(r"^[ \t]*import\s+(\S+)", text, re.MULTILINE)


def discover_modules(root: Path = ROOT, package: str = "AsIf") -> list[str]:
    """Include the package root and every module under its directory."""
    root_file = root / f"{package}.lean"
    asif_dir = root / package
    if not root_file.is_file() or not asif_dir.is_dir():
        raise ValueError(f"missing {package}.lean or {package}/ under {root}")
    modules = [package]
    for path in sorted(asif_dir.rglob("*.lean")):
        rel = path.relative_to(root).with_suffix("")
        modules.append(".".join(rel.parts))
    return sorted(modules)


def read_closures(modules: list[str], root: Path = ROOT) -> dict[str, set[str]]:
    """Plan shards from source. Staging checks the plan against Lake's imports."""
    known = set(modules)
    closures: dict[str, set[str]] = {}

    def visit(module: str) -> set[str]:
        if module not in closures:
            path = root / (module.replace(".", "/") + ".lean")
            closures[module] = {module}
            for name in imports(path):
                if name in known:
                    closures[module] |= visit(name)
        return closures[module]

    for module in modules:
        visit(module)
    return closures
