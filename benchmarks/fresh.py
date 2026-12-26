"""Stage freshly written copies of shared libraries, one per benchmark seed.

A shared library's cached physical pages stay with its inode and can cause a
repeatable instruction-cache miss in every process. Writing a fresh, fsync'd
copy per seed samples new physical pages without altering any code bytes.
"""

from __future__ import annotations

import ctypes as ct
import importlib.machinery
import importlib.util
import os
import shutil
import subprocess
import tempfile
from collections.abc import Iterable
from pathlib import Path
from types import ModuleType
from typing import Any, Self

from trial import digest


def load_module(name: str, path: Path, *, extension: bool = False) -> ModuleType:
    """Load a private study module, preserving the extension's real init name.

    Several arms provide modules with the same name under different file
    names. Do not populate sys.modules or reuse a prior arm by name.
    """
    source = path.resolve(strict=True)
    loader = (
        importlib.machinery.ExtensionFileLoader(name, str(source))
        if extension
        else None
    )
    spec = importlib.util.spec_from_file_location(name, source, loader=loader)
    if spec is None or spec.loader is None:
        raise ImportError(f"no loader for {name} at {source}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if module.__file__ is None or Path(module.__file__).resolve() != source:
        raise ImportError(f"{name} came from {module.__file__}, expected {source}")
    return module


def up_to_date(paths: Iterable[Path | str]) -> list[Path | str]:
    """Have make link the libraries again if a source or an object is newer.

    Two sessions once timed a library that was linked before the pass had changed. Their
    record named the hashes of the new objects, which the library did not hold.
    """
    targets = list(paths)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("MAKE", "MFLAGS"))}
    subprocess.run(["make", "--silent", *map(str, targets)], check=True, env=env)
    return targets


class FreshLibraries:
    """Context manager holding one freshly written copy of each library per seed."""

    def __init__(
        self,
        paths: Iterable[Path | str],
        seeds: Iterable[Any],
        *,
        directory: Path | str | None = None,
    ) -> None:
        sources = [Path(p) for p in paths]
        seed_list = list(seeds)
        if not sources or not seed_list:
            raise ValueError("fresh_libraries requires at least one library and seed")
        if len(set(seed_list)) != len(seed_list):
            raise ValueError("duplicate seed in fresh_libraries")
        stems: dict[str, Path] = {}
        for src in sources:
            if not src.is_file():
                raise ValueError(f"missing library: {src}")
            if src.stem in stems:
                raise ValueError(f"duplicate library stem: {src.stem}")
            stems[src.stem] = src

        if directory is None:
            build = Path("build")
            build.mkdir(exist_ok=True)
            self.directory = Path(tempfile.mkdtemp(prefix="fresh-", dir=build))
            self._owned = True
        else:
            self.directory = Path(directory)
            if self.directory.exists():
                shutil.rmtree(self.directory)
            self.directory.mkdir(parents=True)
            self._owned = False

        self._by_stem: dict[tuple[str, Any], Path] = {}
        self.paths: list[Path] = []
        self.digests: dict[str, str] = {}
        try:
            for src in sources:
                raw = src.read_bytes()
                want = digest(raw)
                self.digests[src.stem] = want
                suffix = src.suffix or ".so"
                for seed in seed_list:
                    copy = self.directory / f"{src.stem}-s{seed}{suffix}"
                    with copy.open("xb") as handle:
                        handle.write(raw)
                        handle.flush()
                        os.fsync(handle.fileno())
                    if digest(copy.read_bytes()) != want:
                        raise ValueError(f"corrupted library copy: {copy}")
                    self._by_stem[src.stem, seed] = copy
                    self.paths.append(copy)
        except BaseException:
            self.cleanup()
            raise

    def path(self, source: Path | str, seed: Any) -> Path:
        stem = source.stem if isinstance(source, Path) else Path(source).stem
        return self._by_stem[stem, seed]

    def load(self, source: Path | str, seed: Any) -> ct.CDLL:
        return ct.CDLL(str(self.path(source, seed).resolve()))

    def cleanup(self) -> None:
        if self._owned and self.directory.exists():
            shutil.rmtree(self.directory, ignore_errors=True)

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.cleanup()


def fresh_libraries(
    paths: Iterable[Path | str],
    seeds: Iterable[Any],
    *,
    directory: Path | str | None = None,
) -> FreshLibraries:
    """Create a FreshLibraries staging set with one fsync'd copy per seed."""
    return FreshLibraries(paths, seeds, directory=directory)
