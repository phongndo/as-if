"""Compile the unit with DuckDB's array functions once per arm and link each arm.

See build-array.sh. tests/kernels/array_tile.py uses build() for its planted defects.
"""

import json
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = "ub_duckdb_core_functions_array.cpp"
CPP = "extension/core_functions/scalar/array/array_functions.cpp"
INCLUDE = "extension/core_functions/include"
# Arm: compiler, patch and further flags.
ARMS = {
    "stock": ("clang++", None, []),
    "again": ("clang++", None, []),
    "tile": ("clang++", "array_tile.patch", []),
    "lanes": ("clang++", "array_lanes.patch", []),
    "gcc": ("g++", None, ["-w"]),
}


def patched(src, to, patch):
    """The files that the patches touch, in a tree of their own."""
    shutil.rmtree(to, ignore_errors=True)
    for f in (CPP, f"{INCLUDE}/core_functions/array_kernels.hpp"):
        (to / f).parent.mkdir(parents=True, exist_ok=True)
        (to / f).write_bytes((src / f).read_bytes())
    if patch:
        subprocess.run(
            ["patch", "-p1", "--fuzz=0", "-s", "-i", HERE / patch], cwd=to, check=True
        )
    return to


def compile_unit(src, tree, files, compiler, extra, to):
    """The unit's own command, with the files of one arm in front of DuckDB's."""
    (entry,) = [
        e
        for e in json.loads((tree / "compile_commands.json").read_text())
        if e["file"].endswith("/" + UNIT)
    ]
    text = Path(entry["file"]).read_text()
    stock = f"#include <{src / CPP}>"
    if text.count(stock) != 1:
        raise ValueError(f"{UNIT} does not include {src / CPP}")
    unit = files / UNIT
    unit.write_text(text.replace(stock, f'#include "{files / CPP}"'))
    command = shlex.split(entry["command"])
    at = command.index("-o")
    command = command[:at] + command[at + 2 :]
    command[command.index("-c") + 1] = str(unit)
    subprocess.run(
        [compiler, f"-I{files / INCLUDE}", *command[1:], *extra, "-o", to],
        cwd=entry["directory"],
        check=True,
    )


def link(tree, objects, to, last=False):
    """Link libduckdb.so with the unit's object in front of all others or behind them.

    The archive with the extension still holds the stock unit. The linker takes a member
    only for a symbol that is not yet defined, so it leaves that one out.
    """
    lines = subprocess.run(
        ["ninja", "-C", tree, "-t", "commands", "src/libduckdb.so"],
        check=True, capture_output=True, text=True,
    ).stdout.splitlines()  # fmt: skip
    command = shlex.split(lines[-1].removeprefix(": && ").removesuffix(" && :"))
    places = [i for i, a in enumerate(command) if a.endswith(".cpp.o")]
    at = places[-1] + 1 if last else places[0]
    command[at:at] = [str(objects)]
    command[command.index("-o") + 1] = str(to)
    subprocess.run(command, cwd=tree, check=True)


def main():
    src, tree, out = map(Path, sys.argv[1:])
    for arm, (compiler, patch, extra) in ARMS.items():
        files = patched(src, out / "src" / arm, patch)
        compile_unit(src, tree, files, compiler, extra, out / f"array-{arm}.o")
    objects = {arm: (out / f"array-{arm}.o").read_bytes() for arm in ARMS}
    # The path of the source is not part of an object without debug information.
    if objects["stock"] != objects["again"]:
        raise ValueError("the build is not reproducible")
    if len(set(objects.values())) != len(ARMS) - 1:
        raise ValueError("equal arms")
    for arm in ARMS:
        if arm != "again":
            for alt in ("", "-alt"):
                to = out / f"duck-{out.name}-{arm}{alt}.so"
                link(tree, out / f"array-{arm}.o", to, last=bool(alt))
    found = {p.name: p.read_bytes() for p in out.glob("duck-*.so")}
    if len(found) != 8 or len(set(found.values())) != 8:
        raise ValueError("equal libraries")
    print(f"DuckDB {out.name}: 4 arms in 2 link orders")


if __name__ == "__main__":
    main()
