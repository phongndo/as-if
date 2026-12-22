#!/usr/bin/env bash
# Build DuckDB 1.5.5 once per target, then link one library per arm. Only the unit
# that holds the arithmetic operators differs. The flags are DuckDB's own, for plain
# x86-64 (v1) and with -march=x86-64-v3 (v3). Needs cmake and ninja:
#   nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/duckdb/build.sh SRC SLEEF
# SRC is $(nix build --no-link --print-out-paths --inputs-from . nixpkgs#duckdb.src).
# SLEEF is an installed SLEEF 3.9.0.
set -euo pipefail
src=$(realpath "$1") sleef=$(realpath "$2") root=$PWD
[ -f "$root/build/FRem.so" ] && [ -f "$root/build/FRemSleef.so" ]
grep -q 'refs/tags\|DUCKDB' "$src/CMakeLists.txt"
unset NIX_ENFORCE_NO_NATIVE
export CC=clang CXX=clang++
for target in v1 v3; do
out=$PWD/build/duckdb/$target
flags=""; [ $target = v1 ] || flags="-march=x86-64-v3"
mkdir -p "$out"
cmake -S "$src" -B "$out/tree" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_FLAGS="$flags" -DCMAKE_CXX_FLAGS="$flags" -DCMAKE_EXPORT_COMPILE_COMMANDS=ON \
    -DBUILD_UNITTESTS=OFF -DBUILD_SHELL=OFF -DENABLE_SANITIZER=OFF -DENABLE_UBSAN=OFF \
    -DOVERRIDE_GIT_DESCRIBE=v1.5.5-0-gd8cdaa33fd -DBUILD_EXTENSIONS=core_functions \
    -DSKIP_EXTENSIONS=parquet >/dev/null
ninja -C "$out/tree" -j2 src/libduckdb.so | tail -1

python3 - "$out" "$root" "$sleef" <<'EOF'
import json, shlex, subprocess, sys
from pathlib import Path

out, root, sleef = map(Path, sys.argv[1:])
tree = out / "tree"
unit = "ub_duckdb_func_ops_main.cpp"
(entry,) = [e for e in json.loads((tree / "compile_commands.json").read_text())
            if e["file"].endswith("/" + unit)]
command = shlex.split(entry["command"])
at = command.index("-o")
command = command[:at] + command[at + 2 :]
plugin = f"-fpass-plugin={root}/build/"
arms = {
    "stock": ("clang++", []),
    "again": ("clang++", []),
    "pass": ("clang++", [plugin + "FRem.so"]),
    # SLEEF does not set errno, so a compiler may use it only with this flag.
    "sleef": ("clang++", ["-fno-math-errno", plugin + "FRemSleef.so", plugin + "FRem.so"]),
    "gcc": ("g++", ["-w"]),
}
for arm, (compiler, extra) in arms.items():
    subprocess.run([compiler, *command[1:], *extra, "-o", out / f"ops-{arm}.o"],
                   cwd=entry["directory"], check=True)
same = (out / "ops-stock.o").read_bytes()
assert same == (out / "ops-again.o").read_bytes(), "the build is not reproducible"
assert len({(out / f"ops-{a}.o").read_bytes() for a in arms}) == len(arms) - 1, "equal arms"

links = subprocess.run(["ninja", "-C", tree, "-t", "commands", "src/libduckdb.so"],
                       check=True, capture_output=True, text=True).stdout.splitlines()
link = shlex.split(links[-1].removeprefix(": && ").removesuffix(" && :"))
(at,) = [i for i, a in enumerate(link) if a.endswith(unit + ".o")]
rest = link[:at] + link[at + 1 :]
first = min(i for i, a in enumerate(rest) if a.endswith(".cpp.o"))
last = max(i for i, a in enumerate(rest) if a.endswith(".cpp.o")) + 1
to = link.index("-o") + 1
for arm in arms:
    if arm == "again":
        continue
    for alt, place in (("", first), ("-alt", last)):
        c = [*rest[:place], str(out / f"ops-{arm}.o"), *rest[place:], f"{sleef}/lib/libsleef.a"]
        c[c.index("-o") + 1] = str(out / f"duck-{out.name}-{arm}{alt}.so")
        subprocess.run(c, cwd=tree, check=True)
found = {p.name: p.read_bytes() for p in out.glob("duck-*.so")}
assert len(found) == 8 == len(set(found.values())), "equal libraries"
print(f"DuckDB {out.name}: 4 arms in 2 link orders")
EOF
done
