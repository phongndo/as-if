#!/usr/bin/env bash
# Build DuckDB 1.5.5 once per target, then link one library per arm. Only the unit that holds the
# array functions differs. The flags are DuckDB's own, for plain x86-64 (v1) and with
# -march=x86-64-v3 (v3). A tree that build.sh made is reused. Needs cmake and ninja:
#   nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/duckdb/build-array.sh SRC
# SRC is $(nix build --no-link --print-out-paths --inputs-from . nixpkgs#duckdb.src).
# TREES and OUT override where the trees are (build/duckdb) and where the arms go (build/duckdb-array).
set -euo pipefail
src=$(realpath "$1") here=$(realpath "$(dirname "$0")")
trees=${TREES:-$PWD/build/duckdb} to=${OUT:-$PWD/build/duckdb-array}
grep -q 'refs/tags\|DUCKDB' "$src/CMakeLists.txt"
unset NIX_ENFORCE_NO_NATIVE
export CC=clang CXX=clang++
for target in v1 v3; do
flags=""; [ $target = v1 ] || flags="-march=x86-64-v3"
if [ ! -f "$trees/$target/tree/src/libduckdb.so" ]; then
cmake -S "$src" -B "$trees/$target/tree" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_FLAGS="$flags" -DCMAKE_CXX_FLAGS="$flags" -DCMAKE_EXPORT_COMPILE_COMMANDS=ON \
    -DBUILD_UNITTESTS=OFF -DBUILD_SHELL=OFF -DENABLE_SANITIZER=OFF -DENABLE_UBSAN=OFF \
    -DOVERRIDE_GIT_DESCRIBE=v1.5.5-0-gd8cdaa33fd -DBUILD_EXTENSIONS=core_functions \
    -DSKIP_EXTENSIONS=parquet >/dev/null
ninja -C "$trees/$target/tree" -j2 src/libduckdb.so | tail -1
fi
mkdir -p "$to/$target"
python3 -B "$here/array_arms.py" "$src" "$trees/$target/tree" "$to/$target"
done
