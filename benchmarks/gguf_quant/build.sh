#!/usr/bin/env bash
# Build llama-quantize of llama.cpp with GCC and with Clang, each with llama.cpp's own release flags: as it is
# (stock), and with each patch beside this file. Every arm is one program with llama.cpp linked in,
# OUT/ARM-COMPILER/llama-quantize. OUT/ARM-COMPILER-second holds the same objects linked in another order.
# trap-gcc ends with code 99 as soon as a function of the patch is called. It shows which runs never call one.
# OUT/built-COMPILER.txt is written last, with the SHA-256 of the sources and of all that was built from them.
# Needs git, cmake, ninja, gcc and clang:
#   nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/gguf_quant/build.sh LLAMA
# LLAMA is a git repository, for example a new one from `git init`. A revision that it lacks is fetched from
# GitHub. OUT is build/gguf-quant. COMPILERS=gcc builds a part. An interrupted build goes on when repeated.
set -euo pipefail
llama=$(realpath "$1") here=$(realpath "$(dirname "$0")") out=$(realpath -m "${OUT:-build/gguf-quant}")
URL=https://github.com/ggml-org/llama.cpp REV=0da96df54dfcda693eaadcdfe65266fa3c016f9d
# SHA-256 over the sorted list of the SHA-256 of every file
SUM=88a6edbdec79e5a39dc2b2c5c06c004d539ff453c52dc424aeaeeaf68958c292
FILE=ggml/src/ggml-quants.c
unset NIX_ENFORCE_NO_NATIVE
mkdir -p "$out"
hash_sources() { (cd "$here" && sha256sum -- build.sh *.patch); }
sources=$(hash_sources)

if [ ! -d "$out/pristine" ]; then
    git -C "$llama" cat-file -e "$REV^{commit}" 2> /dev/null || git -C "$llama" fetch -q --depth 1 $URL $REV
    rm -rf "$out/pristine.part"
    mkdir "$out/pristine.part"
    git -C "$llama" archive $REV | tar x -C "$out/pristine.part"
    mv "$out/pristine.part" "$out/pristine"
fi
# The sources are no git tree, and the repository around them must not lend its revision.
export GIT_DIR=/nonexistent
sum=$(cd "$out/pristine" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)
[ "$sum" = $SUM ] || { echo "$out/pristine: the sources have the checksum $sum, not $SUM" >&2; exit 1; }

# Link the objects of the tree $1 again, each archive with its members in reverse order. Nothing is compiled.
second_order() {
    rm -rf "$1/second"
    ninja -C "$1" -t commands llama-quantize | awk '
        function part(mark, i, all, n) {
            n = split($0, all, " && ")
            for (i = 1; i <= n; i++) if (index(all[i], mark)) return all[i]
        }
        / qc / {
            n = split(part(" qc "), w, " +")
            line = w[1] " qcs second/" w[3]
            for (i = n; i > 3; i--) if (w[i] != "") line = line " " w[i]
            print "mkdir -p \"$(dirname second/" w[3] ")\" && " line
        }
        / -o bin\/llama-quantize / {
            n = split(part(" -o "), w, " +")
            for (i = 1; i <= n; i++) {
                if (w[i] ~ /dependency-file/) continue
                if (w[i] ~ /^[^\/].*\.a$/) w[i] = "second/" w[i]
                printf "%s ", w[i] == "bin/llama-quantize" ? "second/llama-quantize" : w[i]
            }
            print ""
        }' > "$1/second.sh"
    (cd "$1" && bash -e second.sh)
}
code_order() { nm -n "$1" | awk '$2 ~ /^[tT]$/ { print $3 }'; }

arms=(stock)
for p in "$here"/*.patch; do
    arm=$(basename "$p" .patch)
    arms+=("$arm")
    mkdir -p "$out/src/$arm"
    patch -s -o "$out/src/$arm/ggml-quants.c" "$out/pristine/$FILE" "$p"
done
mkdir -p "$out/src/stock"
cp "$out/pristine/$FILE" "$out/src/stock/"
arms+=(trap)
mkdir -p "$out/src/trap"
sed 's/^    lanes_f x\[/    _Exit(99);\n&/' "$out/src/lanes/ggml-quants.c" > "$out/src/trap/ggml-quants.c"
[ "$(grep -c '^    _Exit(99);$' "$out/src/trap/ggml-quants.c")" = 2 ] # both functions
[ -d "$out/llama" ] || cp -r "$out/pristine" "$out/llama"
other=$(diff -rq "$out/pristine" "$out/llama" | grep -v "^Files [^ ]*/$FILE and [^ ]* differ$" || true)
[ -z "$other" ] || { echo "$out/llama is no copy of the sources: $other" >&2; exit 1; }

for cc in ${COMPILERS:-gcc clang}; do
    case $cc in gcc) cxx=g++ ;; clang) cxx=clang++ ;; *) exit 2 ;; esac
    tree=$out/tree-$cc
    rm -f "$out/built-$cc.txt"
    # Of the defaults only these change: static, and none of the parts that llama-quantize does not need.
    [ -f "$tree/build.ninja" ] || CC=$cc CXX=$cxx cmake -S "$out/llama" -B "$tree" -G Ninja -DCMAKE_BUILD_TYPE=Release \
        -DBUILD_SHARED_LIBS=OFF -DLLAMA_CURL=OFF -DLLAMA_OPENSSL=OFF -DLLAMA_BUILD_TESTS=OFF -DLLAMA_BUILD_EXAMPLES=OFF \
        -DLLAMA_BUILD_SERVER=OFF -DLLAMA_BUILD_APP=OFF -DLLAMA_USE_PREBUILT_UI=OFF &> "$tree.log"
    for arm in "${arms[@]}"; do
        [ "$arm-$cc" != trap-clang ] || continue
        # The same place for every arm, so that only the code of this file differs.
        cmp -s "$out/src/$arm/ggml-quants.c" "$out/llama/$FILE" || cp "$out/src/$arm/ggml-quants.c" "$out/llama/$FILE"
        ninja -C "$tree" -j"${JOBS:-2}" llama-quantize &>> "$tree.ninja.log" || { tail -30 "$tree.ninja.log"; exit 1; }
        second_order "$tree"
        # The same functions at other places. A few helpers of libstdc++ may occur twice, because the linker keeps
        # the first copy of a template that it meets.
        if cmp -s <(code_order "$tree/bin/llama-quantize") <(code_order "$tree/second/llama-quantize"); then
            echo "$arm-$cc: the second link order equals the first" >&2
            exit 1
        fi
        cmp <(code_order "$tree/bin/llama-quantize" | sort -u) <(code_order "$tree/second/llama-quantize" | sort -u)
        for to in "$arm-$cc bin" "$arm-$cc-second second"; do
            read -r name from <<< "$to"
            mkdir -p "$out/$name"
            cp "$tree/$from/llama-quantize" "$out/$name/llama-quantize.new"
            mv "$out/$name/llama-quantize.new" "$out/$name/llama-quantize"
            sha256sum "$out/$name/llama-quantize"
        done
    done
    [ "$sources" = "$(hash_sources)" ] || { echo "a source has changed during the build" >&2; exit 1; }
    (
        echo "$sources"
        cd "$out"
        sha256sum -- src/*/ggml-quants.c *-"$cc"/llama-quantize *-"$cc"-second/llama-quantize
    ) > "$out/built-$cc.part"
    mv "$out/built-$cc.part" "$out/built-$cc.txt"
done
