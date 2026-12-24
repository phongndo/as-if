#!/usr/bin/env bash
# Build llama-quantize with the patches for the IQ types beside this file. Each goes on top of the patch of the same
# name one folder up: iq-lanes on lanes, iq-clones on clones. Run ../build.sh first. Its programs are the baselines.
# The programs are OUT/iq-ARM-COMPILER/llama-quantize, and OUT/iq-ARM-COMPILER-second with the other link order.
# OUT/built-iq-COMPILER.txt is written last, with the SHA-256 of these sources, of ../build.sh's record and of all that was built.
#   nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/gguf_quant/iq/build.sh
# OUT is build/gguf-quant. COMPILERS=gcc builds a part.
set -euo pipefail
here=$(realpath "$(dirname "$0")") out=$(realpath "${OUT:-build/gguf-quant}")
FILE=ggml/src/ggml-quants.c
unset NIX_ENFORCE_NO_NATIVE
export GIT_DIR=/nonexistent
hash_sources() { (cd "$here/.." && sha256sum -- iq/build.sh iq/*.patch); }
sources=$(hash_sources)
# The two link orders and the order of the functions, as ../build.sh has them
functions=$(sed -n '/^second_order() {/,/^}/p; /^code_order() /p' "$here/../build.sh")
eval "$functions"
declare -F second_order code_order > /dev/null

for cc in ${COMPILERS:-gcc clang}; do
    tree=$out/tree-$cc
    # Whatever stops this script must leave no record and no program with one of these names
    rm -rf "$out/built-iq-$cc.txt" "$out/iq-"{lanes,clones}-"$cc"{,-second}
    (cd "$out" && grep '/' "built-$cc.txt" | sha256sum -c --quiet)
    for arm in lanes clones; do
        mkdir -p "$out/src/iq-$arm"
        patch -s -o "$out/src/iq-$arm/ggml-quants.c" "$out/src/$arm/ggml-quants.c" "$here/$arm.patch"
        cp "$out/src/iq-$arm/ggml-quants.c" "$out/llama/$FILE"
        ninja -C "$tree" -j"${JOBS:-2}" llama-quantize &>> "$tree.ninja.log" || { tail -30 "$tree.ninja.log"; exit 1; }
        second_order "$tree"
        if cmp -s <(code_order "$tree/bin/llama-quantize") <(code_order "$tree/second/llama-quantize"); then
            echo "iq-$arm-$cc: the second link order equals the first" >&2
            exit 1
        fi
        cmp <(code_order "$tree/bin/llama-quantize" | sort -u) <(code_order "$tree/second/llama-quantize" | sort -u)
        for to in " bin" "-second second"; do
            name=iq-$arm-$cc${to%% *}
            mkdir -p "$out/$name.part"
            cp "$tree/${to##* }/llama-quantize" "$out/$name.part/llama-quantize"
            mv "$out/$name.part" "$out/$name"
            sha256sum "$out/$name/llama-quantize"
        done
    done
    [ "$sources" = "$(hash_sources)" ] || { echo "a source has changed during the build" >&2; exit 1; }
    (
        echo "$sources"
        cd "$out"
        sha256sum -- "built-$cc.txt" src/iq-*/ggml-quants.c iq-*-"$cc"/llama-quantize iq-*-"$cc"-second/llama-quantize
    ) > "$out/built-iq-$cc.part"
    mv "$out/built-iq-$cc.part" "$out/built-iq-$cc.txt"
done
