#!/usr/bin/env bash
# Build llama.cpp three times (stock, minimal, one-order) and ik_llama.cpp, with GCC and their own options
# for this CPU. Each arm is one static program, OUT/ARM/model. Needs git, cmake and ninja:
#   nix shell --inputs-from . nixpkgs#gcc nixpkgs#cmake nixpkgs#ninja -c benchmarks/llama_batch/build.sh LLAMA IK
# LLAMA and IK are git repositories, for example new ones from `git init`. Revisions that they lack are fetched
# from GitHub. IK may be "-" to leave that arm out. OUT is build/llama-batch. ONLY="stock one-order" builds a
# part. An interrupted build goes on when repeated.
set -euo pipefail
llama=$(realpath "$1") ik=$([ "$2" = - ] && echo - || realpath "$2") here=$(realpath "$(dirname "$0")") out=$(realpath -m "${OUT:-build/llama-batch}")
LLAMA_URL=https://github.com/ggml-org/llama.cpp IK_URL=https://github.com/ikawrakow/ik_llama.cpp
LLAMA_REV=0da96df54dfcda693eaadcdfe65266fa3c016f9d IK_REV=4c5bafb01146559714d819d229ec6f7f6cf209ce
# Pull request 31504 (open): its head, and the commit of llama.cpp that it starts from
PR_REV=42177717f7fba452d1d88802a95358ed5d9a4feb PR_BASE=a34de8618b25dfc32ee43749db47d767a9f0a25d
# SHA-256 over the sorted list of the SHA-256 of every file: the two source trees, and the first with the pull request
LLAMA_SUM=88a6edbdec79e5a39dc2b2c5c06c004d539ff453c52dc424aeaeeaf68958c292
IK_SUM=1e21330fba77149bb2ae28344034b116325c2ea161a726f8495c3ef651c156a2
PR_SUM=4b9e553bc74c4816f30f081c2d789079735a12bac654b746f588c77068b6ab63
unset NIX_ENFORCE_NO_NATIVE
export CC=gcc CXX=g++
mkdir -p "$out"
options=(-G Ninja -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF -DGGML_NATIVE=ON -DLLAMA_CURL=OFF
    -DLLAMA_BUILD_TESTS=OFF -DLLAMA_BUILD_EXAMPLES=OFF -DLLAMA_BUILD_TOOLS=OFF -DLLAMA_BUILD_SERVER=OFF)

have() { # REPOSITORY URL REVISION
    git -C "$1" cat-file -e "$3^{commit}" 2> /dev/null || git -C "$1" fetch -q --depth 1 "$2" "$3"
}
check() { # DIRECTORY SUM
    local sum
    sum=$(cd "$1" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)
    [ "$sum" = "$2" ] || { echo "$1: the sources have the checksum $sum, not $2" >&2; exit 1; }
}
unpack() { # REPOSITORY REVISION DIRECTORY SUM
    [ -d "$3" ] || {
        rm -rf "$3.part"
        mkdir "$3.part"
        git -C "$1" archive "$2" | tar x -C "$3.part"
        check "$3.part" "$4"
        mv "$3.part" "$3"
    }
}
compile() { # SOURCE TREE
    # The sources are no git tree, and the repository around them must not lend its revision.
    [ -f "$2/build.ninja" ] || GIT_DIR=/nonexistent cmake -S "$1" -B "$2" "${options[@]}" &> "$2.log"
    GIT_DIR=/nonexistent ninja -C "$2" -j"${JOBS:-2}" llama &> "$2.ninja.log" || { grep -m1 -A20 'error' "$2.ninja.log"; exit 1; }
}
link() { # SOURCE TREE ARM FLAGS
    mapfile -t libs < <(find "$2" -name 'libllama.a' -o -name 'libggml*.a')
    mkdir -p "$out/$3"
    g++ -O2 -std=c++17 -fopenmp -Wno-deprecated-declarations ${4:-} -I "$1/include" -I "$1/ggml/include" \
        "$here/model.cpp" -o "$out/$3/model.new" -Wl,--start-group "${libs[@]}" -Wl,--end-group -lpthread -lm -ldl
    mv "$out/$3/model.new" "$out/$3/model"
    sha256sum "$out/$3/model"
}
enter() { # ARM. One tree serves three arms. Files that do not change keep their time, so ninja rebuilds the rest.
    rm -rf "$out/next"
    cp -r "$out/pristine" "$out/next"
    case $1 in
        minimal)
            patch -s -d "$out/next" -p1 < "$out/pr31504.diff"
            find "$out/next" -name '*.orig' -delete
            check "$out/next" $PR_SUM
            patch -s -d "$out/next" -p1 < "$here/minimal.patch" ;;
        one-order)
            mkdir "$out/next/ggml/src/ggml-cpu/one-order"
            cp "$here"/{one_order,attention,weights,weights_repack}.h "$out/next/ggml/src/ggml-cpu/one-order/"
            patch -s -d "$out/next" -p1 < "$here/one_order.patch" ;;
    esac
    [ -d "$out/llama" ] || cp -r "$out/pristine" "$out/llama"
    (cd "$out" && diff -rq llama next || true) | sed -n 's#^Files llama/\(.*\) and .*#\1#p; s#^Only in \(llama\|next\)/\(.*\): \(.*\)#\2/\3#p' |
        while read -r f; do
            rm -rf "${out:?}/llama/$f"
            [ ! -e "$out/next/$f" ] || cp -r "$out/next/$f" "$out/llama/$f"
        done
    rm -rf "$out/next"
}

have "$llama" $LLAMA_URL $LLAMA_REV
unpack "$llama" $LLAMA_REV "$out/pristine" $LLAMA_SUM
for arm in ${ONLY:-stock minimal one-order}; do
    [ "$arm" != ik ] || continue
    if [ "$arm" = minimal ]; then
        have "$llama" $LLAMA_URL $PR_BASE
        have "$llama" $LLAMA_URL $PR_REV
        git -C "$llama" diff --no-ext-diff $PR_BASE $PR_REV > "$out/pr31504.diff"
    fi
    enter "$arm"
    compile "$out/llama" "$out/tree"
    link "$out/llama" "$out/tree" "$arm"
done
if [ "$ik" != - ]; then
    have "$ik" $IK_URL $IK_REV
    unpack "$ik" $IK_REV "$out/ik-src" $IK_SUM
    compile "$out/ik-src" "$out/ik-tree"
    link "$out/ik-src" "$out/ik-tree" ik -DIK
fi
