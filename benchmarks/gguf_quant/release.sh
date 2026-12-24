#!/usr/bin/env bash
# Build llama-quantize as build.sh does, with the compiler options of a release of llama.cpp (../release_build.py).
# Then read the machine code and the headers of every program. If they are not those of a release, no record is left.
# If they are, the hashes of this script and of release_build.py go to the front of OUT/built-COMPILER.txt.
# The study of the K types takes no build without these two lines. Arguments and variables are those of build.sh:
#   nix shell --inputs-from . nixpkgs#cmake nixpkgs#ninja -c benchmarks/gguf_quant/release.sh LLAMA
set -euo pipefail
here=$(realpath "$(dirname "$0")") out=$(realpath -m "${OUT:-build/gguf-quant}")
release=$here/../release_build.py
hash_sources() { (cd "$here" && sha256sum -- release.sh && cd .. && sha256sum -- release_build.py); }
sources=$(hash_sources)
CFLAGS=$(python3 -B "$release" flags) LDFLAGS=$(python3 -B "$release" link)
# Empty, because without this variable the compilers of Nix take their own list
export CFLAGS CXXFLAGS=$CFLAGS LDFLAGS NIX_HARDENING_ENABLE=
unset CPPFLAGS NIX_CFLAGS_COMPILE NIX_CXXSTDLIB_COMPILE

for cc in ${COMPILERS:-gcc clang}; do
    record=$out/built-$cc.txt
    rm -f "$record"
    # CMake keeps the options of its first run, so an old tree would give another program
    cache=$out/tree-$cc/CMakeCache.txt
    if [ -f "$cache" ] && [ "$(grep -cxF -e "CMAKE_C_FLAGS:STRING=$CFLAGS" -e "CMAKE_CXX_FLAGS:STRING=$CFLAGS" -e "CMAKE_EXE_LINKER_FLAGS:STRING=$LDFLAGS" "$cache")" != 3 ]; then
        echo "$out/tree-$cc was made with other options: remove it" >&2
        exit 1
    fi
    COMPILERS=$cc "$here/build.sh" "$@"
    mv "$record" "$record.unread"
    (cd "$out" && sed -n 's/^[0-9a-f]*  \(.*\/llama-quantize\)$/\1/p' "$record.unread" | xargs python3 -B "$release" check)
    [ "$sources" = "$(hash_sources)" ] || { echo "a source has changed during the build" >&2; exit 1; }
    (echo "$sources" && cat "$record.unread") > "$record.part"
    rm "$record.unread"
    mv "$record.part" "$record"
done
