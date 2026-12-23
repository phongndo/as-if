#!/usr/bin/env bash
# Build a program that runs two passes of XLA over HLO text for a named card, without Bazel and without a GPU:
#   OUT/opt       with the patches beside this file
#   OUT/opt-main  XLA as it is at REV
#   OUT/bad-NAME  one planted defect each, see defects.py
# Libraries are at the versions that XLA pins at REV: Abseil 20260526.0, protobuf 33.6 and RE2 2025-11-05, with those
# of XLA's patches that change what this program compiles. Others: jsoncpp 1.9.8 (XLA has 1.9.6) and highway 1.4.0.
# Run it at the root of the repository. The tools and libraries come from the nixpkgs of flake.lock, the rest is
# fetched and checked by commit or by SHA-256:
#   benchmarks/xla_sorts/build.sh
# OUT is build/xla-sorts. It needs about 500 MB. An interrupted build goes on when repeated. JOBS is 4.
set -euo pipefail
here=$(realpath "$(dirname "$0")") out=$(realpath -m "${OUT:-build/xla-sorts}")
URL=https://github.com/openxla/xla REV=c5670eb1f4df71092553a4c18d6e8542aae7c96b
PASSES=xla/backends/gpu/hlo/transforms
export NIX_ENFORCE_NO_NATIVE=
mkdir -p "$out/dep"
rm -f "$out/built.txt"
hash_patches() { (cd "$here" && sha256sum -- xla-*.patch); }

nixpkg() { nix build --inputs-from . --no-link --print-out-paths "nixpkgs#$1" | tail -1; }
clang=$(nixpkg llvmPackages_21.clang) lld=$(nixpkg llvmPackages_21.lld) ninja=$(nixpkg ninja)
absl=$(nixpkg abseil-cpp_202605.out) absl_dev=$(nixpkg abseil-cpp_202605.dev) protoc=$(nixpkg protobuf_33.out)
protobuf=$(nixpkg protobuf_33.src) re2=$(nixpkg re2.src) stdcxx=$(nixpkg stdenv.cc.cc.lib)
json=$(nixpkg jsoncpp.out) json_dev=$(nixpkg jsoncpp.dev) hwy=$(nixpkg libhwy.out) hwy_dev=$(nixpkg libhwy.dev)

if [ ! -d "$out/xla" ]; then
    rm -rf "$out/xla.part"
    git init -q "$out/xla.part"
    (
        cd "$out/xla.part"
        git remote add origin $URL
        git config extensions.partialClone origin
        git fetch -q --depth 1 --filter=blob:none origin $REV
        {
            printf '/%s\n' 'xla/**/*.h' 'xla/**/*.inc' 'xla/**/*.proto' 'third_party/tsl/**/*.h' 'third_party/tsl/**/*.proto'
            printf '/%s\n' third_party/absl third_party/protobuf $PASSES
            sed 's#^#/#' "$here/sources.txt"
        } | git sparse-checkout set --no-cone --stdin
        git checkout -q $REV
        mkdir ../main.part
        cp $PASSES/{sort_rewriter,scatter_determinism_expander}.cc ../main.part/
        git apply "$here"/xla-*.patch
    )
    hash_patches >"$out/patches.sha256"
    rm -rf "$out/main"
    mv "$out/main.part" "$out/main"
    mv "$out/xla.part" "$out/xla"
fi

hash_patches | cmp -s - "$out/patches.sha256" || { echo "the patches changed, remove $out/xla first" >&2; exit 1; }

fetch() { # NAME SHA256 URL: an archive with one folder, unpacked as dep/NAME
    [ -d "$out/dep/$1" ] && return
    curl -sfL -o "$out/dep/$1.tgz" "$3"
    echo "$2  $out/dep/$1.tgz" | sha256sum -c --quiet
    mkdir "$out/dep/$1.part"
    tar xzf "$out/dep/$1.tgz" -C "$out/dep/$1.part" --strip-components=1
    rm "$out/dep/$1.tgz"
    mv "$out/dep/$1.part" "$out/dep/$1"
}
eigen=48f0b66cb2c41a392f88be7485205f71b97b1a16 ml=cdf3a65e61de720c7da08df451894c8cbfdfd2ac
farm=0d859a811870d10f53a594927d0d0b97573ad06d highway=c13d28517a4db259d738ea4886b1f00352a3cc33
fetch eigen 08d6c23c6c935cf4828500df08b2c09316f9a3848a5592f37ba8cf3a96c74641 https://gitlab.com/libeigen/eigen/-/archive/$eigen/eigen-$eigen.tar.gz
fetch ml_dtypes 4720ea4256dc7a6a74a9a69d1c81b0f3acc083fb08ee3ffe38c4bd0cef20a09e https://github.com/jax-ml/ml_dtypes/archive/$ml/ml_dtypes-$ml.tar.gz
fetch farmhash 18392cf0736e1d62ecbb8d695c31496b6507859e8c75541d7ad0ba092dc52115 https://github.com/google/farmhash/archive/$farm.tar.gz
fetch highwayhash c0e2b9931fbcce3bfbcd7999c3c114f404ac0f8b89775a5bbccbcaa501868e58 https://github.com/google/highwayhash/archive/$highway.tar.gz
if [ ! -d "$out/dep/protobuf" ]; then
    rm -rf "$out"/dep/{protobuf.part,absl}
    mkdir -p "$out"/dep/{protobuf.part/third_party,absl}
    cp -r "$absl_dev/include" "$out/dep/absl/"
    cp -r "$protobuf/src" "$out/dep/protobuf.part/"
    cp -r "$protobuf/third_party/utf8_range" "$out/dep/protobuf.part/third_party/"
    chmod -R u+w "$out"/dep/{protobuf.part,absl}
    for name in btree raw_hash_set; do patch -s -p1 -d "$out/dep/absl/include" <"$out/xla/third_party/absl/$name.patch"; done
    patch -s -p1 -d "$out/dep/protobuf.part" <"$out/xla/third_party/protobuf/fix_message_lite_incomplete_type.patch"
    mv "$out/dep/protobuf.part" "$out/dep/protobuf"
fi
if [ ! -d "$out/gen" ]; then
    rm -rf "$out/gen.part"
    mkdir "$out/gen.part"
    grep '\.proto$' "$here/sources.txt" | xargs "$protoc/bin/protoc" -I"$out/xla" -I"$out/xla/third_party/tsl" \
        -I"$out/dep/protobuf/src" --cpp_out="$out/gen.part"
    mv "$out/gen.part" "$out/gen"
fi

cd "$out"
cp "$here/opt.cc" "$here/sources.txt" .
python3 -B "$here/defects.py" "xla/$PASSES" bad
python3 -B "$here/ninja.py" >build.ninja <<END
cxx = $clang/bin/clang++
lld = $lld/bin/ld.lld
absl = $absl/lib
re2 = $re2
includes = -Ixla -Ixla/third_party/tsl -Igen -isystem dep/protobuf/src -isystem dep/protobuf/third_party/utf8_range \
 -isystem dep/absl/include -isystem $re2 -isystem dep/eigen -isystem dep/ml_dtypes -isystem dep/ml_dtypes/ml_dtypes/include \
 -isystem dep/highwayhash -isystem dep/farmhash/src -isystem $hwy_dev/include -isystem $json_dev/include
libs = -L$json/lib -ljsoncpp -L$hwy/lib -lhwy -lpthread -ldl -Wl,-rpath,$absl/lib:$json/lib:$hwy/lib:$stdcxx/lib
END
if [ "${1:-}" != prepare ]; then
    "$ninja/bin/ninja" -j "${JOBS:-4}"
    { (cd "$here" && sha256sum -- *.patch opt.cc defects.py) && sha256sum -- opt opt-main bad-*; } >built.txt.part
    mv built.txt.part built.txt # last, so an unfinished build has none
fi
