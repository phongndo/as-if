#!/usr/bin/env bash
# Install pandas 3.1.2 from its wheel, and build its module pandas._libs.tslibs.strptime
# twice: unchanged (strptime-again), and with strptime.patch (strptime-pass). The -alt
# modules are the same machine code linked behind 32 bytes, so every function starts
# elsewhere modulo 64. Flags are those of pandas' own release build, for plain x86-64. Its
# wheels come from GCC 14.2.1 and Cython 3.3.2. This uses GCC 14. Needs the network once.
# The source is checked against its sha256.
set -euo pipefail
here=$PWD/benchmarks/pandas out=$PWD/build/pandas-dates
unset NIX_ENFORCE_NO_NATIVE
# GCC14 may name the compiler, for a tree without the flake.
cc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14.out)/bin/gcc}
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum benchmarks/pandas/{build_dates.sh,requirements.txt,strptime.patch})
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
# With pyarrow, which most people with much data have, pandas keeps strings in Arrow's form
# and first makes Python strings of them. That is the harder case for the patch.
uv pip install --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt" pyarrow==27.0.0
py=$out/venv/bin/python
tar=$out/pandas-3.1.2.tar.gz
[ -f "$tar" ] || curl -fsSL -o "$tar" https://files.pythonhosted.org/packages/source/p/pandas/pandas-3.1.2.tar.gz
echo "66c6613dbc2b5e47c1e716d8b74e78849e19ec8ef61b60d4752e725bf61e758b  $tar" | sha256sum -c -
rm -rf "$out/tree" && mkdir "$out/tree"
tar -xzf "$tar" -C "$out/tree" --strip-components=1

suffix=$("$py" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
includes=$("$py" -c 'import numpy, sysconfig; print("-I" + numpy.get_include(), "-I" + sysconfig.get_path("include"))')
cp "$("$py" -c 'import pandas._libs.tslibs.strptime as s; print(s.__file__)')" "$out/strptime-stock.so"
module=pandas/_libs/tslibs/strptime.pyx
cp "$out/tree/$module" "$out/strptime-again.pyx"
# shellcheck disable=SC2206
compile=("$cc" -std=c17 -O3 -DNDEBUG -DNPY_NO_DEPRECATED_API=0 -DCYTHON_USE_TYPE_SPECS=1
    -DNPY_TARGET_VERSION=NPY_1_21_API_VERSION -fPIC $includes -I"$out/tree/pandas/_libs/include")
printf '.text\n.p2align 6\n.skip 32, 0xcc\n.section .note.GNU-stack,"",@progbits\n' | "$cc" -c -x assembler - -o "$out/pad.o"
start() {
    local at
    at=$(nm "$out/$1.so" | awk '$3 ~ "^__pyx_pw_.*array_strptime$" { print $1 }')
    echo $((0x$at % 64))
}
for arm in again pass; do
    [ "$arm" = again ] || patch -s --fuzz=0 -d "$out/tree" -p1 < "$here/strptime.patch"
    (cd "$out/tree" && "$py" -m cython -3 -X always_allow_keywords=true "$module" -o "$out/strptime-$arm.c")
    "${compile[@]}" -c "$out/strptime-$arm.c" -o "$out/strptime-$arm.o"
    # The code starts at a multiple of 64, and in the other place 32 bytes after one. Two loops
    # want 64: in the vectorcall of a class, and in the indexing of a memoryview with an
    # ellipsis. to_datetime runs neither. All other code is content with 32.
    objcopy --set-section-alignment .text=64 "$out/strptime-$arm.o"
    "$cc" -shared "$out/strptime-$arm.o" -lm -o "$out/strptime-$arm.so"
    objcopy --set-section-alignment .text=32 "$out/strptime-$arm.o" "$out/strptime-$arm-alt.o"
    "$cc" -shared "$out/pad.o" "$out/strptime-$arm-alt.o" -lm -o "$out/strptime-$arm-alt.so"
    # The two places must differ modulo 64, or the second would show nothing new.
    first=$(start "strptime-$arm") second=$(start "strptime-$arm-alt")
    echo "strptime-$arm: array_strptime starts at $first and $second modulo 64"
    [ "$first" != "$second" ]
    for place in "$arm" "$arm-alt"; do
        nm "$out/strptime-$place.so" | while read -r at _ name; do
            case $name in
            __pyx_*_doc_* | __pyx_*_mdef_* | __pyx_doc_* | __pyx_mdef_*) ;;
            __pyx_*array_strptime* | __pyx_*_fields_loop | __pyx_*_regex_loop | __pyx_*_parse_with_format)
                echo "strptime-$place: ${name##*8strptime_} at $((0x$at % 64)) modulo 64" ;;
            esac
        done
    done
done
cp "$out/tree/$module" "$out/strptime-pass.pyx"
"$cc" --version | head -n 1 > "$out/compiler"
# The driver refuses modules or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<< "$sources"
{
    echo "$sources"
    sha256sum build/pandas-dates/{compiler,strptime-stock.so,strptime-again.so,strptime-again-alt.so,strptime-pass.so,strptime-pass-alt.so}
} > "$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
echo "built for $suffix"
cat "$out/stamp"
