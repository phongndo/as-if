#!/usr/bin/env bash
# Unpack a nightly wheel of pandas' main twice, and apply strftime.patch to the second copy.
# The patch changes one Python file, so nothing is compiled here and both arms run the
# modules of the wheel. A nightly wheel is on the server for some weeks only. After that, put
# a kept copy at build/pandas-strftime/, or build pandas at commit da086f86dcfd. The hash
# below refuses any other file. Needs the network once.
set -euo pipefail
here=$PWD/benchmarks/pandas out=$PWD/build/pandas-strftime
version=3.2.0.dev0+984.gda086f8
wheel=pandas-$version-cp314-cp314-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl
sha=ab723f79f4cd0e390a0e4c113bda10ef59d9dd01a38dfc58b4d0b382369f7b37
changed=pandas/core/arrays/datetimes.py
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum benchmarks/pandas/{build_strftime.sh,strftime.patch})
[ -f "$out/$wheel" ] || curl -fsSL -o "$out/$wheel" \
    "https://pypi.anaconda.org/scientific-python-nightly-wheels/simple/pandas/$version/$wheel"
echo "$sha  $out/$wheel" | sha256sum -c -
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
# With pyarrow, which most people with much data have, the texts end in Arrow's form. That
# takes time in both arms, so it is the harder case for the patch.
uv pip install --only-binary :all: --python "$out/venv/bin/python" \
    numpy==2.5.5 pyarrow==27.0.0 python-dateutil==4.0.0 tzdata==2026.6 \
    pytz==2026.6 pytest==9.2.0 hypothesis==6.177.3 # for the tests only
py=$out/venv/bin/python
"$py" -c 'import importlib.util as u; assert u.find_spec("pandas") is None, "the venv has a pandas of its own"'
for arm in stock pass; do
    rm -rf "${out:?}/$arm" && mkdir "$out/$arm"
    "$py" -m zipfile -e "$out/$wheel" "$out/$arm"
    [ "$arm" = stock ] || patch -s --fuzz=0 -d "$out/$arm" -p1 < "$here/strftime.patch"
    (cd "$out/$arm" && find . -type f | LC_ALL=C sort | xargs -d '\n' sha256sum) > "$out/$arm.files"
    # The caches name the hash of their source, so no old one can run.
    "$py" -m compileall -q -j 2 --invalidation-mode checked-hash "$out/$arm/pandas" -x '/tests/'
done
# The arms are the same wheel but for one file.
differ=$({ diff "$out/stock.files" "$out/pass.files" || [ $? = 1 ]; } | awk '/^[<>]/ { print $3 }' | sort -u)
[ "$differ" = "./$changed" ] || { echo "the arms differ in: $differ" >&2; exit 1; }
cp "$out"/stock/pandas/_libs/tslib.*.so "$out/tslib.so"
# The driver refuses files that differ from this list. The hashes of the sources are from the
# start, and the sources must still have them.
sha256sum --quiet -c - <<< "$sources"
{
    echo "$sources"
    sha256sum build/pandas-strftime/{stock.files,pass.files,tslib.so} "build/pandas-strftime/$wheel"
} > "$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
echo "the arms differ in $differ only"
cat "$out/stamp"
