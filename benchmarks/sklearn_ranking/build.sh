#!/usr/bin/env bash
# Install scikit-learn 1.10.0 from its wheel, and put ranking.patch into a copy of its file
# sklearn/metrics/_ranking.py. That file equals the one of scikit-learn's main at 7f59323fe242.
# A third copy gets the functions of draft pull request 34520. Nothing is compiled.
# A second environment has the oldest NumPy and SciPy that this scikit-learn allows.
# Needs the network once.
set -euo pipefail
here=$PWD/benchmarks/sklearn_ranking out=$PWD/build/sklearn_ranking
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum benchmarks/sklearn_ranking/{build.sh,draft.py,ranking.patch,requirements.txt,requirements-oldest.txt,today.py})
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python 3.13 "$out/venv"
uv pip install --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt"
[ -x "$out/oldest/bin/python" ] || uv venv --no-project --python 3.12 "$out/oldest"
uv pip install --only-binary :all: --python "$out/oldest/bin/python" -r "$here/requirements-oldest.txt"
for env in venv oldest; do
    file=$("$out/$env/bin/python" -c 'import sklearn.metrics._ranking as r; print(r.__file__)')
    echo "429b02c56965baa557ce14692df3e01cfa74aa5f726f6a58b90595577e2a4c7f  $file" | sha256sum -c -
done
cp "$file" "$out/ranking_stock.py"
patch --silent --output="$out/ranking_pass.py" "$out/ranking_stock.py" "$here/ranking.patch"
draft=$out/draft-34520.py
[ -f "$draft" ] || curl -fsSL -o "$draft" https://raw.githubusercontent.com/scikit-learn/scikit-learn/c9766460ed15375ed8972b7431df3c462c901e0c/sklearn/metrics/_ranking.py
echo "31a9d6ead8573b25a02e07e298493f7ab5862d11688f856e4c0b64da889b9c72  $draft" | sha256sum -c -
python3 -B "$here/draft.py" "$out/ranking_stock.py" "$draft" "$out/ranking_draft.py"
# The driver refuses files or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<< "$sources"
{
    echo "$sources"
    sha256sum build/sklearn_ranking/ranking_{stock,pass,draft}.py
} > "$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
cat "$out/stamp"
