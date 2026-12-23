#!/usr/bin/env bash
# Install SciPy 1.18.1 and two programs that use it from their wheels, and put the new
# dispatch into a copy of its Python file _filters.py, at two places. Nothing is compiled.
# Needs the network once.
set -euo pipefail
here=$PWD/benchmarks/rank_lines out=$PWD/build/rank_lines
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum benchmarks/rank_lines/{build.sh,graft.py,lines.py.in,requirements.txt})
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
uv pip install --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt"
py=$out/venv/bin/python
folder=$("$py" -c 'import scipy.ndimage as n; print(n.__path__[0])')
cp "$folder/_filters.py" "$out/filters-stock.py"
python3 -B "$here/graft.py" "$out/filters-stock.py" "$out/filters-pass.py"
python3 -B "$here/graft.py" "$out/filters-stock.py" "$out/filters-pass-alt.py" end
for module in _nd_image _rank_filter_1d; do cp "$folder/$module".*.so "$out/$module.so"; done
# The driver refuses files or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<< "$sources"
{
    echo "$sources"
    sha256sum build/rank_lines/{filters-{stock,pass,pass-alt}.py,{_nd_image,_rank_filter_1d}.so}
} > "$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
cat "$out/stamp"
