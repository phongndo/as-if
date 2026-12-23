#!/usr/bin/env bash
# Build R 4.6.2 once with its own defaults (-g -O2, plain x86-64), then link one copy of the stats library per
# arm. Only distance.o differs. v1 has R's flags, v3 adds -march=x86-64-v3 to that one unit, in both arms.
# "-alt" is a second link order.
#   export FC=$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gfortran.out)/bin/gfortran
#   nix develop --inputs-from . nixpkgs#R -c benchmarks/r_dist/build.sh R-4.6.2.tar.gz
# The shell for R has no gfortran of its own, so FC names it.
# The tarball is https://cran.r-project.org/src/base/R-4/R-4.6.2.tar.gz. OUT overrides build/r-dist.
set -euo pipefail
tar=$(realpath "$1") here=$(realpath "$(dirname "$0")") out=${OUT:-$PWD/build/r-dist}
echo "c297040f6392b1dac6e5c0eb398422cfdaedf540ae2205edb9ad0d10cb10ee00  $tar" | sha256sum -c --quiet
FC=${FC:-$(command -v gfortran || true)}; [ -x "$FC" ] || { echo "set FC to the path of gfortran" >&2; exit 1; }
unset NIX_ENFORCE_NO_NATIVE
mkdir -p "$out"; cd "$out"
rm -f SHA256SUMS
# R itself is built only once. An interrupted build continues.
if [ ! -f configured ]; then
rm -rf src R-4.6.2; mkdir src R-4.6.2; tar xf "$tar" -C src --strip-components=1
( cd R-4.6.2; ../src/configure --without-recommended-packages --without-x --without-tcltk --without-cairo \
    --disable-java --disable-nls --enable-R-shlib FC="$FC" >../configure.log 2>&1 )
touch configured
fi
if [ ! -f complete ]; then make -C R-4.6.2 -j2 >>make.log 2>&1; touch complete; fi
sums=src/src/library/stats/src/distance.c
rm -rf patched; mkdir patched; cp "$sums" patched/distance.c
patch --quiet patched/distance.c "$here/dist.patch"
# an error on purpose, for the test inside R: two columns in the wrong order
sed 's/TERM(x0\[i\], y0) TERM(x1\[i\], y1)/TERM(x1[i], y1) TERM(x0[i], y0)/' patched/distance.c > patched/defect.c
if cmp -s patched/distance.c patched/defect.c; then echo "the planted error does not apply" >&2; exit 1; fi
# R's own compile and link lines, taken from its log
stats=$out/R-4.6.2/src/library/stats/src
compile=$(grep -- 'src/distance.c -o distance.o' make.log | tail -1)
link=$(grep -- '-o stats.so' make.log | tail -1)
[ -n "$compile" ] && [ -n "$link" ]
one() { # OUTPUT SOURCE FLAGS
    ( cd "$stats"; eval "${compile%% -c *} $3 -I$out/src/src/library/stats/src -c $2 -o $1" ); }
for target in v1 v3; do
flags=""; [ $target = v1 ] || flags="-march=x86-64-v3"
one "$out/$target-stock.o" "$out/$sums" "$flags"
one "$out/$target-patch.o" "$out/patched/distance.c" "$flags"
one "$out/$target-defect.o" "$out/patched/defect.c" "$flags"
for arm in stock patch defect; do
o=$out/$target-$arm.o so=$out/rdist-$target-$arm
( cd "$stats"
  eval "$(sed "s# distance.o # $o #; s#-o stats.so#-o $so.so#" <<<"$link")"
  eval "$(sed "s# distance.o # #; s# init.o # $o init.o #; s#-o stats.so#-o $so-alt.so#" <<<"$link")" )
done
done
# The driver compares this stamp with the files and with the patch and script of its own tree.
{ ( cd "$here"; sha256sum build.sh dist.patch ); sha256sum patched/*.c *.o rdist-*.so R-4.6.2/lib/libR.so; } >stamp
cat stamp; mv stamp SHA256SUMS
