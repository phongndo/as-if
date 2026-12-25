# Three results for independent review

A reviewer can reproduce the main comparisons without training a model,
downloading weights or trusting a timing printed in a table. Start in the
[pinned environment](running.md) at the revision under review. Save the commit
ID and the output of each command. The [register](claim-register.md) gives
the formal scope of each result. The [coverage index](claim-coverage.md)
distinguishes the code in a theorem from the code in a measurement.

| Research question | Evidence to inspect first | Main open objection |
|---|---|---|
| [Can a proof reach the linked library?](#from-linked-instructions-to-correct-rounding) | A call from entry to return on each CPU model | The instruction models and external calls are trusted |
| [Can parallel addition preserve an ordered result?](#recovering-a-serial-result-after-parallel-addition) | A three-term counterexample and a bound in representable steps | Rejected rows can erase the entire gain |
| [Can a proof explain a real library optimization?](#filtering-adjacent-lines-in-scipy) | One compiled loop, its caller and two independent timing archives | The proved compiler and timed compiler differ |

These are separate proposed papers. The first has the broadest proof coverage,
the second has the most focused mathematical question, and the third has the
clearest path to a library change. The comparisons with prior work below
describe differences a reviewer can check. Priority is open.

## From linked instructions to correct rounding

**Proposed abstract.** A proof about a mathematical function can leave a
compiler and linker between the proved program and its users. We decode the
linked instructions for x86-64 Linux and AArch64 macOS into a common machine
model. A symbolic executor produces conditions that Lean checks, including
conditions on control flow and memory. We apply this method to
[101 binary32 entry points](machine-code.md#binary32-functions), including
the two-output `sincosf`, and [38 functions with larger input spaces](math64-lean.md).
The latter include multivariate binary32 functions. We separate conclusions
about these images from differential tests of the decoders and from exhaustive
runs possible on small domains.

**Follow one call.** Start with [the cube-root contract](../real/AsIfReal/Machine/Cbrt.lean).
Read `CubeRoot`, then `cbrt_x86` and `cbrt_arm64`. Check the input registers,
the assumed rounding mode, what survives a return and what can happen to a NaN.
Compare this leaf with [the general functions](../real/AsIfReal/Machine/Functions.lean)
that can allocate. An allocator failure can lead to an allowed abort. The
[library model](../AsIf/Machine/Library.lean) is an assumption. For the
[binary32 functions](../real/AsIfReal/Machine/Functions32.lean) inspect the
[states satisfying the hypotheses](../real/AsIfReal/Machine/Witness32.lean).
In particular, overlapping `sincosf` outputs can leave only the cosine.

**Reproduce CLM-120b and CLM-120j.** Run the Linux image checks first. The
second command rebuilds and checks proofs, including the separate library
linking machine results to real functions. It can take hours and needs the
pinned Mathlib dependencies.

```sh
make image64-x86 image64-arm64-object
make proof-coverage replay proof-real
```

On Apple silicon run `make image64-arm64` to check the
linked Mac library. An object comparison on Linux leaves the Mac linker open.
Check [decoder tests on x86](x86-micro.md) and [Arm](arm-micro.md) separately.
Only a sample of instructions and operands was exercised. The [exhaustive
comparison](claim-register.md) in CLM-120e also has a different purpose from a
proof about all calls. Exception flags, NaN payloads and different builds
remain outside the result.

**Try to break it.** After the build, run
`python3 -B tests/machine/bytes.py --jobs 1` for the selected larger-domain
functions. Keep refusals, resource limits and failed proofs in separate
counts as in [the mutation study](machine-code.md#changed-bytes). The command
does not challenge every binary32 function. A changed byte that the decoder
cannot read tells us less than a decoded change that breaks the proof.

**Closest comparisons.** [Harrison](https://www.cl.cam.ac.uk/~jrh13/papers/tang.html)
verified an exponential algorithm against an error bound. [FloatLib](https://leandojo.org/floatlib.html)
covers numerical specifications and certified implementations in Lean.
[CORE-MATH](https://core-math.gitlabpages.inria.fr/) provides correctly rounded
math functions and reference material. [Verified Garbage](https://verified-garbage.dev/)
provides a precedent for Lean verification across architectures. The question
for this paper is how much of the argument from **specific linked bytes to
rounding a real function** survives changes of architecture. Count results
per function and per image, and publish the assumptions with the counts.

## Recovering a serial result after parallel addition

**Proposed abstract.** Parallel reduction can change a result even when a
binary32 square is widened before addition. For nonnegative terms we bound
the distance between two addition trees in representable steps, including
across changes in spacing. A compiler can inspect the endpoints of the
resulting interval after conversion to a narrower format. If the endpoints
agree, the ordered observer is determined. Otherwise the implementation
repeats the ordered computation. We evaluate both outcomes against exact
row tiling, including inputs on which the guard loses.

**A small experiment.** The [three-word witness](ordered-mean.md#why-the-guard-is-needed)
is enough to refute unconditional reordering. This independent calculation
uses round-to-nearest binary32 conversions and binary64 arithmetic. The loop
makes the addition order explicit.

```sh
python3 - <<'PY'
from struct import pack, unpack
def word(x):
    return pack(">f", x)
def single(b):
    return unpack(">f", b)[0]
xs = [single(bytes.fromhex(w)) for w in ("3f800000", "3a5b6186", "323504f4")]
for row in (xs, xs[1:] + xs[:1]):
    total = 0.0
    for x in row:
        total += single(word(x * x))
    print(word(total / len(row)).hex())
PY
```

Expect `3eaaaab3` followed by `3eaaaab2`. The [withdrawn claim and its
replacement](claim-register.md) are CLM-063 and CLM-064. For a nonempty
collection of `n` nonnegative terms the bound is `n − 1` steps. Read
[the capped grid](../AsIf/Optimizations/CappedGrid.lean) and
[the distance theorem](../AsIf/Optimizations/OrderDistance.lean) before
[the compiler guard](../AsIf/Optimizations/OrderedStripes.lean). The guard
excludes NaNs, observable intermediate results, flags and traps.

**Reproduce CLM-066 and CLM-068.** Use the same proof run as above. Then run

```sh
python3 -BO benchmarks/ordered_evidence.py
make ordered-llvm
```

The reader checks the [original](../benchmarks/evidence/ordered.tar.gz) and
[alternate](../benchmarks/evidence/ordered-alt.tar.gz) link orders. The
[comparison](ordered-llvm.md#results-and-controls) is baseline time divided
by candidate time. On the primary capture the plugin achieved 4.705–5.088×
against eight rows accumulated side by side. With every row ambiguous it
achieved only 0.173× against those tiles. Keep both results in the abstract
of any submission that quotes speed. Both describe an operator on one CPU.
The theorem covers the decision. Matching a loop and selecting the measured
code are additional obligations.

**Closest comparisons.** [Kapre and DeHon](https://nachiket.github.io/publications/fp-accum_arith-2007.pdf)
already target sequential semantics. [Rump's bounds](https://www.tuhh.de/ti3/paper/rump/Ru14c.pdf)
give the corresponding single-spacing argument. [CertiSum](https://arxiv.org/abs/2611.21584)
certifies exact accumulation in a quantized workload. Here the observable
is a narrowed, rounded serial result. A reviewer should try to derive the
cross-spacing bound from existing lemmas and evaluate the guard on held-out
rows with a range of rejection rates.

## Filtering adjacent lines in SciPy

**Proposed abstract.** Recurrences restrict which additions may run in
parallel inside an image filter. We preserve each line's operation order
while processing independent lines together. We connect an abstract
permutation of the loops to a proof about a compiled uniform-filter helper,
and separately evaluate a patched SciPy build on real image workloads.
Differences on Apple silicon and on short lines identify limits to portability
and profitability.

**Inspect the boundary.** [CLM-115 and CLM-120i](claim-register.md) answer
different questions. The [exchange proof](../AsIf/Optimizations/LineBatch.lean)
models the algorithm. The [helper contract](../AsIf/Machine/Lines/UniformGroups.lean)
covers complete groups of 16 lines in disjoint buffers, allowing different
NaN payloads. For the [40-line witness](../AsIf/Machine/Lines/Witness.lean)
the helper handles 32 lines. A reviewer should look for the other eight
in the caller. Border extension and the copies into and out of the buffers
also depend on that caller.

**Reproduce.** After the proof run, check the archives from [CPU 11](../benchmarks/evidence/ndimage-lines-11.tar.gz)
and [CPU 14](../benchmarks/evidence/ndimage-lines-14.tar.gz) and challenge
the helper on both architectures. Run `make image64-x86 image-compare-x86`
on x86 Linux and `make image64-arm64 image-compare-arm64` on Apple silicon.

```sh
python3 -B benchmarks/ndimage_lines_evidence.py
python3 -B tests/machine/lines.py --jobs 1 UniformGroups
```

The [changed instructions](machine-code.md#the-uniform-filter-of-scipy)
gave six failed proofs and two unknowns per architecture. A timeout cannot
be counted as detection. The [image measurements](ndimage-lines.md)
for size-five uniform filtering were 2.68–2.86× at 1080 × 1920 and
1.53–1.58× at 2000 × 2000 for binary32 inputs. Fewer than 16 lines cannot
fill one group. The measurements used GCC. The helper proof covers Clang.
[Apple comparisons](../benchmarks/evidence/arm-screens.json) include
different low bits for long filters. Restrict a first proposal to the
[uniform filter](upstream/ndimage-lines.md) and validate the actual
compiler used by the recipient.

**Closest comparisons.** [SciPy](https://docs.scipy.org/doc/scipy/reference/generated/scipy.ndimage.uniform_filter.html)
already composes one-dimensional filters. [OpenCV](https://codebrowser.dev/opencv/opencv/modules/imgproc/src/box_filter.simd.hpp.html)
uses column sums, and [SciPy issue 27102](https://github.com/scipy/scipy/issues/27102)
proposes tiling lines for a distance transform. The contribution to test is
the combination of a per-line numerical contract, a compiled helper proof
and measurements with the real wrapper. Tiling alone is established practice.
