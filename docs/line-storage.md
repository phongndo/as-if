# Retained state and write order in a buffered uniform filter

[Method](methodology.md) · [Storage tests](line-visibility.md) · [Linked comparison](ndimage-linked.md) · [Verification](verification-tiers.md)

A buffered 1-D uniform filter must preserve both what the filter computes
and what an overlapping caller can observe between visits. Two separate
questions arise once the visit boundaries are fixed to match SciPy 1.18.1:

1. **Retained state inside one visit.** If a filter does not reread the
   source, how many bits must it retain across the lines of a visit before
   emitting the final rounded binary32 words?
2. **Write order within a buffered vertical strip.** Once all outputs of a
   visit are computed in private scratch, when can row-major strip stores
   replace stock column-major stores without changing the last writer at
   any physical word under page-offset aliasing?

## What an odd reflected box filter forgets

Let a nonempty row of length $n$ take binary values $+0$ and $+1$, extended
by reflection across both ends. Apply a centered odd-width window of size
$w = 2r + 1$. Each reflected occurrence contributes to the window sum.

[`ReflectedCounts.counts_eq_iff`](../real/AsIfReal/ReflectedCounts.lean)
proves that two binary rows produce identical reflected counts if and only
if their reflected difference has period $g = \gcd(n, w)$ and sums to zero
over one period (`Lost`). [`counts_injective`](../real/AsIfReal/ReflectedCounts.lean)
proves that the reflected counts are injective on binary rows if and only if
$g \le 3$. When $g \ge 4$, [`swap_pairs`](../real/AsIfReal/ReflectedCounts.lean)
constructs two distinct binary rows that swap residues $\{0, g-1\}$ and
$\{1, g-2\}$ modulo $g$ while leaving every reflected count unchanged.

For window sizes 1, 3, 5 and 7 ($r \le 3$),
[`onWords_eq_iff` and `onWords_injective`](../real/AsIfReal/ReflectedCounts.lean)
lift this characterization to the modeled binary32 `+0`/`+1` inputs,
binary64 rolling arithmetic and binary32 output conversion in
[`UniformPulse`](../AsIf/Machine/Lines/UniformPulse.lean), for arbitrary
scratch arrays and padding values. Rounding loses no additional distinctions
on these binary inputs.

### Retained bits for a size-five visit

For size 5 on rows of length $5t$, every five-slot block can trade its outer
pair against its inner pair only when all four noncentral positions match
one orientation. [`ReflectedBinary.line_count`](../real/AsIfReal/ReflectedBinary.lean)
proves that out of $2^{5t}$ binary rows, exactly $2^t$ are redundant, leaving
$2^{5t} - 2^t$ distinct output rows. Across $k$ independent rows of a visit,
[`visit_count`](../real/AsIfReal/ReflectedBinary.lean) gives $(2^{5t} - 2^t)^k$
distinct output vectors.

[`storage`](../real/AsIfReal/ReflectedBinary.lean) proves that any
sufficient joint message `save : (Fin k → Row (5*t)) → M` without rereading
the input requires $(2^{5t} - 2^t)^k \le |M|$, and
[`storage_iff`](../real/AsIfReal/ReflectedBinary.lean) proves that a
sufficient unrestricted encoder `∃ save` exists if and only if
$(2^{5t} - 2^t)^k \le |M|$. Whenever $2k < 2^{4t}$,
[`visit_bits`](../real/AsIfReal/ReflectedBinary.lean) proves via a union
bound that no fixed-length binary encoding can save even one bit:
$5tk \le \text{bits}$. At the stock SciPy cut for 2,000-pixel binary32 rows
and size 5 ($k = 15$, $t = 400$),
[`visit_15x2000`](../real/AsIfReal/ReflectedBinary.lean) proves that at
least 30,000 retained bits are required.

**Limits.** These theorems cover binary $+0$/$+1$ inputs, independent rows,
no reread from source, fixed-length encodings and the modeled `uniform`
rolling arithmetic. They do not prove the compiled C code.

## Reordering precomputed vertical writes

Suppose every output word in an $H \times b$ vertical strip of a row-major
image of width $W$ has already been computed, so stored values depend only
on the cell and never on write order. A layout `L : Cell H b → A` assigns
each logical cell to a physical word, subject to page-offset compatibility
modulo $P$: `L p = L q → offset W p ≡ offset W q [MOD P]`.

Stock vertical `uniform_filter1d` writes one column at a time (`columns H b`).
A strip scatter writes row by row across the strip (`rows H b`).
[`Scatter.safe_iff`](../real/AsIfReal/Scatter.lean) proves that these two
orders leave identical final storage for every compatible layout, every
value assignment and every initial state if and only if no inverted pair
exists: there are no $0 < d < H$ and $0 < e < b$ with $dW \equiv e \pmod P$.
For $0 < P$ and $0 < b \le W$,
[`safe_iff_width`](../real/AsIfReal/Scatter.lean) proves this is equivalent to

$$b \le \operatorname{cap}(P, W, H) = \min\!\Bigl(W,\; \min_{0 < d < H}\bigl((dW - 1) \bmod P + 1\bigr)\Bigr).$$

[`safe_of_common_divisor`](../real/AsIfReal/Scatter.lean) gives the
common-divisor special case ($g \mid P$, $g \mid W$, $b \le g$). Whenever
an inversion exists with $b \le W$,
[`page_witness`](../real/AsIfReal/Scatter.lean) constructs a single
whole-page redirect (`mergePage`) on a page-aligned image whose two virtual
pages are distinct (`e / P < d * W / P`), where the target physical word is
written **only** by `(0, e)` and `(d, 0)` and a single-bit image separates
row-major from column-major scatter.

**Limits.** Both `Scatter` models assume precomputed values independent of
store order, individual word stores and page-offset compatibility modulo $P$
(with `mergePage` assuming a page-aligned image). Actual OS mapping
granularity, C memory-model rules, `memcpy` internal byte order and
compiler code motion are outside the theorem.

### Finite checks and live SciPy probe

* [Finite storage checker](../tests/observations/line_storage.py)
  independently enumerates literal reflected sums across 102,374 binary
  rows (101,238 outputs, largest fiber 10), checks all 116,528 compatible
  word layouts across 510 small strips (63 unsafe), and checks 8,634
  whole-page inversions plus the four Linux page-size (`P = 1024`)
  regressions. Two [planted defects](../tests/mutations.py)
  (`reflect-uniform` and `strip-too-wide`) verify that the checker catches
  wrong fiber rules and over-wide strips with the expected diagnostics.
* [Vertical scatter probe](../benchmarks/scipy_ndimage/scatter_pages.py)
  exercises the five stock SciPy 1.18.1 images (`wheel`, `clang-main`,
  `clang-reverse`, `gcc-main`, `gcc-reverse`) on Linux x86-64 with 4 KiB
  pages across 40 calls: four shapes `(32, 1025)`, `(32, 1028)`,
  `(32, 1537)` and `(128, 1280)` (caps `1, 4, 2, 256`), each with unique
  and repeated destination pages. All 40 calls match stock column-major
  last-writer order. Independent write-order replays confirm changed
  physical word counts of `(512, 204, 341, 0)` when clipped by stock visit
  capacity and `3` when unclipped at `(128, 1280)` (where stock capacity
  242 sits below cap 256). SciPy makes no public guarantee for repeated
  physical storage; this records observed behavior of the pinned images.

Run the finite checker with `python3 -BO tests/observations/line_storage.py`
(included in `make observation-oracles`). Run the live scatter probe in the
linked study environment with
`PYTHONPATH=benchmarks OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 .local/filter-env/bin/python -BO -m scipy_ndimage.scatter_pages`.

## Snapshot-buffered uniform-filter candidate (unmeasured)

The [snapshot candidate](../benchmarks/scipy_ndimage/snapshot.h),
[visit trace](../benchmarks/scipy_ndimage/snapshot_trace.h),
[builder](../benchmarks/scipy_ndimage/snapshot_build.py),
[predictor](../benchmarks/scipy_ndimage/snapshot_visits.py) and
[live checker](../benchmarks/scipy_ndimage/snapshot_check.py) test a
uniform-only variant for SciPy 1.18.1 that preserves exact stock visit
boundaries from `NI_AllocateLineBuffer` instead of rounding capacity up to
a multiple of 16 lines.

For eligible aligned, native-endian 2-D C-contiguous binary32 inputs and
writable C-contiguous outputs (`mode="reflect"`, `origin=0`,
`size ∈ {3, 5, 7}`, MXCSR control bits `(_mm_getcsr() & 0xffc0) == 0x1f80`
ignoring sticky exception flags, `size ≤ n ≤ 32001 - size`,
`0 < total ≤ INTPTR_MAX / 4 / n`), the
candidate scans the input for non-finite words and falls back to stock if
any are present. Otherwise, per stock visit it reads reflected inputs
directly, keeps rolling binary64 sums with separate `(double)enter - (double)leave`
updates and the `0x1.ffffffp+127` overflow midpoint guard, stores all
completed binary32 outputs into the existing `ibuffer` scratch before any
destination write, and scatters with `atomic_signal_fence` boundaries in
chunks of at most `PAGE_WORDS = 1024` floats (horizontal) or
`snapshot_strip(height, width) = cap(1024, width, height)` floats (vertical).

### What was checked and what was not

On four rebuilt SciPy 1.18.1 images (`snap-main`, `snap-reverse`,
`gccsnap-main`, `gccsnap-reverse`) with the revised fallback trace that
captures `same_base = PyArray_DATA(input) == PyArray_DATA(output)` before
either cursor advances:

* **Checked functionally:** single- and two-mapping `(16, 2000)` overlap
  controls; in-place repeated-page `(32, 1024)` (matches the stock two-pass
  output on all four images); all four `scatter_pages` vertical cases;
  all 1,977 `boundaries.py` cases (matching the pinned `output_sha256`);
  all 14 benchmark scenes on seed 11; and the `[-FLT_MAX, 0, 0, FLT_MAX]`
  (size 3) and overshoot midpoint (size 5, both signs) witnesses.
* **Checked with native visit traces:** fast-path and fallback visits
  across all 13 `uniform_filter1d` benchmark scenes, Fortran-order and NaN
  fallbacks on both axes (in-place and out-of-place), nearest-mode in-place
  `(32, 1024)` across both stock visits (`lines=31` and `lines=1`,
  `same_base=1` on both), and a negative trace control with a wrong
  in-place flag.
* **Not checked:** there is **no Lean proof of the C implementation**,
  no proof that `memcpy` or compiler code generation honors the abstract
  word-store model, and **no timing measurements**. Do not infer
  performance from the [earlier linked study](ndimage-linked.md); any
  timing requires a prospective plan and quiet-host paired run following
  the [benchmark protocol](../benchmarks/README.md).

Run the live checker against a built snapshot directory in the linked study
environment with
`PYTHONPATH=benchmarks OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 .local/filter-env/bin/python -BO -m scipy_ndimage.snapshot_check --dir build/ndimage-snapshot`.
