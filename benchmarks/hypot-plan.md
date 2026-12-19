# Hypot Comparison, Correctly-Rounded Hypot, and Spatial Query Plan

Pre-registered benchmark plan for Zen 5 (`z`, AMD Ryzen 9 9950X, CPU 11,
SMT sibling 27) following [benchmarks/README.md](README.md).

## Scope & Scientific Claims

We evaluate four distinct, independently verified optimizations grounded in
[AsIf/Optimizations/HypotCompare.lean](../AsIf/Optimizations/HypotCompare.lean),
[AsIf/Optimizations/HypotExact.lean](../AsIf/Optimizations/HypotExact.lean),
and the machine-code proof
[AsIf/X86/HypotBlock.lean](../AsIf/X86/HypotBlock.lean):

1. **Suite `kernels` (Verified AVX-512 2-FMA & 3-FMA guarded comparison kernels)**:
   - Binary32 `hypot(x, y) < 1.0f` packed bitmask output (`as_if_hypotf_lt_array`
     built on `as_if_hypotf_lt_row` + exact binary64 Sterbenz fallback) vs stock
     glibc 2.44 scalar `hypotf(x, y) < 1.0f`:
     - `f32-4096-unif`: L1-resident uniform box $[-1.5, 1.5]^2$
     - `f32-4096-near`: L1-resident adversarial near-circle (50% within $\pm 5$ ULPs of unit circle)
     - `f32-65536-unif`: L2-resident uniform box
     - `f32-4194304-stream`: RAM-streaming (32 MiB input)
   - Binary64 `hypot(x, y) < 1.0` packed bitmask output (`as_if_hypot_lt_array`
     built on `as_if_hypot_lt_row` + exact 128-bit integer fallback) vs stock
     glibc 2.44 scalar `hypot(x, y) < 1.0`:
     - `f64-4096-unif`: L1-resident uniform box
     - `f64-65536-unif`: L2-resident uniform box
     - `f64-2097152-stream`: RAM-streaming (32 MiB input)
   - 3D Binary32 `hypot3(x, y, z) < 1.0f` (`as_if_hypotf3_lt_array`) vs scalar
     double-precision Euclidean norm (`f32-3d-4096`).

2. **Suite `llvm` (Compiler-only LLVM 23 `as-if-hypot` pass, zero manual SIMD)**:
   - Identical portable C11 loop (`out[i] = hypotf(x[i], y[i]) < 1.0f;` and
     `out[i] = hypot(x[i], y[i]) < 1.0;`, byte output `uint8_t[N]`) compiled
     with `-O3 -fno-fast-math -ffp-contract=off -fno-math-errno -march=native`:
     stock Clang 23 vs `-passes="function(as-if-hypot),default<O3>"`:
     - `llvm-f32-4096-unif`, `llvm-f32-4096-near`, `llvm-f32-65536-unif`
     - `llvm-f64-4096-unif`, `llvm-f64-65536-unif`

3. **Suite `cr` (Correctly-rounded AVX-512 `hypotf(x, y)` value computation)**:
   - `as_if_hypotf_cr_array` (TwoProd + Sterbenz residual + branchless $\pm 1$ ULP
     correction + exact fallback) vs stock glibc 2.44 `hypotf(x, y)`:
     - `cr-f32-4096-unif`, `cr-f32-4096-near`

4. **Suite `spatial` (End-to-end 2D spatial radius-query / DBSCAN neighbor graph)**:
   - $N = 16{,}384$ clustered 2D points in $[0, 1]^2$, radius $r = 0.05$,
     uniform $20 \times 20$ spatial hash grid + counting sort + $3 \times 3$ cell
     scan + complete CSR neighbor graph (`offsets[N+1]` + `neighbors[E]`).
   - Full end-to-end timed region (grid build + gather + distance test + CSR write),
     verifying bit-for-bit identical SHA-256 of the entire CSR graph:
     - `spatial-f32-16384-llvm`: stock C vs identical C compiled with `as-if-hypot`
     - `spatial-f32-16384-avx512`: stock C vs verified AVX-512 cell-scan kernel
     - `spatial-f64-16384-llvm`: stock C vs identical C compiled with `as-if-hypot`
     - `spatial-f64-16384-avx512`: stock C vs verified AVX-512 cell-scan kernel

## Non-Bit-Exact Controls (Recorded Separately)

Because glibc 2.44 AVX-512 `libmvec` (`_ZGVeN16vv_hypotf`, `_ZGVeN8vv_hypot`)
is not correctly rounded (~15% 1-ULP mismatch rate vs exact IEEE-754 RN-even),
and glibc 2.44 scalar `hypot(double, double)` is not correctly rounded on
near-boundary binary64 pairs, they cannot be paired as bit-exact baselines where
outputs diverge. Their rounding error counts and reference ns/elem are recorded
separately in `manifest.json` under `non_bit_exact_controls`.

## Protocol & Exclusion Rules

- **Machine**: `z`, CPU 11 (SMT sibling 27), pinned via `os.sched_setaffinity`.
- **Builds**: Two shared libraries (`build/bench-hypot.so`, `build/bench-hypot-alt.so`)
  with reversed object link order to detect alignment/layout artifacts.
- **Seeds & Blocks**: 3 independent deterministic seeds `(11, 29, 47)` per layout,
  30 paired blocks per comparison, randomized A/B order per block, exact SHA-256
  output verification on every block and MXCSR (`0x1f80`) invariant check.
- **Host activity & scheduler limits**: Standard `benchmarks/trial.py` gates
  (reject if any off-CPU logical core $>70\%$, SMT sibling $>10\%$, foreign sum
  $>1.25$ cores in any window; overall foreign $>0.5$ core or sibling $>5\%$;
  measuring thread `/proc/thread-self/schedstat` wait $>1\%$).
- **Primary metric**: Median paired speedup (`baseline_ns / candidate_ns`) with
  10,000-resample 95% bootstrap percentile interval via `benchmarks/pairs.py` and
  `benchmarks/record.py`.
- **Verification before timing**: `make bench-hypot && python3 -B benchmarks/hypot.py --check`
  must pass on a clean committed jj revision before running any confirmatory suite.
