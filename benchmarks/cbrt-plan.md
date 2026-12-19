# Pre-registered Confirmatory Plan: `cbrt` (AVX-512 CR `cbrtf` & LLVM `as-if-cbrt`)

This plan freezes the inputs, baselines, and acceptance gates for the
confirmatory `cbrt` study on host `z` (AMD Ryzen 9 9950X Zen 5, CPU 11),
archived to `benchmarks/evidence/cbrt.tar.gz`.

## Benchmarks (`benchmarks/cbrt.py`)

1. **Correctly-rounded `cbrtf` value** (0 rounding errors across all $2^{32}$ binary32
   bit patterns, verified exhaustively against CORE-MATH `cr_cbrtf` and the exact
   integer midpoint spec in `AsIf/Float/Cbrt.lean`):
   - `coremath-cr-cbrtf-{4096,65536,4194304-stream}`: CORE-MATH `cr_cbrtf`
     (commit `df4d068f2408344133a0963b08b80ef6b0752fd2`) vs `as_if_cbrtf_row`
     (pure 16-wide FP32 AVX-512 TwoProd + Halley).
   - `glibc-cr-cbrtf-4096`: glibc 2.44 scalar `cbrtf` vs `as_if_cbrtf_row`.
   - Non-bit-exact control: glibc 2.44 `libmvec` `_ZGVeN16v_cbrtf` throughput and
     rounding error count (~35.3% of all $2^{32}$ inputs misrounded), and glibc 2.44
     scalar `cbrt(double)` rounding error count (~50.8% misrounded).

2. **LLVM 23 `as-if-cbrt` comparison elimination** (zero source changes;
   `-O3 -fno-fast-math -ffp-contract=off -fno-math-errno`):
   - `llvm-cbrtf-lt2-{4096,65536}` (`cbrtf(x) < 2.0f`),
   - `llvm-cbrtf-ltneg-4096` (`cbrtf(x) < -1.5f`),
   - `llvm-cbrt-f64-lt3-{4096,65536}` (`cbrt(x) < 3.0`).
   - Exactness contract: matches IEEE-754-2019 correctly-rounded `cbrt`
     (`AsIf/Optimizations/CbrtCompare.lean`); documented discrepancy with
     glibc 2.44 `cbrt(double)` where glibc itself is non-monotonic (e.g. `cbrt(27.0) != 3.0`).

## Protocol

Two link layouts (`bench-cbrt.so`, `bench-cbrt-alt.so`), 3 seeds `{11, 29, 47}`,
CPU 11, schedstat + `/proc/stat` quiet-host gates, MXCSR invariance, and
bit-for-bit SHA-256 verification on every paired arm.
