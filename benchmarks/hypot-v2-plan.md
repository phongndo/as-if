# Pre-registered Confirmatory Plan: `hypot` v2 (CORE-MATH, Sterbenz Near-Circle, Runtime `r`, 2D/3D Spatial)

This plan freezes the inputs, baselines, acceptance gates, and suites for the
v2 confirmatory benchmark run on host `z` (AMD Ryzen 9 9950X Zen 5, CPU 11),
using the paired-block harness (`benchmarks/trial.py`: 2 link layouts
`bench-hypot.so` / `bench-hypot-alt.so`, 3 seeds `{11, 29, 47}`, schedstat and
`/proc/stat` quiet-host gates, MXCSR invariance, bit-for-bit SHA-256 verification).

## Suites and Primary Claims

1. **`kernels`** (`benchmarks/evidence/hypot-kernels.tar.gz`):
   - `f32-4096-unif`, `f32-4096-near` (50% adversarial within ±5 ULPs of boundary,
     now using branchless AVX-512 binary64 Sterbenz path), `f32-65536-unif`,
     `f32-4194304-stream` — verified `as_if_hypotf_lt_row` (456 B ELF loop proved
     in `AsIf/X86/HypotLoop.lean`) vs glibc 2.44 scalar `hypotf`.
   - `f64-4096-unif`, `f64-65536-unif`, `f64-2097152-stream` — verified
     `as_if_hypot_lt_block8` vs glibc 2.44 scalar `hypot`.
   - `f32-3d-4096` — 3D AVX-512 3-FMA guarded `hypot3f < r` vs exact scalar double `sqrt`.
   - Primary target: `f32-4096-near < 0.15 ns/elem` with 0 bit mismatches.

2. **`cr`** (`benchmarks/evidence/hypot-cr.tar.gz`):
   - `coremath-cr-f32-4096-{unif,near}` — CORE-MATH `cr_hypotf` (commit
     `df4d068f2408344133a0963b08b80ef6b0752fd2`) vs `as_if_hypotf_cr_array`
     (calling ELF-proved `as_if_hypotf_cr_block8`).
   - `cr-f32-4096-{unif,near}` — glibc 2.44 scalar `hypotf` vs `as_if_hypotf_cr_array`.
   - `coremath-cr-f64-4096-{unif,near}` — CORE-MATH `cr_hypot` vs `as_if_hypot_cr_array`
     (100% bit-for-bit identical RN-even binary64).
   - Non-bit-exact controls recorded in manifest metadata: glibc `libmvec`
     `_ZGVeN16vv_hypotf` / `_ZGVeN8vv_hypot` speed and exact rounding error counts,
     and glibc scalar `hypot` near-circle rounding error count.

3. **`llvm`** (`benchmarks/evidence/hypot-llvm.tar.gz`):
   - `llvm-f32-4096-{unif,near}`, `llvm-f32-65536-unif`, `llvm-f32-4096-runtime`
     (runtime loop-invariant `r`), `llvm-f32-3d-4096` (`hypot3f`),
     `llvm-f64-4096-unif`, `llvm-f64-65536-unif`.
   - Identical portable C compiled with `-O3 -fno-fast-math -ffp-contract=off -fno-math-errno`
     with vs without `-passes=function(as-if-hypot)`.

4. **`spatial`** (`benchmarks/evidence/hypot-spatial.tar.gz`):
   - End-to-end 2D (`N = 16,384`, 20×20 grid, `r = 0.05`) and 3D (`N = 16,384`,
     8×8×8 grid, `r = 0.125`) CSR neighbor-graph construction (grid build + sort +
     query + CSR write), verified bit-for-bit by SHA-256 of the entire CSR graph
     (`offsets` + `neighbors`).
   - Arms: `stock` vs `llvm` (`as-if-hypot`, zero source changes) and `stock` vs
     `avx512` (boxless 2-FMA/3-FMA + `vpcompressd` compress-store).

5. **Compile-time pass overhead** (`benchmarks/evidence/passes-hypot.json.gz`):
   - `benchmarks/passes.py --study hypot_cbrt`: 30 randomized paired runs of
     `as-if-hypot` (128×8 = 1,024 functions) and `as-if-cbrt` (256×3 = 768 functions)
     vs `NoOpFunctionPass` via `opt -time-passes`.
