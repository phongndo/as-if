# Hypot & Spatial Radius-Query Confirmatory Results (Zen 5)

Confirmatory measurements following the pre-registered plan
[benchmarks/hypot-v2-plan.md](../benchmarks/hypot-v2-plan.md) at clean revision
`ba4367d03b0f2a9b4211950b5bd20b4982a91d5a` on machine `z` (AMD Ryzen 9 9950X,
Zen 5, CPU 11, SMT sibling 27, Linux `6.18.67`, microcode `0xb404035`,
`amd-pstate-epp` `performance`, Clang/LLVM `23.1.5`, glibc `2.44`, CORE-MATH
commit `df4d068f2408344133a0963b08b80ef6b0752fd2`).

Replay all **174 comparisons (5,220 paired blocks)** across 4 archives
(`benchmarks/evidence/hypot-{kernels,cr,llvm,spatial}.tar.gz`) and the
compile-time pass overhead archive (`benchmarks/evidence/passes-hypot.json.gz`):

```sh
python3 -B benchmarks/hypot_evidence.py --show
python3 -B benchmarks/passes.py --show benchmarks/evidence/passes-hypot.json.gz
```

Every paired comparison passed 100% SHA-256 bit-for-bit output equality, MXCSR
invariance (`0x1f80`), off-CPU `/proc/stat` limits, and `/proc/thread-self/schedstat`
wait limits (`< 1%`) across **both link layouts** (`bench-hypot.so`,
`bench-hypot-alt.so`) and **3 seeds** `(11, 29, 47)`. Ranges below span all 6
configurations (2 layouts × 3 seeds).

## 1. Verified AVX-512 Comparison Kernels (`hypot-kernels.tar.gz`)

Bitmask output (`uint16_t` for FP32 via ELF-proved 456-byte `as_if_hypotf_lt_row`,
`uint8_t` for FP64 via `as_if_hypot_lt_block8`), 100% bit-exact vs exact
IEEE-754 RN-even oracle:

| Workload | Baseline (ns/elem) | Candidate (ns/elem) | Paired Speedup |
|---|---:|---:|---:|
| `f32-4096-unif` (L1) | 1.9776–8.0502 | **0.0498–0.0565** | **35.07×–143.49×** |
| `f32-4096-near` (50% ±5 ULP, Sterbenz AVX-512) | 2.1476–7.8002 | **0.1295–0.1387** | **15.94×–56.55×** |
| `f32-65536-unif` (L2) | 6.7720–7.9186 | **0.0544–0.0562** | **120.50×–143.91×** |
| `f32-4194304-stream` (32 MiB) | 7.6992–7.9117 | **0.0806–0.0916** | **86.43×–95.83×** |
| `f64-4096-unif` (L1) | 2.8415–2.8462 | **0.1117–0.1134** | **25.09×–25.45×** |
| `f64-65536-unif` (L2) | 7.9232–8.0076 | **0.1118–0.1197** | **66.35×–71.65×** |
| `f64-2097152-stream` (32 MiB) | 9.2122–9.2457 | **0.1553–0.1774** | **52.14×–59.30×** |
| `f32-3d-4096` (3D `hypot3 < r`) | 0.2582–0.2616 | **0.0784–0.0799** | **3.26×–3.31×** |

Adding the branchless AVX-512 binary64 Sterbenz fallback for high-ambiguity
blocks crushed the adversarial `f32-4096-near` time from `0.81 ns/elem` down to
**`0.1295–0.1387 ns/elem`** (**`15.94×–56.55×`**) with zero rounding errors.

## 2. Correctly-Rounded AVX-512 `hypotf` & `hypot` vs CORE-MATH (`hypot-cr.tar.gz`)

Value computation (`out[i] = RN(√(x[i]² + y[i]²))`, **0 rounding errors** on
both FP32 and FP64 — bit-for-bit SHA-256 identical to CORE-MATH `cr_hypotf` /
`cr_hypot`):

| Workload | Baseline (ns/elem) | `as-if` CR AVX-512 (ns/elem) | Paired Speedup |
|---|---:|---:|---:|
| `coremath-cr-f32-4096-unif` (CORE-MATH `cr_hypotf`) | 2.9573–3.1473 | **0.1911–0.2013** | **14.74×–16.38×** |
| `coremath-cr-f32-4096-near` (CORE-MATH `cr_hypotf`) | 2.9627–3.1466 | **0.1888–0.1990** | **14.93×–16.65×** |
| `cr-f32-4096-unif` (glibc 2.44 `hypotf`) | 1.4399–1.6469 | **0.1877–0.2017** | **7.72×–8.71×** |
| `cr-f32-4096-near` (glibc 2.44 `hypotf`) | 1.5373–1.6468 | **0.1843–0.1974** | **7.99×–8.81×** |
| `coremath-cr-f64-4096-unif` (CORE-MATH `cr_hypot`) | 3.3021–3.3863 | **0.3394–0.3405** | **9.72×–9.94×** |
| `coremath-cr-f64-4096-near` (CORE-MATH `cr_hypot`) | 3.3000–3.3834 | **0.3401–0.3409** | **9.70×–9.94×** |

## 3. Compiler-Only LLVM 23 `as-if-hypot` Pass (`hypot-llvm.tar.gz`)

Identical portable C11 loops compiled with `-O3 -fno-fast-math -ffp-contract=off
-fno-math-errno -march=native` (zero manual SIMD; byte output `uint8_t[N]`):

| Workload | Stock Clang 23 (ns/elem) | `+ as-if-hypot` (ns/elem) | Paired Speedup |
|---|---:|---:|---:|
| `llvm-f32-4096-unif` | 1.6506–1.6540 | **0.1497–0.1502** | **11.01×–11.04×** |
| `llvm-f32-4096-near` (50% ±5 ULP) | 1.6506–1.6558 | **0.1496–0.1500** | **11.01×–11.06×** |
| `llvm-f32-65536-unif` | 1.5193–1.6542 | **0.1495–0.1499** | **10.16×–11.06×** |
| `llvm-f32-4096-runtime` (runtime `r`) | 1.6487–1.6570 | **0.1497–0.1507** | **11.00×–11.05×** |
| `llvm-f32-3d-4096` (3D `hypot3f`) | 3.0056–3.0082 | **0.4624–0.4666** | **6.45×–6.51×** |
| `llvm-f64-4096-unif` | 2.7359–2.7459 | **0.3712–0.5557** | **4.94×–7.40×** |
| `llvm-f64-65536-unif` | 7.8443–7.9007 | **0.3703–0.5533** | **14.20×–21.32×** |

**Compile-time pass overhead (`passes-hypot.json.gz`, 30 randomized paired runs)**:
`as-if-hypot` ran in **3.60 ms** median across 1,024 functions (128×8 copies,
`NoOpFunctionPass` 0.10 ms) = **28.1 µs/copy** (**9.38 µs/site**).

## 4. End-to-End 2D & 3D Spatial Radius-Query Neighbor Graphs (`hypot-spatial.tar.gz`)

Full end-to-end pipelines on $N = 16{,}384$ clustered points (grid build +
counting sort + cell scan + complete CSR neighbor-list construction, SHA-256
verified bit-for-bit across all 6.85M–8.15M output edges):

| Application Variant | Stock (ns/point) | Candidate (ns/point) | End-to-End Speedup |
|---|---:|---:|---:|
| `spatial-f32-16384-llvm` (2D, pass only, zero code change) | 4779.7–4837.8 | **2461.9–2526.8** | **1.91×–1.95×** |
| `spatial-f32-16384-avx512` (2D, boxless 2-FMA + `vpcompressd`) | 4700.7–4825.4 | **308.6–317.2** | **14.82×–15.50×** |
| `spatial-f64-16384-llvm` (2D, pass only, zero code change) | 10726.2–10850.6 | **2433.0–2492.1** | **4.34×–4.42×** |
| `spatial-f64-16384-avx512` (2D, boxless 2-FMA + `vpcompressd`) | 10725.6–10851.8 | **393.2–399.6** | **27.06×–27.53×** |
| `spatial-3d-f32-16384-llvm` (3D, pass only, zero code change) | 11797.3–11866.0 | **4358.4–4430.4** | **2.67×–2.72×** |
| `spatial-3d-f32-16384-avx512` (3D, 3-FMA + `vpcompressd`) | 11795.0–11854.3 | **682.0–728.9** | **16.18×–17.38×** |
| `spatial-3d-f64-16384-llvm` (3D, pass only, zero code change) | 11396.0–11714.9 | **4326.3–4441.4** | **2.62×–2.65×** |
| `spatial-3d-f64-16384-avx512` (3D, 3-FMA + `vpcompressd`) | 11394.1–11712.3 | **829.4–852.8** | **13.57×–13.87×** |

### Honest Analysis of the Scalar 2D FP32 Ceiling (`1.91×–1.95×`)

Replacing the branchless Sterbenz lowering on branch-conditioned scalar FP32
loops with the boxless 2-FMA fast path lifted `spatial-f32-16384-llvm` from
`1.25×` (`3850 ns/pt`) to **`1.91×–1.95×`** (`2490 ns/pt`) and
`spatial-f64-16384-llvm` from `3.20×` (`3400 ns/pt`) to **`4.34×–4.42×`**
(`2460 ns/pt`). Both scalar 2D LLVM variants converge to the exact same
**~2,460 ns/point branch-misprediction floor** of the unmodified C statement
`if (hypot(dx, dy) < r) neighbors[edges++] = sidx[q];` (~600 candidates/point ×
~35% unpredictable hit rate × ~15-cycle Zen 5 mispredict penalty). In 3D
(`8×8×8` cells, lower sphere/cube hit rate and slower 3-arg `hypot3`), the
unmodified compiler-only pass delivers **`2.67×–2.72×`** (FP32) and
**`2.62×–2.65×`** (FP64). Eliminating the conditional branch via AVX-512
`vpcompressd` breaks through the branch floor completely, delivering
**`14.8×–15.5×` (2D FP32)**, **`27.1×–27.5×` (2D FP64)**, **`16.2×–17.4×`
(3D FP32)**, and **`13.6×–13.9×` (3D FP64)**.

## 5. Non-Bit-Exact & External Real-World Controls (`glibc libmvec` & PyTorch 2.16.0+cpu)

### glibc 2.44 `libmvec` & scalar FP64 (recorded in archive manifests, $N = 4096$)

| Implementation | Exact RN Errors (of 4,096) | Reference Time (ns/elem) | Notes |
|---|---:|---:|---|
| glibc `libmvec` `_ZGVeN16vv_hypotf` + `< r` | **606 (14.8%)** | 0.112 | **2.0×–2.2× slower** than our bit-exact `0.050–0.056 ns` kernel |
| glibc `libmvec` `_ZGVeN8vv_hypot` + `< r` | **569 (13.9%)** | 0.253–0.261 | **2.2×–2.3× slower** than our bit-exact `0.112 ns` kernel |
| glibc `libmvec` `_ZGVeN16vv_hypotf` (value) | **606 (14.8%)** | 0.105–0.114 | Faster than CR (`0.19 ns`), but **14.8% wrong** |
| glibc `libmvec` `_ZGVeN8vv_hypot` (value) | **569 (13.9%)** | 0.253–0.302 | Faster than CR (`0.34 ns`), but **13.9% wrong** |
| glibc scalar `hypot(double, double)` | **26** (near-circle) | 2.665–2.715 | Not correctly rounded; **7.7× slower** than `as-if` CR (`0.34 ns`) |

### PyTorch 2.16.0+cpu External Control (`benchmarks/external_baselines.py`, single-threaded CPU 11)

`torch.hypot` (PyTorch 2.16.0+cpu ATen vectorized CPU kernel) passed all 4
Pythagorean tie checks, `hypot(+∞, NaN) = +∞`, `FLT_MAX`, and had 0 errors on
4,096 random inputs ($N = 65{,}536$, `OMP_NUM_THREADS=1`):

| Operation | PyTorch 2.16.0+cpu | `as-if` AVX-512 | Speedup | Exactness Contract |
|---|---:|---:|---:|---|
| `hypot(x, y)` FP32 value | 0.5318 ns/elem | **0.1860 ns/elem** | **2.86×** | Both 0/4096 errors, ties exact |
| `hypot(x, y)` FP64 value | 1.1539 ns/elem | **0.3457 ns/elem** | **3.34×** | Both 0/4096 errors, ties exact |
| `hypot(x, y) < 1.0` FP32 | 0.7833 ns/elem | **0.0556 ns/elem** | **14.08×** | Both bit-exact |
| `hypot(x, y) < 1.0` FP64 | 1.4025 ns/elem | **0.1198 ns/elem** | **11.71×** | Both bit-exact |
| 2D Radius Query ($N = 4{,}096$, $r = 0.05$) | 39.94 ms (`torch.cdist`, $O(N^2)$) | **0.744 ms** (spatial grid, $O(N)$) | **53.7×** | `torch.cdist` missed 2/433,672 boundary edges (GEMM precision loss) |

## 6. Negative Result Retained: Zen 5 Hardware FP Division

Exploratory probes on Zen 5 measured hardware `vdivps` at `0.0286 ns/elem` and
`vdivpd` at `0.0920 ns/elem` (already near L1 bandwidth). Guarded 3-op FMA
Markstein division did not achieve a meaningful throughput win over Zen 5's
hardware divider and was not pursued further.
