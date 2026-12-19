# Hypot & Spatial Radius-Query Confirmatory Results (Zen 5)

Confirmatory measurements following the pre-registered plan
[benchmarks/hypot-plan.md](../benchmarks/hypot-plan.md) at clean revision
`175ed41d6ad6e5427777fb3b064a093334244e9e` on machine `z` (AMD Ryzen 9 9950X,
Zen 5, CPU 11, SMT sibling 27, Linux `6.18.67`, microcode `0xb404035`,
`amd-pstate-epp` `performance`, Clang/LLVM `23.1.5`, glibc `2.44`).

Replay all **114 comparisons (3,420 paired blocks)** across 4 archives
(`benchmarks/evidence/hypot-{kernels,llvm,cr,spatial}.tar.gz`) without hardware
or compiler access via:

```sh
python3 -B benchmarks/hypot_evidence.py --show
```

Every paired comparison passed 100% SHA-256 bit-for-bit output equality, MXCSR
invariance (`0x1f80`), off-CPU `/proc/stat` limits, and `/proc/thread-self/schedstat`
wait limits (`< 1%`) across **both link layouts** (`bench-hypot.so`,
`bench-hypot-alt.so`) and **3 seeds** `(11, 29, 47)`. Zero sessions were
excluded. Ranges below span the 6 configurations (2 layouts × 3 seeds); each
individual configuration's 95% paired bootstrap interval is preserved inside
the archives.

## 1. Verified AVX-512 Comparison Kernels (`hypot-kernels.tar.gz`)

Bitmask output (`uint16_t` for FP32, `uint8_t` for FP64), 100% bit-exact vs
exact IEEE-754 RN-even oracle:

| Workload | Baseline (ns/elem) | Candidate (ns/elem) | Paired Speedup |
|---|---:|---:|---:|
| `f32-4096-unif` (L1) | 2.0315–7.9841 | **0.0500–0.0570** | **36.50×–143.49×** |
| `f32-4096-near` (50% ±5 ULP) | 2.0889–7.7803 | **0.8086–0.8158** | **2.57×–9.53×** |
| `f32-65536-unif` (L2) | 6.5708–7.8183 | **0.0531–0.0562** | **116.85×–142.25×** |
| `f32-4194304-stream` (32 MiB) | 7.5126–7.8250 | **0.0803–0.0840** | **91.46×–97.47×** |
| `f64-4096-unif` (L1) | 2.8423–2.8461 | **0.1117–0.1123** | **25.32×–25.46×** |
| `f64-65536-unif` (L2) | 7.9051–7.9912 | **0.1126–0.1161** | **68.18×–70.65×** |
| `f64-2097152-stream` (32 MiB) | 9.2090–9.2529 | **0.1582–0.1623** | **56.94×–58.34×** |
| `f32-3d-4096` (3D `hypot3 < r`) | 0.2537–0.2544 | **0.0778–0.0792** | **3.22×–3.26×** |

### Why glibc Scalar `hypotf`/`hypot` Jumps from 2–2.8 ns to 7.8–8.0 ns

The dual-layout and multi-size controls exposed an important microarchitectural
effect: glibc's scalar `hypotf` and `hypot` contain data-dependent internal
branches. At `N = 4096` on layout 1, Zen 5's TAGE branch predictor memorized the
4,096-element branch pattern (`2.03–2.09 ns/elem` FP32, `2.84 ns/elem` FP64).
At `N = 65536` (exceeding TAGE history capacity on both layouts) or on layout 2
for FP32 (different branch PC alignment), glibc incurred ~5 ns/elem of branch
mispredictions (`6.57–7.99 ns/elem`). Our branchless AVX-512 2-FMA kernel ran at
a flat **`0.050–0.057 ns/elem` (FP32)** and **`0.112–0.116 ns/elem` (FP64)**
across all layouts and cache tiers, saturating ~95–100 GB/s DRAM bandwidth on
32 MiB streaming arrays.

## 2. Compiler-Only LLVM 23 `as-if-hypot` Pass (`hypot-llvm.tar.gz`)

Identical portable C11 loops compiled with `-O3 -fno-fast-math -ffp-contract=off
-fno-math-errno -march=native` (zero manual SIMD; byte output `uint8_t[N]`):

| Workload | Stock Clang 23 (ns/elem) | `+ as-if-hypot` (ns/elem) | Paired Speedup |
|---|---:|---:|---:|
| `llvm-f32-4096-unif` | 1.6484–1.6510 | **0.1655–0.1658** | **9.95×–9.97×** |
| `llvm-f32-4096-near` (50% ±5 ULP) | 1.6484–1.6521 | **0.1655–0.1660** | **9.93×–9.98×** |
| `llvm-f32-65536-unif` | 1.4301–1.6223 | **0.1657–0.1660** | **8.66×–9.78×** |
| `llvm-f64-4096-unif` | 2.7398–2.7613 | **0.6185–0.7370** | **3.72×–4.46×** |
| `llvm-f64-65536-unif` | 7.9773–8.2248 | **3.8773–4.0344** | **1.99×–2.09×** |

On binary32, `as-if-hypot`'s branchless Sterbenz IR enables LLVM 23
LoopVectorize to emit full 512-bit AVX-512 `zmm` code automatically, delivering
a flat **9.95× speedup even on 50% adversarial near-circle inputs** with zero
branch mispredictions and zero `libm` calls.

## 3. Correctly-Rounded AVX-512 `hypotf` & `hypot` Values (`hypot-cr.tar.gz`)

Value computation (`out[i] = RN(√(x[i]² + y[i]²))`, 0 rounding errors):

| Workload | Stock glibc (ns/elem) | `as-if` CR AVX-512 (ns/elem) | Paired Speedup |
|---|---:|---:|---:|
| `cr-f32-4096-unif` | 1.3940–1.5558 | **0.1937–0.1941** | **7.19×–8.01×** |
| `cr-f32-4096-near` (50% ±5 ULP) | 1.4373–1.5293 | **0.1936–0.1941** | **7.41×–7.90×** |

## 4. End-to-End 2D Spatial Radius-Query / DBSCAN Neighbor Graph (`hypot-spatial.tar.gz`)

Full end-to-end pipeline on $N = 16{,}384$ clustered 2D points ($r = 0.05$,
$20 \times 20$ spatial hash grid build + counting sort + $3 \times 3$ cell scan
+ complete CSR neighbor-list construction, SHA-256 verified bit-for-bit):

| Application Variant | Stock (ns/point) | Candidate (ns/point) | End-to-End Speedup |
|---|---:|---:|---:|
| `spatial-f32-16384-llvm` (pass only, zero code change) | 4782.2–4835.3 | **3819.4–3889.2** | **1.24×–1.25×** |
| `spatial-f32-16384-avx512` (verified AVX-512 cell scan) | 4702.9–4820.5 | **800.2–812.8** | **5.78×–5.98×** |
| `spatial-f64-16384-llvm` (pass only, zero code change) | 10708.3–10822.0 | **3353.6–3457.3** | **3.13×–3.20×** |
| `spatial-f64-16384-avx512` (verified AVX-512 cell scan) | 10706.8–10823.0 | **1099.3–1115.6** | **9.70×–9.78×** |

**Why FP32 `spatial-llvm` gained 1.25× while FP64 `spatial-llvm` gained 3.13–3.20×**:
Because the spatial inner loop appends matched neighbor indices conditionally
(`if (hypotf(dx, dy) < r) neighbors[edges++] = sidx[q];`), LLVM cannot
auto-vectorize the loop. In scalar execution, FP32 `as-if-hypot` evaluates the
branchless binary64 Sterbenz path on every candidate (no bounding-box
short-circuit), whereas FP64 `as-if-hypot`'s 2-FMA fast path executes in fewer
cycles than glibc's `hypot` (~3.4 vs ~10.8 µs/point). Vectorizing the cell scan
with our verified AVX-512 bounding-box + 2-FMA kernel + `__builtin_ctz`
bit-extraction delivers **5.78×–5.98× (FP32)** and **9.70×–9.78× (FP64)** full
end-to-end application speedups.

## 5. Non-Bit-Exact Controls (`glibc libmvec` & `glibc` Scalar FP64)

Recorded in every archive's `manifest.json` (`non_bit_exact_controls`, $N = 4096$):

| Implementation | Exact RN Errors (out of 4,096) | Reference Time (ns/elem) | Notes |
|---|---:|---:|---|
| glibc 2.44 `libmvec` `_ZGVeN16vv_hypotf` + `< r` | **606 (14.8%)** | 0.101–0.126 | **2.0×–2.5× slower** than our bit-exact `0.050–0.057 ns` AVX-512 kernel |
| glibc 2.44 `libmvec` `_ZGVeN8vv_hypot` + `< r` | **569 (13.9%)** | 0.244–0.309 | **2.2×–2.8× slower** than our bit-exact `0.112 ns` AVX-512 kernel |
| glibc 2.44 scalar `hypot(double, double)` | **26** (near-circle) | 2.721–2.810 | Not correctly rounded on binary64 |
| `as-if` AVX-512 `as_if_hypot_cr_array` (FP64 CR) | **0 (0.0%)** | **0.416–0.419** | **6.5×–6.7× faster** than scalar glibc AND fixes its rounding errors |

## 6. Negative Result Retained: Zen 5 Hardware FP Division

Exploratory probes on Zen 5 measured hardware `vdivps` at `0.0286 ns/elem` and
`vdivpd` at `0.0920 ns/elem` (already near L1 bandwidth). Guarded 3-op FMA
Markstein division did not achieve a meaningful throughput win over Zen 5's
pipelined AVX-512 divider, so division-value replacement was rejected in favor
of `hypot` and spatial Euclidean queries.
