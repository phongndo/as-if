# Formally Verified Exact `cbrt` Comparisons and Correctly-Rounded AVX-512 `cbrtf`

Cube roots (`cbrtf` / `cbrt`) serve as our second ubiquitous `libm` target,
demonstrating that the `AsIf.Float` + `AsIf.Optimizations` + LLVM 23 pass +
AVX-512 kernel methodology generalizes cleanly beyond `hypot`.

## 1. Real-World Accuracy Audit on Host `z` (glibc 2.44 & `libmvec`)

Before optimizing, we audited glibc 2.44 and `libmvec` against CORE-MATH
(`cr_cbrtf` / `cr_cbrt`, commit `df4d068f2408344133a0963b08b80ef6b0752fd2`) and
exact integer cube midpoints:
- **glibc 2.44 `libmvec` `_ZGVeN16v_cbrtf`**: across all $2^{32} = 4{,}294{,}967{,}296$
  binary32 bit patterns, `libmvec` produces **1,518,074,730 rounding errors
  (35.3454%)**.
- **glibc 2.44 scalar `cbrt(double)`**: misrounds **2,080 / 4,096 (50.8%)** of
  random binary64 inputs, is **non-monotonic** near $27.0$, and fails on the
  exact cube $27.0$ (`cbrt(27.0) = 0x4008000000000001 = 3.0 + 1 ulp`).
- **glibc 2.44 scalar `cbrtf(float)`**: 0 errors across all $2^{32}$ binary32
  bit patterns, but runs at ~2.45 ns/elem.

## 2. ISA-Independent Lean Formalization (`AsIf/Float/Cbrt.lean`, `AsIf/Optimizations/CbrtCompare.lean`)

[AsIf/Float/Cbrt.lean](../AsIf/Float/Cbrt.lean) defines IEEE-754-2019 §9.2.1
`cbrt(x)` on any binary interchange `Format` purely via integer comparisons
against cubed arithmetic midpoints `midpoint8 f.n i = (value f.n i + value f.n (i+1))³`
versus `8 * value f.n x * 2^(2*f.q)`, and proves:
- **`no_tie`**: **no binary floating-point input in any `Format` ever lands on
  an exact arithmetic midpoint of `cbrt`** (the odd factor `(2m + 1)³` exceeds
  `2·f.n - 1` for normal midpoints, and subnormal midpoints are odd while
  `8 * cubeRadicand` is divisible by 8).
- **`mag_lt_inf`**: `cbrt` never overflows on any finite input (`mag f x < f.inf`).
- **`mag_correct`**, **`mag_mono`**, **`mag_optimal`** (strict optimality with
  no tie branch).

[AsIf/Optimizations/CbrtCompare.lean](../AsIf/Optimizations/CbrtCompare.lean)
proves exact monotone preimage elimination (`cut f k`) across **all** IEEE-754
bit patterns (`NaN`, `±∞`, `±0`, subnormals, positive/negative/huge thresholds)
for all ordered and unordered predicates (`cbrt_lt_{pos,zero,neg}`,
`cbrt_le_{pos,zero,neg}`, `cbrt_gt_{pos,zero,neg}`, `cbrt_ge_{pos,zero,neg}`,
`cbrt_ord_inf`, `cbrt_is_nan_iff`). Every comparison `cbrt(x) <cmp> C` collapses
with zero rounding ambiguity to a **single `fcmp`** on `x`.

## 3. LLVM 23 Compiler Pass (`as-if-cbrt`)

[llvm/Cbrt.h](../llvm/Cbrt.h) (registered as `as-if-cbrt` in
[llvm/AsIf.cpp](../llvm/AsIf.cpp)) computes exact `cut(f, k)` in 256-bit `APInt`
integer arithmetic (zero host floating-point rounding) and reuses `emit()` to
handle all 16 `FCmpInst` predicates for both `cbrtf` and `cbrt`, enforcing
strict refusal guards (errno, `nobuiltin`, `strictfp`, fast-math flags,
non-IEEE denormals, multi-use, runtime thresholds, `!fpmath`).
- Validated by FileCheck positive & refusal controls (`make cbrt-ir`,
  [tests/llvm/cbrt.ll](../tests/llvm/cbrt.ll)) and Zen 5 native differential
  testing (`make cbrt-native`, [tests/llvm/cbrt_native.c](../tests/llvm/cbrt_native.c):
  **4,903,750 comparisons verified with 0 mismatches** against exact 128/256-bit
  integer cube midpoints).
- **Contract note**: `as-if-cbrt` preserves the IEEE-754-2019 correctly-rounded
  `cbrt` specification (satisfied by CORE-MATH `cr_cbrtf`/`cr_cbrt` and glibc
  `cbrtf`, but NOT by glibc 2.44 `cbrt(double)` near misrounded boundaries such
  as `27.0`).

## 4. Pure 16-Wide FP32 AVX-512 Correctly-Rounded `cbrtf` (`kernels/x86_64/cbrt.h`)

Instead of widening to binary64 (8 lanes/ZMM) or dividing, `as_if_cbrtf_row`
operates entirely in **16-wide binary32 (`__m512`)** with zero divisions, zero
memory table loads, and zero halfway-tie correction branches:
1. Detect specials (`±0`, subnormals, `±∞`, `NaN`) across all 16 lanes in one
   unsigned compare (`((u << 1) - (1 << 24)) >= (0xfe << 24)`).
2. Split biased exponent `e + 2 = 3q + r` via exact integer multiply-shift
   `q = ((e + 2) * 43691) >> 17`, forming exact binary32 `X = 2^r · z ∈ [1, 8)`.
3. Evaluate a degree-6 Chebyshev Estrin seed `yz ≈ z^(1/3)` (~21.9 bits) and
   multiply by in-register `vpermps(r, {1, 2^(1/3), 2^(2/3)})` to obtain
   `y ≈ ∛X ∈ [1, 2)`.
4. Compute exact residual `res = y³ - X` to 47+ bits in pure FP32 using
   `TwoProd` FMAs and Sterbenz cancellation (`y3_hi - X` is exact).
5. Apply one cubic Halley step via `vrcp14ps` + 1 NR step for `inv ≈ 1/(3y²)`
   (`res_h = fma(3y · δ₁, δ₁, res)`, `yf = fnma(res_h, inv, y)`), eliminating
   the 7 quadratic-error misses observed with first-order Newton alone.
6. Restore sign and exact `2^(q - 43)` via integer exponent addition + sign OR.

**Exhaustive verification**: `0` rounding errors across **all $2^{32} =
4{,}294{,}967{,}296$ binary32 bit patterns** against CORE-MATH `cr_cbrtf`
(and clean under ASan + UBSan; quick suite wired into `make cbrt`, full sweep
in `make cbrt-all`).

## 5. Confirmatory Zen 5 Results (`benchmarks/evidence/cbrt.tar.gz`)

Pre-registered in [benchmarks/cbrt-plan.md](../benchmarks/cbrt-plan.md),
measured at clean revision `ba4367d03b0f2a9b4211950b5bd20b4982a91d5a` on quiet
CPU 11 (2 link layouts × 3 seeds = **54 comparisons, 1,620 paired blocks**,
100% SHA-256 bit-for-bit verified). Replay via:

```sh
python3 -B benchmarks/cbrt_evidence.py --show
```

| Workload | Baseline (ns/elem) | Candidate (ns/elem) | Paired Speedup |
|---|---:|---:|---:|
| `coremath-cr-cbrtf-4096` (CORE-MATH `cr_cbrtf` vs AVX-512 CR) | 2.2898–2.3308 | **0.1888–0.1892** | **12.13×–12.34×** |
| `glibc-cr-cbrtf-4096` (glibc 2.44 `cbrtf` vs AVX-512 CR) | 2.4348–2.4871 | **0.1888–0.1891** | **12.89×–13.17×** |
| `coremath-cr-cbrtf-65536` (L2) | 2.3149–2.3329 | **0.1890–0.1892** | **12.25×–12.36×** |
| `coremath-cr-cbrtf-4194304-stream` (16 MiB) | 2.3147–2.3208 | **0.1941–0.1952** | **11.88×–11.95×** |
| `llvm-cbrtf-lt2-4096` (`as-if-cbrt`, zero code change) | 2.5772–2.6183 | **0.0148–0.0171** | **151.17×–177.19×** |
| `llvm-cbrtf-lt2-65536` (`as-if-cbrt`, L2) | 2.6015–2.6178 | **0.0241–0.0243** | **106.92×–108.03×** |
| `llvm-cbrtf-ltneg-4096` (`cbrtf(x) < -1.5f`) | 2.5787–2.6207 | **0.0148–0.0172** | **149.62×–176.84×** |
| `llvm-cbrt-f64-lt3-4096` (`cbrt(x) < 3.0`) | 6.5292–6.5431 | **0.0255–0.0283** | **230.61×–256.49×** |
| `llvm-cbrt-f64-lt3-65536` (`cbrt(x) < 3.0`, L2) | 6.5380–6.5412 | **0.0410–0.0448** | **145.82×–159.41×** |

- **Non-bit-exact control**: `libmvec` `_ZGVeN16v_cbrtf` runs at `0.1206 ns/elem`
  but misrounds **1,389 / 4,096 (33.9%)** of inputs (**35.35%** across all $2^{32}$).
- **Compile-time pass overhead (`passes-hypot.json.gz`)**: `as-if-cbrt` ran in
  **0.60 ms** median across 768 functions (256×3 copies, `NoOpFunctionPass`
  0.10 ms) = **2.3 µs/copy** (**0.78 µs/site**).

## Scope Boundaries

- **Mathematically proved in Lean**: `AsIf/Float/Cbrt.lean` (`no_tie`, `mag_lt_inf`,
  `mag_correct`, `mag_optimal`) and `AsIf/Optimizations/CbrtCompare.lean` (all
  ordered/unordered preimage theorems).
- **Exhaustively verified on hardware across all $2^{32}$ inputs (not ELF-proved)**:
  `kernels/x86_64/cbrt.h` (`as_if_cbrtf_row`), and differentially tested C++
  pass `llvm/Cbrt.h` (`as-if-cbrt`).
