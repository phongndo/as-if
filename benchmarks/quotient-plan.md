# Exact quotient filters on one CPU core

## Questions

1. How fast is `RN(x / RN(y-x)) > 0.5` after the
   [signed fusion](../docs/difference.md)? The primary comparison is
   `stock` versus `fused`, binary32 and binary64, 2,048 elements in
   ordinary input ranges. Also pair `wide` (replace the division only)
   directly with `fused` to isolate the effect of absorbing the subtraction.
2. For `RN(x / y) > c`, how do the [general rules](../docs/divide.md)
   compare with optimized vector division? Compare literal `0.5` using
   `wide` and same-precision `0.3` using `mixed` with `stock` at each
   precision. Include `0.3` and `0.7` in double after a rounded float
   quotient. These are filter loops with independent input pairs; see
   [NMS](nms-plan.md) for the costs within an application.
3. With a binary64 parameter shared by the row, is it worth checking
   the exponents separately? Compare the `group` residual implementation
   with matched masked AVX-512 `simd` division. For float also separate
   the change in comparison precision (`floored`).

All other comparisons are secondary. Report every combination, including
short rows, slow paths and regressions. Do not pool seeds, layouts or
precisions or choose a pass from the results.

## Implementation

Use the pinned Linux x86-64 Nix environment on z, Clang/LLVM 23.1.5,
one 9950X logical CPU (11), masked exceptions, nearest-even and gradual
underflow. Use `-O3 -march=native -fno-fast-math -ffp-contract=off
-fno-math-errno -fno-lto -fPIC`, C11 and C++20. The [build](../experiments/divide/targets.mk)
feeds the same optimized IR from [13 loops](../experiments/divide/filters.c)
to `opt -verify-each -passes='function(PASS),default<O3>'`, then
`llc -O3 -relocation-model=pic -filetype=obj`. Keep the target attributes
from Clang. Prefix the symbols after code generation. No interprocedural
specialization by the timing code. Check for vector division in the
stock functions, its removal where applicable, fused instructions and
remaining standalone subtraction. Record code sizes and hashes.

| Method | Literal pass | Runtime parameter |
|---|---|---|
| `stock` | `no-op-function` | Original quotient and comparison in double |
| `wide` | `as-if-divide` | Double midpoint product for float input |
| `split` | `as-if-divide-fma` | Split scaling, FMA residual |
| `mixed` | `as-if-divide-bits` | Residual with exponent subtraction |
| `fused` | `as-if-divide-difference` | — |
| `floor` | — | Float division and comparison with floored threshold |
| `checked` | — | Test all divisor magnitudes before using the simpler residual loop; on failure use per-lane `mixed` |
| `simd` | — | Masked AVX-512 original |
| `floored` | — | Masked AVX-512 `floor` |
| `group` | — | Check each active group of 16 floats or 8 doubles. Use the residual on success, division on failure, and the floored cutoff for float |

The [runtime loops](../experiments/divide/runtime.cpp) include threshold
setup and dispatch in every call. `split`, `mixed` and `checked` first
test for the power rule. The [masked loops](../experiments/divide/simd.c)
have their own setup. Revert to the source for unsupported parameters.
The observable is one byte per ordered comparison. Flags and NaN payloads
are outside the contract.

## Inputs and controls

Use the exact matrix in [quotient.py](quotient.py), seeds 11, 29 and 47,
with [deterministic inputs](quotient.c). For the ordinary inputs, choose
signs independently and magnitudes in `[1/8, 2)`. Default length 2,048,
cache-line aligned. `half` and `one` are literal cutoffs. `decimal3`
uses the input precision's nearest representation of `0.3`; `ext` and
`rpn` compare the promoted float quotient with binary64 `0.3` and `0.7`.
`dh`, `du` use the rounded difference at half and one, `dext` at the
first binary64 value above half, comparing after promotion. `row`,
`proposal`, `halfr`, `unit` and `fallback` pass `0.3`, `0.7`, `0.5`,
`1` and the least positive binary64 subnormal at runtime.

| Suite | Cases | Comparisons per layout and seed, float + double |
|---|---|---:|
| `power` | `half`, `one`: stock → wide | 2 + 2 |
| `decimal` | `decimal3`, `ext`, `rpn`: stock → wide, split, mixed; double omits wide and promotions | 9 + 2 |
| `difference` | `dh`, `du`, `dext`: stock → fused, stock → wide, wide → fused; no double `dext` | 9 + 6 |
| `runtime` | `row`, float `proposal`: stock → split, mixed, checked, simd; simd → group. Float also stock → floor, wide; simd → floored; floored → group. `halfr`, `unit`, `fallback`: stock → mixed | 21 + 8 |
| `near` | Probe within two encoding steps of a rounded boundary product | 5 + 4 |
| `mixed` | All 32 × 32 edge pairs, then unrestricted and boundary words | 5 + 4 |
| `tiny` | Signed zeros, subnormals and the first normal binade from random low bits | 5 + 4 |
| `size` | 7, 257 and 65,539 ordinary pairs, each input offset by one element, output by three bytes | 15 + 12 |
| `stream` | 8,388,608 ordinary pairs | 5 + 4 |

The last five suites use `half` stock → wide, `decimal3` stock → mixed
(float also stock → wide), `dh` stock → fused, and `row` simd → group.
Build both link orders, reversing the eight objects. Run the full matrix
untimed. Use an independent integer implementation of subtraction and
quotient rounding, promotion and comparison. Test read-only inputs,
guard pages on both sides, output canaries, zero lengths, tails and
threshold boundaries in [quotient_check.py](quotient_check.py). For
each supported scaling displacement include complete vectors with
divisors below the split point, at the split and above it, plus mixed
groups. Probe both signs within two words of the rounded product.

## Procedure

```sh
make check replay divide-native difference-native
make bench-quotient
python3 -B benchmarks/quotient.py --suite difference --cpu 11 --out DIR
```

Run each of the nine suites serially with a clean recorded revision and
a fresh directory. Follow the [paired protocol and host exclusions](README.md).
Measure `CLOCK_MONOTONIC_RAW` across repeated indirect calls, including
stores and tails. Exclude input generation, checking and hashing. Warm up,
calibrate the faster arm to at least 0.5 ms, use the same repeat count
in both arms, and collect 30 randomized paired blocks per comparison.
Require reference SHA-256 output digests after each arm and unchanged
inputs after each comparison. Record time per element and median paired
speedup with a 95% interval from 10,000 block resamples. Retain the
732 comparisons (21,960 pairs) and record any exclusions.
