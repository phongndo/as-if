# Pre-Registered Confirmatory Plan: `as-if-explog` LLVM 23 Pass

## Goal

Measure the Zen 5 speedup of the LLVM 23 `as-if-explog` pass
(`AsIf.MonotoneCompare` + certified 106-bit double-double preimages in
`llvm/ExpLog.h`) on unmodified strict-IEEE C threshold loops under
`-O3 -fno-fast-math -ffp-contract=off -fno-math-errno -march=native` against:

1. Stock Clang 23 (`opt -passes="default<O3>"`)
2. Explicit glibc 2.44 AVX-512 `libmvec` (`_ZGVeN16v_expf`, `_ZGVeN16v_logf`,
   `_ZGVeN8v_exp`, `_ZGVeN8v_log`)

## Protocol

- Host: `z` (AMD Ryzen 9 9950X, Zen 5, microcode `0xb404035`, Linux `6.18.67`,
  `amd-pstate-epp` `performance` governor).
- Pinning: single hardware thread CPU 11 (sibling 27), quiet host verified by
  `/proc/stat` and per-thread `schedstat` gates in `benchmarks/trial.py`.
- Link layouts: two shared-library link orders (`build/bench-explog.so`,
  `build/bench-explog-alt.so`).
- Seeds: `11`, `29`, `47`.
- Blocks: 30 paired A/B blocks per comparison (60 comparisons total, 1,800
  paired blocks).
- Verification: bit-for-bit SHA-256 output agreement between every baseline and
  candidate on every layout and seed, plus MXCSR invariant check (`0x1f80`).

## Workloads

| Workload | Size (`n`) | Baseline | Candidate |
| --- | ---: | --- | --- |
| `expf-gt05-4096` | 4,096 | `stock` | `asif_llvm` |
| `expf-gt05-4096-mvec` | 4,096 | `libmvec` | `asif_llvm` |
| `logf-gtneg1-4096` | 4,096 | `stock` | `asif_llvm` |
| `logf-gtneg1-4096-mvec` | 4,096 | `libmvec` | `asif_llvm` |
| `expf-gt05-65536` | 65,536 | `stock` | `asif_llvm` |
| `exp-f64-gt05-4096` | 4,096 | `stock` | `asif_llvm` |
| `exp-f64-gt05-4096-mvec` | 4,096 | `libmvec` | `asif_llvm` |
| `log-f64-gtneg1-4096` | 4,096 | `stock` | `asif_llvm` |
| `log-f64-gtneg1-4096-mvec` | 4,096 | `libmvec` | `asif_llvm` |
| `exp-f64-gt05-65536` | 65,536 | `stock` | `asif_llvm` |

## Negative / Honesty Controls

- Report `expf`/`logf`/`exp`/`log` inputs spanning normal, negative (for `log`
  NaN domain), and extreme exponents.
- Never drop `NaN` or negative-argument semantics; preserve exact IEEE-754
  ordered comparison outcomes.
