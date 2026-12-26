# The root and quotient folds on other CPUs

[Square roots](root.md) · [Quotients](divide.md) · [Intel plan](../benchmarks/folds-plan.md) · [Arm plan](../benchmarks/folds-arm-plan.md)

Most ratios in this repository come from one Zen 5 machine. Here the folds
`sqrt(x) < c` and `x / y > 1` run on other CPUs, against the loops that LLVM
23.1.5 emits without them. The rewrites themselves are proved elsewhere. This page
only asks whether they are faster.

| Primary comparison, 2,048 binary32 elements | `sqrt(x) < c` | `x / y > 1` |
|---|---:|---:|
| [Intel Skylake-SP](#intel-skylake-sp-one-shared-virtual-machine), 256-bit vectors | 2.117–2.199 | 1.495–2.666 |
| [Apple M4 Max](#apple-m4-max), NEON | 1.951–2.043 | 1.052–1.088 |

Ratios divide stock time by fold time. The root fold helped on both.
On the M4 at this length the quotient fold showed a small gain in
binary32 and a loss in binary64. Both hosts gave exploratory results.

## Intel Skylake-SP, one shared virtual machine

**Exploratory.** One run on 2026-12-21, on the host of a Colab T4 runtime: a Xeon at
2.00 GHz, family 6 model 85 stepping 3, with two logical CPUs. The kernel reported no
stolen time, but other load on the physical host cannot be excluded. Every number is
recomputed from the [record](../tests/colab/evidence/folds-intel.json.gz) by
`python3 -B tests/colab/folds.py show --detail`.

Stock time over fold time. Above 1 the fold is faster. Each range spans six medians
of 30 paired blocks: three seeds and two link orders.

| Elements | `sqrt(x) < c`, 256-bit | `sqrt(x) < c`, 512-bit | `x / y > 1`, 256-bit | `x / y > 1`, 512-bit |
|---|---:|---:|---:|---:|
| **binary32** | | | | |
| 7 | 1.167–1.256 | **0.918–0.962** | **0.773–1.043** | **0.777–0.918** |
| 17 | 1.203–1.264 | **0.957–1.188** | **0.875–1.126** | **0.787–1.188** |
| 257 | 1.788–2.234 | 2.768–5.151 | 1.336–2.132 | 1.822–3.160 |
| 2,048 (primary) | 2.117–2.199 | 4.110–5.686 | 1.495–2.666 | 2.479–4.460 |
| 65,539 | 1.925–2.194 | 3.091–3.819 | 1.173–1.629 | 1.569–1.737 |
| 8,388,608 | 1.066–1.130 | 1.138–1.197 | **0.981–0.994** | 1.009–1.016 |
| **binary64** | | | | |
| 7 | 2.261–2.604 | **0.984–1.644** | **0.979–1.416** | **0.892–0.934** |
| 17 | 2.502–3.023 | 1.744–4.061 | 1.037–1.573 | 1.103–2.092 |
| 257 | 4.067–4.437 | 4.815–8.764 | 1.803–3.075 | 2.678–4.423 |
| 2,048 | 4.288–4.412 | 6.445–10.754 | 1.857–3.115 | 5.793–6.007 |
| 65,539 | 3.502–4.362 | 4.192–4.881 | 1.443–1.728 | 1.760–2.059 |
| 8,388,608 | 1.546–1.735 | 1.712–1.812 | **0.984–0.998** | 1.014–1.032 |

Bold marks a range that reaches below 1.

- **Primary comparison.** With LLVM's default 256-bit vectors and 2,048 binary32
  elements in cache, both folds beat the stock loop in all six cells.
- **Losses.** In binary32 the quotient fold loses most blocks at 7 and at 17 elements,
  at both widths. In binary64 it loses at 7 with 512-bit vectors. On a stream of
  8,388,608 pairs it changes the time by at most about 3%, in either direction. With
  512-bit vectors the root fold also loses at 7 in binary32. LLVM uses 512-bit vectors
  here only when asked to.
- **An unexplained split.** At 2,048 binary32 pairs the quotient fold is much slower in
  two of the six cells of each width: ratios 1.495 and 1.575 against 2.499 to 2.666 at
  256 bits, and 2.479 and 2.692 against 4.344 to 4.460 at 512. Which cells are slow
  changes with the seed and link order. The cause was not looked for.
- **Noise.** Two copies of the stock loop differ by 0.978 to 1.002.

One session cannot support a claim of a small gain, by the
[protocol](../benchmarks/README.md). The ratios here should not be averaged with the
Zen 5 studies, which used other flags and binaries.

## Apple M4 Max

**Exploratory.** Two sessions ten minutes apart on 2026-12-21, two link orders each, on
a laptop in use by its owner. The one-minute load was at most 2.91 around every run, on
external power. Every number is recomputed from the
[record](../benchmarks/evidence/folds-m4.json.gz) by
`python3 -B benchmarks/folds_arm.py show benchmarks/evidence/folds-m4.json.gz`.

Each range spans twelve medians of 30 paired blocks: three seeds, two link orders and
both sessions.

| Elements | `sqrt(x) < c`, binary32 | `sqrt(x) < c`, binary64 | `x / y > 1`, binary32 | `x / y > 1`, binary64 |
|---|---:|---:|---:|---:|
| 7 | 1.124–1.537 | **0.972–1.111** | **0.833–1.122** | **0.768–0.936** |
| 17 | 1.302–1.426 | 1.709–1.795 | **0.840–0.845** | **0.786–0.879** |
| 257 | 1.972–2.081 | 1.868–1.963 | 1.003–1.026 | **0.823–1.017** |
| 2,048 (primary) | 1.951–2.043 | 1.864–1.981 | 1.052–1.088 | **0.793–0.804** |
| 65,539 | 1.924–1.978 | 1.848–1.907 | 1.021–1.047 | **0.887–0.903** |
| 8,388,608 | 1.928–1.996 | 1.861–1.936 | **0.983–1.041** | **0.869–0.886** |

- **Root.** The fold is about twice as fast from 257 elements on, also on a stream that
  does not fit in cache.
- **Quotient, binary32.** At the primary size the gain is 5 to 9%. Both
  sessions agree, but they share the same laptop, compiler and background
  activity constraints. At 17 elements the fold loses about 16%.
- **Quotient, binary64.** The fold loses at every size but one, by about 20% at 2,048.
  A cost model for this CPU should decline it.
- **Drift.** At 257 binary64 pairs the stock loop took 0.126–0.129 ns per pair in the
  first session and 0.150–0.155 in the second, with the same binary. The ratio moved
  from 0.823–0.837 to 0.991–1.017. The cause is unknown.
- **Noise.** Two copies of the stock loop differ by 0.991 to 1.006.

macOS offers no core pinning, so the scheduler chose the core. The record does not show
the energy mode, because this Mac names the setting differently from what the runner
looked for. Read by hand after the run, it was automatic, not low power, and the
settings files had last changed five days before.
