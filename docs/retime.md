# Do the x86 timings repeat?

[Benchmark protocol](../benchmarks/README.md) · [Plan](../benchmarks/retime-plan.md) · [Portfolio](optimization-portfolio.md)

The root filters, the late inverse root and the one-FMA BF16 kernels were each
timed in one session per suite. All 18 suites were run again on the same Ryzen 9
9950X on 2026-12-21, at `11d8b909`. The plan was committed first. Every session
passed the host limits on the first attempt.

**The three primary results repeat. Several other ratios do not**, although the
machine code of the root and BF16 kernels is the same byte for byte.

## Primary comparisons

Each range spans the six medians from three seeds and two link orders.
For each seed and order the speedup is the [median of paired
ratios](../benchmarks/pairs.py) within one session. Dividing the
endpoints of the time ranges loses the pairing. The inverse-root
comparison targets `RN(1/RN(√x))`, including the intermediate rounding.
The BF16 baseline is the earlier compiler pass. The [handwritten paired
two-FMA kernel](bfone-results.md#primary-comparison) is faster in both sessions.

| Study | Baseline → candidate now, ns per element | Archived ratio | Ratio now |
|---|---:|---:|---:|
| [`sqrt(x) < y`](root.md), binary32, 2,048 | 0.0542–0.0558 → 0.0269–0.0271 | 2.003–2.056 | 2.004–2.036 |
| [`1/√x`](staged-root.md), late pass against Clang, 4,096 | 0.0816–0.0899 → 0.0665–0.0688 | 1.246–1.384 | 1.232–1.307 |
| [BF16 FMA](bfone-results.md), packed one-FMA against round-to-odd, 4,096 | 0.0728–0.0735 → 0.0459–0.0461 | 1.581–1.591 | 1.575–1.600 |

## What moved

| Study | Comparisons | Ranges that no longer overlap | Changed between faster, slower and mixed |
|---|---:|---:|---:|
| Root filters | 64 | 21 | 4 |
| Late inverse root | 27 | 1 | 2 |
| One-FMA BF16 | 134 | 14 | 7 |

The changes that matter for a claim:

| Case | Archived ratio | Ratio now | Cause |
|---|---:|---:|---|
| `sqrt(x) < c`, literal, binary32, 2,048 | 3.166–3.416 | 3.000–3.009 | The fold takes 0.0178 ns, not 0.0156–0.0169. The root loop is unchanged |
| Same, binary64 | 4.392–4.663 | 4.090–4.231 | The same |
| Same, binary32, 8,388,608 | 1.008–1.035 | 0.983–0.994 | A small gain is now a small loss |
| `sqrt(x) < y` near a rounding boundary, binary32 | 2.199–2.233 | 1.887–2.026 | The fold is slower |
| BF16, 257 elements, against `pair` | 1.448–1.463 | 0.898–1.440 | One link order, see below |
| BF16, 16,777,216 elements, against round-to-odd | 1.061–1.069 | 1.021–1.025 | Both arms are slower |
| BF16, `zen_clean` against `zen_test`, mixed inputs | 0.986–1.011 | 0.958–0.983 | The midpoint test now loses |

In the alternate link order the packed kernel took 0.075–0.076 ns per element at 257
elements for all three seeds. The other order took 0.048–0.049, and the archive
0.047–0.048 in both. At 17 elements two baselines were slow for a whole cell: `pair`
took 0.303 ns instead of 0.150, and `zen_pack` 0.842 instead of 0.125. The time was
steady over the blocks of each cell, so its bootstrap interval is narrow and does not
show the problem.

## What this means

* An interval inside one session does not cover the difference between sessions.
  Identical code moved by 13% at 2,048 elements and by much more on short rows.
* The cause was not investigated. Each suite is one process, so its buffers have one
  placement in memory. That is a candidate explanation, not a finding.
* Quote a ratio with its session, or give the range over both. A gain below about 15%
  from one session of these drivers needs a second one.

## Limits

* One CPU. This says nothing about another machine.
* The late inverse-root library is not the archived one. The pass now
  [records a need for 512-bit registers](compiler-audit.md), and the timer's input
  generator was changed. The symbol sizes of the kernels are the same.
* Two sessions show that ratios move. They do not measure how far.

## Reproduction

```sh
python3 -B benchmarks/retime.py --show
python3 -B benchmarks/record.py benchmarks/evidence/retime-root-literal.tar.gz --show
```

The [reader](../benchmarks/retime.py) compares
`benchmarks/evidence/retime-*.tar.gz` with the original manifests. It
checks the CPU model name, microcode, compiler, input and output hashes
and unit counts. It validates the repeat archives. Use `make evidence`
to check the original archives too. Matching these fields cannot establish
the identity of the physical host or the instructions that ran.
