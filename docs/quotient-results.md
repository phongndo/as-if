# When replacing a division helped

On a single Ryzen 9 9950X core the strongest result for ordinary
same-precision data came from comparing `x/y` with **one**. A change
of sign and a magnitude comparison replaced vector division. At 2,048
pairs in cache this was 2.260–2.291× as fast for binary32 and 2.376–2.423×
for binary64. The [binary32 record](../benchmarks/evidence/quotient-power.tar.gz)
has short samples. In 136 of 180 blocks an arm fell below the planned
0.5 ms. Keep this limitation with the ratio.

The comparison with one was timed only at 2,048 pairs. The
[length study](../benchmarks/evidence/quotient-size.tar.gz) uses a
different threshold. For binary32 `x/y > 0.5` the gain is 1.922–1.950×
at 2,048 pairs, 1.025–1.181× at 257 and 1.041–1.104× at 65,539. At 7
pairs it is a loss, 0.784–0.786×, and a
[stream of 8,388,608 pairs](../benchmarks/evidence/quotient-stream.tar.gz)
gains nothing. For a [binary32 comparison with `0.3f`](../benchmarks/evidence/quotient-decimal.tar.gz),
a double-precision midpoint product took almost twice as long as division.

These are throughput measurements of complete comparison loops with
one byte of output per pair. Each range spans six separate medians
(three seeds, two link orders). Each speedup is the median of 30 paired
ratios, baseline time divided by candidate time. The [plan](../benchmarks/quotient-plan.md)
fixes the comparisons, inputs, procedure and defaults; [replay](#replay)
includes all individual intervals, text sizes and hashes.

## Absorbing a rounded subtraction

The primary test was `RN(x / RN(y-x)) > 0.5`. A
[signed FMA](difference.md) can remove both the subtraction and the
division. A useful control leaves `RN(y-x)` in place and only removes
the division by using the [power rule](divide.md).

| Input | Threshold | Stock ns/pair | Fused ns/pair | Stock / fused | Stock / power | Power / fused |
|---|---|---:|---:|---:|---:|---:|
| float | 0.5 | .0312–.0315 | .0224–.0229 | 1.362–1.401 | 1.422–1.432 | 0.970–0.985 |
| double | 0.5 | .0969–.0984 | .0487–.0501 | 1.935–2.016 | 1.858–2.017 | 0.981–1.041 |
| float | 1 | .0313–.0315 | .0223–.0227 | 1.388–1.406 | 1.672–1.680 | 0.828–0.839 |
| double | 1 | .0978–.0984 | .0516–.0523 | 1.871–1.902 | 1.864–2.121 | 0.880–1.001 |
| float promoted | next double above 0.5 | .0600–.0603 | .0243–.0244 | 2.469–2.474 | 2.458–2.615 | 0.941–1.004 |

Each ratio column uses its own pairing. For example the 95% paired
bootstrap intervals for double at 0.5 with seed 11 were [1.9996, 2.0184]
in the main layout and [1.9228, 1.9580] in the alternate layout for
stock / fused. They do not overlap, so a single interval understates the
uncertainty. Both methods beat the stock loop in every cell. Absorbing
the subtraction gave no consistent further benefit. In single precision
the simpler power rule won every direct trial at 0.5 and 1. The sign of
the FMA still needs to be selected using `x > y`. The [IoU application](nms.md)
has additional bounds that remove this selection.

## Comparing the quotient of two inputs

Same lengths, independently signed magnitudes in `[1/8,2)`. `wide` uses
a power-of-two scale where possible, otherwise an exact midpoint product
in binary64. `split` rescales either the numerator or denominator before
an FMA. `mixed` moves some exponent scaling to integer arithmetic. See
the [three derivations](divide.md).

| Input | Literal | Stock / wide | Stock / split | Stock / mixed |
|---|---|---:|---:|---:|
| float | 0.5 | 1.922–1.950 | — | — |
| double | 0.5 | 1.850–2.115 | — | — |
| float | 1 | 2.260–2.291 | — | — |
| double | 1 | 2.376–2.423 | — | — |
| float | `0.3f` | 0.506–0.508 | 1.022–1.041 | 0.948–0.972 |
| double | `0.3` | — | 1.435–1.474 | 1.302–1.340 |
| float promoted | `0.3` | 0.895–0.906 | 1.653–1.719 | 1.562–1.669 |
| float promoted | `0.7` | 0.886–0.904 | 1.545–1.743 | 1.605–1.669 |

With the binary32 `0.3f` threshold the stock loop took .0327–.0332
ns/pair against `wide` at .0644–.0654. Both inputs expand to double
in the latter loop. The original promoted case also has conversion
work: when comparing with `0.3` in double the stock loop took
.0590–.0592 ns/pair against `split` at .0344–.0357. Precision here
refers to the comparison; the float quotient always rounds first.

Two of these series have weaker timing.

* **Float `split` had not settled.** Its ratio rises by 13–33% from the first
  ten blocks to the last ten. For `0.3f` it goes from 0.91–0.92 to
  1.04–1.07, so the sign of the result depends on stopping at 30 blocks. The
  binary64 series are steady. The cause is unresolved.
* **Float comparison with one has short samples.** In 136 of its 180 blocks
  one arm ran below the planned 0.5 ms.

## One runtime threshold per row

These [handwritten loops](../experiments/divide/runtime.cpp) include all
setup costs and accept a double argument. At 0.5 and 1, `mixed` dispatches
to the power rule. Speedups over stock were **2.589–3.143×** and
**3.308–3.432×** for float, and **2.312–2.498×** and **2.309–2.529×**
for double. At the least positive double subnormal, the unsupported
case ran the original expression (0.999–1.000× and 0.979–1.007×).

| Baseline → candidate | Float, 0.3 | Float, 0.7 | Double, 0.3 |
|---|---:|---:|---:|
| Stock → floor the threshold, keep division | 1.759–1.768 | 1.757–1.769 | — |
| Stock → wide | 0.888–0.905 | 0.901–0.905 | — |
| Stock → split | 1.798–1.836 | 1.821–1.844 | 1.326–1.439 |
| Stock → mixed | 1.551–1.558 | 1.550–1.559 | 1.253–1.361 |
| Stock → check exponents in a separate pass | 1.582–1.605 | 1.583–1.607 | 1.192–1.265 |
| Stock → masked SIMD division | 0.821–0.876 | 0.821–0.876 | 0.940–0.990 |
| Masked division → masked group check and residual | 1.375–1.425 | 1.375–1.425 | 0.676–0.749 |
| Masked division → masked floored division | 1.979–2.027 | 1.981–2.027 | — |
| Masked floored division → masked group check and residual | 0.679–0.720 | 0.670–0.719 | — |

All ordinary divisors pass the per-group check. Even so, the
[masked residual](../experiments/divide/simd.c) lost against the
matched floored division in float and against division in double.
For float at 0.3, floored division took .0338–.0352 ns/pair, the
group method .0470–.0519. A group branch does not pay here once the
threshold conversion is out of the loop.

## Stress controls

Speedups against the unmodified compiled expression, holding the
length at 2,048 except for the last two columns. The `mixed` **inputs**
contain an edge grid and stress words; the `mixed` **method** denotes
the FMA with integer exponent adjustment.

| Input and rule | Near boundary | Mixed inputs | Tiny inputs | 7 pairs | 8,388,608 pairs |
|---|---:|---:|---:|---:|---:|
| Float, half power | 1.707–1.935 | 4.764–5.366 | 4.759–5.312 | 0.784–0.786 | 0.995–0.998 |
| Double, half power | 1.860–2.109 | 4.759–5.301 | 4.986–5.503 | 1.216–1.219 | 1.000–1.005 |
| Float, `0.3f` mixed | 0.968–0.971 | 1.392–1.738 | 2.869–2.880 | 0.436–0.475 | 0.920–0.932 |
| Double, `0.3` mixed | 1.286–1.313 | 2.550–2.746 | 3.054–3.378 | 0.694–0.700 | 0.987–0.996 |
| Float, fused difference at half | 1.385–1.392 | 4.680–4.883 | 4.875–5.229 | 1.090–1.093 | 0.951–0.963 |
| Double, fused difference at half | 2.000–2.028 | 5.030–5.353 | 6.519–6.650 | 1.746–1.750 | 0.995–0.998 |

Very small magnitudes can make division expensive. The deliberately
tiny cases give no estimate of how often that happens in real data.
The large streaming loops lost most or all of the benefit. For the
float difference test the stock loop went from roughly .031 ns/pair
to .121 and the candidate from .023 to .126. The seven-element rows
also have displaced input and output pointers. The archives include
257- and 65,539-element rows, the remaining `wide` controls and all
masked group comparisons.

## Build and checks

Revision `0a6cda2c16b75ce258dea2b6a4c18f6456761a0c` on z, CPU 11,
sibling 27, Linux 6.18.67, microcode `0xb404035`, Clang/LLVM 23.1.5.
The [build](../experiments/divide/targets.mk) uses the same vectorized
input IR for every literal method (SHA-256
`7a85963912335797257f8ea3734e180a690beaee6e96f8acd4697becfe6a5027`).
The table counts static instructions across **all 13 loops** in each
object. A method leaves unsupported cases alone. `fused` applies only
to differences; `wide` retains the double `0.3` division.

| Method | `.text` bytes | Divides | Fused instructions |
|---|---:|---:|---:|
| stock | 3,848 | 49 | 0 |
| wide | 5,104 | 2 | 0 |
| split | 5,504 | 0 | 14 |
| mixed | 5,696 | 0 | 14 |
| fused | 4,194 | 30 | 19 |

`make bench-quotient` checked 96,628 protected calls across both layouts,
the disassembly, and the actual inputs for all nine suites. A separate
`-O2 -fsanitize=undefined -fsanitize-trap=all` build of the C++ runtime
loops, C masked controls and integer oracle linked with the same five
literal objects passed another 48,314 protected calls.
The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
which [hides it from UBSan](compiler-audit.md).
These are
empirical checks. The Lean proofs cover the mathematical algorithms
and reflected fixture expressions, excluding the timing code, compiler
implementation, general loop translation and native execution.

## Replay

```sh
make evidence
python3 -B benchmarks/quotient_evidence.py --show
python3 -B benchmarks/record.py benchmarks/evidence/quotient-difference.tar.gz --show
```

The [study checker](../benchmarks/quotient_evidence.py) verifies the
revision, hardware, build hashes, compiler fixtures, 234 sets of input
and result hashes, every arm, length, seed and layout, and the paired
statistics. `record.py --show` gives times and 95% intervals for each
configuration. Use the [plan](../benchmarks/quotient-plan.md) for new
measurements. Three filter sessions were excluded before rerunning:
runtime once, size twice. The pinned thread spent 16.11%, 18.50% and
10.77% of one window runnable but waiting for the CPU, over the 1% limit.
No blocks from excluded sessions enter the results.
