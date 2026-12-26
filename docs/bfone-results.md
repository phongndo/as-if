# Exact BF16 FMA: row and compiler costs

On a Ryzen 9 9950X the paired LLVM lowering took **0.0455–0.0462 ns
per element** on warm rows of 4,096 ordinary triples. This project's
earlier exact pass took 0.0725–0.0730 ns, a paired ratio of
**1.5811–1.5905×**.

* The baseline is the project's own earlier pass. The best handwritten
  control, `zen_dual`, took 0.0407–0.0411 ns. The new pass runs at
  0.8832–0.8912 of its speed. `zen_dual` uses **two** directed FMAs per lane
  with the same pairing of inputs.
* In the [first session](../benchmarks/evidence/bfone-stream.tar.gz)
  the gain falls to 1.0614–1.0685× on 128 MiB streams. In the
  [repeat](../benchmarks/evidence/retime-bfone-stream.tar.gz) it falls
  to 1.021–1.025×. Rows of 3 and 17 elements lose.
* The elementwise one-FMA pass lost to the two-FMA pass. The faster
  lowering also changed the packing of adjacent inputs. Reducing the
  FMA count alone did not predict the winning implementation.

These are throughput figures for independent elements. They do not measure
dependent FMA latency or whole-model time.

## Primary comparison

The [plan](../benchmarks/bfone-plan.md) specifies `odd` versus `zen_clean`.
`odd` uses round-to-odd via two directed binary32 FMAs. `zen_clean`
applies `as-if-bfpack` to the stock vectorized Zen 5 loop, then one
InstCombine pass. Both implement nearest-even BF16 FMA with gradual
underflow. Both ran in each link order. See the [proofs and checks](bfone.md)
for numerical, NaN, LLVM and native evidence.

Use the [first hot run](../benchmarks/evidence/bfone-hot.tar.gz) for
the table below. In the [repeat](../benchmarks/evidence/retime-bfone-hot.tar.gz)
the same comparison gave 1.575–1.600×. For a stronger baseline, compare
`zen_clean` with the [paired two-FMA kernel](../experiments/odd/packed.c)
in both sessions. `zen_clean` loses every hot block against that kernel.

| Link | Seed | `odd` ns/element | `zen_clean` ns/element | Median ratio | Paired 95% interval |
|---|---:|---:|---:|---:|---:|
| main | 11 | 0.072462 | 0.045503 | 1.586971 | 1.583436–1.590684 |
| main | 29 | 0.072981 | 0.045946 | 1.587482 | 1.579256–1.592795 |
| main | 47 | 0.073014 | 0.046200 | 1.581107 | 1.572171–1.583802 |
| alt | 11 | 0.072939 | 0.045853 | 1.590502 | 1.589341–1.591848 |
| alt | 29 | 0.072928 | 0.045891 | 1.589087 | 1.583230–1.590541 |
| alt | 47 | 0.072959 | 0.045974 | 1.589980 | 1.584369–1.591000 |

The rest of the tables give **ranges over the six separate medians**.
A ratio is baseline time divided by candidate time within a paired
block; values below one mean a loss. Each interval above uses 10,000
bootstrap draws over 30 paired blocks. No multiple-comparison adjustment.

## What changed

| Suite | Baseline → candidate | Baseline ns/element | Candidate ns/element | Ratio |
|---|---|---:|---:|---:|
| hot | `odd` → `bfone` | 0.0726–0.0729 | 0.0909–0.0912 | 0.7982–0.8005 |
| hot | `bfone` → `zen_clean` | 0.0907–0.0912 | 0.0456–0.0463 | 1.9749–1.9889 |
| hot | `zen_late` → `zen_opt` | 0.0907–0.0909 | 0.0903–0.0906 | 1.0000–1.0065 |
| hot | `zen_late` → `zen_clean` | 0.0909–0.0913 | 0.0458–0.0462 | 1.9737–1.9849 |
| hot | `zen_opt` → `zen_clean` | 0.0904–0.0910 | 0.0457–0.0462 | 1.9658–1.9775 |
| hot | `pair` → `zen_clean` | 0.0637–0.0646 | 0.0458–0.0462 | 1.3801–1.4054 |
| hot | `integer` → `zen_clean` | 0.0661–0.0668 | 0.0457–0.0462 | 1.4342–1.4589 |
| hot | `screen` → `zen_clean` | 0.0721–0.0740 | 0.0459–0.0462 | 1.5668–1.6090 |
| hot | `zen_two` → `zen_clean` | 0.4657–0.4668 | 0.0451–0.0454 | 10.2651–10.3583 |
| hot | `zen_pack` → `zen_clean` | 0.0454–0.0458 | 0.0459–0.0461 | 0.9871–0.9976 |
| hot | `zen_test` → `zen_clean` | 0.0434–0.0453 | 0.0459–0.0461 | 0.9467–0.9849 |
| hot | `zen_dual` → `zen_clean` | 0.0407–0.0411 | 0.0459–0.0463 | 0.8832–0.8912 |
| hot | `pair` → `zen_dual` | 0.0638–0.0647 | 0.0407–0.0411 | 1.5699–1.5723 |
| hot | `zen_dual` → `zen_pack` | 0.0406–0.0411 | 0.0455–0.0459 | 0.8912–0.8970 |
| v3 | `v3_late` → `v3_opt` | 1.3376–1.3386 | 0.1832–0.1844 | 7.2680–7.3052 |
| v3 | `v3_opt` → `v3_clean` | 0.1830–0.1848 | 0.0845–0.0856 | 2.1440–2.1842 |
| v3 | `v3_vec` → `v3_clean` | 0.1818–0.1847 | 0.0846–0.0857 | 2.1338–2.1801 |
| v3 | `v3_two` → `v3_clean` | 1.1770–1.1786 | 0.0844–0.0854 | 13.7860–13.9398 |
| v3 | `v3_pack` → `v3_clean` | 0.0850–0.0858 | 0.0845–0.0857 | 0.9922–1.0135 |
| v3 | `v3_test` → `v3_clean` | 0.0658–0.0693 | 0.0848–0.0858 | 0.7662–0.8098 |
| v3 | `v3_clean` → `zen_clean` | 0.0851–0.0863 | 0.0454–0.0455 | 1.8711–1.8978 |

* `bfone` uses the earlier optimized loop as input, just like `odd`.
  On `znver5` the elementwise `late` and `opt` both vectorized. On
  `x86-64-v3` the same substitution before O3 (`opt`) let LLVM vectorize
  a loop that stayed scalar with late lowering. Both targets ran on
  the **same** processor. The 2.13–2.18× `v3_vec` comparison starts
  from identical forced-width IR on both sides.
* `pair`, `screen` and `integer` are the [earlier controls](odd.md#row-performance).
  `pack` uses the paired one-FMA rule unconditionally. `dual` pairs
  the same input lanes but selects the odd endpoint of two directed
  FMAs. `two` uses a binary64 product and Knuth TwoSum with odd rounding.
  The [paired controls](../experiments/odd/packed.c) and
  [TwoSum](../experiments/odd/twosum.c) are local implementations.
  Nothing here times CUDA or NVIDIA's implementation.

### Legalization and approximate controls

| Suite | Baseline → candidate | Baseline ns/element | Candidate ns/element | Ratio |
|---|---|---:|---:|---:|
| legal | `v3_stock` → `v3_opt` | 5.5758–5.5863 | 0.1831–0.1848 | 30.1810–30.4926 |
| legal | `v3_force` → `v3_vec` | 5.5399–5.5564 | 0.1833–0.1840 | 30.1656–30.2845 |
| legal | `v3_words` → `v3_clean` | 10.5576–10.5692 | 0.0843–0.0850 | 124.2753–125.2908 |
| legal | `zen_stock` → `zen_opt` | 0.7116–0.7123 | 0.0891–0.0897 | 7.9363–7.9907 |
| legal | `zen_stock` → `zen_clean` | 0.7118–0.7123 | 0.0452–0.0455 | 15.6632–15.7629 |
| legal | `zen_words` → `zen_clean` | 0.0459–0.0461 | 0.0459–0.0462 | 0.9952–1.0015 |
| legal | `single` → `zen_clean` | 0.0489–0.0500 | 0.0459–0.0461 | 1.0643–1.0835 |
| legal | `single` → `zen_test` | 0.0494–0.0502 | 0.0442–0.0451 | 1.1035–1.1212 |

`stock`, `force` and `single` can return different answers elsewhere.
Here all three signed inputs have magnitudes between 0.5 and 2; the
exact sum fits binary32. All timing arms had to match the integer oracle.

The 124–125× result isolates a [code generation failure](bfone.md#a-bf16-load-can-change-bits-even-with-an-integer-freeze).
Both inputs already contain the paired transformation. One additional
InstCombine step removed 48 conversion calls per 16-element iteration
on v3. The symbol shrank from 2,615 to 447 bytes. Both Zen versions
were already call-free (682 and 695 bytes). This outlier says little
about the arithmetic cost.

## When to check for halfway results

`test` first asks whether any low word in the block is `8000`. If
none is, a shift and addition suffice. The same repeated arrays may
allow the branch predictor to learn the decisions. `branch` uses
65,536 triples; all other rows here use 4,096. Counts include genuine
ties as well as wide results hiding a nonzero perturbation.

| Suite | Midpoint lanes | Wrong on gradual double rounding | Hit groups of 32 | `zen_pack` → `zen_test` | `v3_pack` → `v3_test` |
|---|---:|---:|---:|---:|---:|
| ordinary (`hot`, `v3`) | 128–154 | 0 | 85–88 | 1.0075–1.0554 | 1.2297–1.2983 |
| mixed | 166–189 | 32–41 | 95–100 | 0.9661–1.0015 | 1.1782–1.2275 |
| tiny | 83–117 | 0 | 60–82 | 1.0484–1.2276 | 1.2911–1.4242 |
| spread | 21–32 | 9–15 | 20–30 | 1.5305–1.6658 | 1.6135–1.7077 |
| ties | 4,096 | 1,498–1,519 | 128 | 0.8334–0.8392 | 0.8660–0.8835 |
| none | 0 | 0 | 0 | 1.9740–1.9951 | 1.7582–1.8047 |
| branch | 1,998–2,045 | 1,998–2,045 | 1,294–1,313 | 1.0457–1.0532 | 1.2812–1.2874 |

With `tiny`, 2,552–2,648 nonzero gradual results per seed would be
lost by flushing. With `spread`, 501–555 results overflowed. Relative
to the earlier `screen`, `zen_test` gained 2.2482–2.4323× on `spread`
and 2.8329–2.8642× on `none`. Checking every block cost time on `ties`.
The larger `branch` case still gained modestly over unconditional
`pack`. These are controlled distributions, with no measured
application hit rate.

## Row lengths and tails

The `size` buffers start two bytes past a 64-byte boundary. `stream`
is aligned and moves 128 MiB of logical data per invocation.

| Elements | `odd` → `zen_clean` | `pair` → `zen_clean` | `zen_pack` → `zen_clean` | `v3_opt` → `v3_clean` |
|---:|---:|---:|---:|---:|
| 3 | 0.6612–0.6636 | 0.3225–0.3363 | 0.4470–0.4590 | 0.9968–1.0017 |
| 17 | 0.8380–0.8492 | 0.5036–0.5093 | 0.4180–0.4820 | 1.2751–1.2774 |
| 33 | 1.3020–1.3186 | 1.2119–1.2260 | 1.2355–1.2479 | 1.9030–1.9075 |
| 257 | 1.6366–1.6492 | 1.4482–1.4633 | 1.1273–1.1411 | 2.1672–2.1745 |
| 65,539 | 1.5105–1.5593 | 1.2634–1.3410 | 0.9598–0.9922 | 2.1604–2.1640 |
| 16,777,216 | 1.0614–1.0685 | 1.0490–1.0528 | — | 1.4411–1.4493 |

For 3 and 17 elements the Zen compiler loop misses its 32-element
paired body. With 3 elements `v3_pack` versus `v3_clean` varied from
0.7380 to 1.2599× across links and seeds. At the streaming size
`zen_clean` took 0.1664–0.1674 ns/element versus `odd` at
0.1767–0.1779, and beat `zen_test` by 1.2243–1.2328×.

In a [second session](retime.md) the 257-element row took 60% longer in one link
order, and the streaming gain fell to 1.021–1.025×.

## Isolated pass cost

LLVM `-time-passes` wall time, median of 30 runs with separate no-op
controls. Divisors count original BF16 FMA instructions once regardless
of width. Each pair of passes on the same workload received identical
replicated bitcode. These numbers exclude parsing, later optimizations,
backend and linking. See [compiler plan](../benchmarks/passes-plan.md#bf16-fma-follow-up).

| Workload | Pass | Copies | Pass ms | No-op ms | µs/site |
|---|---|---:|---:|---:|---:|
| 38 functions | bfone | 80 | 7.80 | 0.40 | 2.57 |
| 38 functions | bfpack | 80 | 8.40 | 0.40 | 2.76 |
| v3 initial | bfone | 1,024 | 3.10 | 0.30 | 3.03 |
| v3 stock | bfone | 512 | 6.90 | 0.10 | 2.70 |
| v3 forced | bfone | 768 | 4.40 | 0.20 | 2.86 |
| v3 forced | bfpack | 768 | 5.30 | 0.20 | 3.45 |
| Zen stock | bfone | 768 | 7.50 | 0.20 | 3.26 |
| Zen stock | bfpack | 768 | 8.30 | 0.20 | 3.60 |

## Reproduction

Clean revision `3b893538b310029619464578966ea3abd3d206a3`, Linux
6.18.67, CPU 11 (sibling 27), microcode `0xb404035`, `amd-pstate-epp`,
`performance`, Clang/LLVM 23.1.5. All 11 row sessions and the pass
session passed the [activity limits](../benchmarks/README.md#host-activity)
on the first attempt. Maximum monitored runnable wait was 0.032% in
the row sessions and 0.848% for the compiler controller, rounded up.
The controller does not measure `opt`'s own scheduling delay.

```sh
make bench-bfone
python3 -B benchmarks/bfone_evidence.py --show
python3 -B benchmarks/record.py benchmarks/evidence/bfone-hot.tar.gz --show
```

`make bench-bfone` includes native tests and requires the target ISA.
The other commands work directly from the recorded archives. Replay
checks 804 comparisons, 24,120 paired blocks, both mappings' recorded
digests, all 39 input/output and count records, 24 overlapping hash
pairs from the earlier study, and 480 instrumented pass observations.
It cannot authenticate the original execution. During measurement,
both complete `.text` mappings matched their linked ELF bytes and
all 25 row entry points and four harness functions had the expected
addresses in each layout.

These hashes identify the measured build. The current source produces a
different plugin.

```text
80af387f20e97c69db554cd6513568fb076f9569c10f127768480f0e3f59fe64  build/bench-bfone-main.so
0583f3ae04141495ca67ec3e6516a4254b9640f28f327c9c9bd3d9eeb43f56af  build/bench-bfone-alt.so
8b0615d07392c838cab1d712645836fc49569db5f305dce6153ba021bf321c16  build/AsIf.so
```
