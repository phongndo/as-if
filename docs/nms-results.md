# Non-maximum suppression and whole-detector latency

On three [Faster R-CNN inputs](nms.md#captured-calls), a **13.54–13.96×**
speedup for the NMS operator had little effect on complete inference:
the median paired speedups were **1.00007–1.00079×**, and 69 of 180 blocks
lost. The two measurements use different reference builds. The timings below
keep them separate.

The operator baseline is scalar code, so the headline mostly measures
vectorization. With the same vector scan and sort shortcut in both arms, the
threshold arithmetic alone gives **1.328–1.354×**.

## Operator timing

The [plan](../benchmarks/nms-plan.md) named `sorted_forward_fma`
before timing. For the [six recorded calls per image](../benchmarks/evidence/nms-real.tar.gz)
the unmodified torchvision source took **533–672 µs**, versus **39–48 µs** with this
operator on one 9950X core. `sorted_reverse_fma` was faster still. The
planned candidate runs at 0.752–0.784 of its speed.
These times include dispatcher calls, tensor allocation, ordering,
selection and copying counts and original indices. The input tensors
were already in memory. Both layouts use the same stock operator.

| Image | Layout | Stock µs | Forward µs | Paired speedup [95% interval] | Reverse vs stock | Forward vs reverse |
|---|---|---:|---:|---:|---:|---:|
| astronaut | main | 650.96 | 47.71 | 13.659 [13.607, 13.683] | 15.569 | 0.764 |
| astronaut | alt | 653.53 | 47.95 | 13.620 [13.587, 13.641] | 15.771 | 0.752 |
| chelsea | main | 532.95 | 39.38 | 13.537 [13.513, 13.568] | 15.091 | 0.784 |
| chelsea | alt | 536.60 | 39.42 | 13.585 [13.556, 13.618] | 15.238 | 0.777 |
| coffee | main | 671.84 | 48.11 | 13.964 [13.944, 13.985] | 14.743 | 0.777 |
| coffee | alt | 670.95 | 48.24 | 13.906 [13.862, 13.940] | 14.995 | 0.776 |

All speedups are baseline time divided by candidate time. Each column
of speedups comes from a **separate pairing**. For example, reverse
took 35–45 µs when paired with the scalar kernel and 31–38 µs when
paired with forward. The preceding workload and calibration differ
between these comparisons. Ratios from different pairings do not multiply.
Intervals use 10,000 paired block resamples within each configuration.
The ranges below summarize the six medians over images and link orders.

### What accounts for the speedup?

| Change to the six calls | Scalar | Forward | Reverse |
|---|---:|---:|---:|
| Original → new schedule, original arithmetic and library sort | 1.010–1.023 | 6.743–7.267 | 7.186–7.782 |
| Original arithmetic → floored threshold, still dividing | 1.020–1.043 | 1.182–1.214 | 1.131–1.177 |
| Floored threshold → FMA with guards | 0.944–0.996 | 1.007–1.014 | 1.000–1.004 |
| Library sort → adjacent check, same FMA arithmetic | — | 1.567–1.700 | 1.768–1.931 |
| Original arithmetic → FMA with guards, adjacent check in both | — | 1.328–1.354 | 1.321–1.388 |

[Changing the layout and vectorizing the greedy loop](../benchmarks/evidence/nms-causes.tar.gz)
accounts for the largest part. On just the five
proposal calls, with the sort shortcut in both arms, removing the
conversion of the quotient to double gave **1.317–1.359×** forward
and **1.249–1.333×** reverse. Replacing the remaining vector division
with the guarded residual gave only **1.016–1.019×** forward and
**1.008–1.013×** reverse. The scalar control with the residual
regressed against its floored baseline.

The 33–201 box detection calls took 6.46–8.58 µs in the source and
1.99–3.40 µs in the vector versions with the library sort. At this
scale even replacing division with doubling gave mixed results
(0.990–1.011× forward, 1.003–1.010× reverse, 0.984–0.998× scalar).
Fusing the subtraction at one half instead of doubling gave
0.998–1.003× forward, 0.997–1.004× reverse and 0.998–1.017× scalar.
The separate `head` archive includes the floor-only comparisons.

### Stress cases

| Workload | Forward vs source | Reverse vs source |
|---|---:|---:|
| 1,000 identical unit boxes | 1.648–1.660 | 1.468–1.488 |
| 1,000 disjoint unit boxes | 11.439–11.476 | 13.574–13.759 |
| 17 disjoint unit boxes | 3.135–3.184 | 3.265–3.303 |
| Area guard fails on the last of 257 boxes | 0.925–0.929 | 0.924–0.931 |
| Six captured calls with stride two | 7.150–7.902 | 7.378–8.144 |

The first anchor eliminates all other identical boxes. In that case
the forward scan has less work than reverse. With a late area failure
both wrappers have already sorted scores and calculated areas before
calling the original operator, which repeats that setup. This raised
the median time from about 45 to 48 µs. Strided scores disable the
sort shortcut and the wrapper makes boxes contiguous.

## Faster R-CNN

For the model, the baseline was the official `torchvision` CPU wheel.
Both arms used the same Python callback site. The timer covered
`net([x])` from an in-memory RGB tensor through final postprocessing.
Every measured result matched the unmodified model's boxes, labels and
scores byte for byte. The separate trace run also checked all NMS inputs
and ordered survivor IDs.

| Image | Layout | Wheel ms | Forward ms | Paired speedup [95% interval] |
|---|---|---:|---:|---:|
| astronaut | main | 2590.27 | 2586.55 | 1.00079 [0.99875, 1.00598] |
| astronaut | alt | 2612.96 | 2611.12 | 1.00076 [1.00031, 1.00127] |
| chelsea | main | 3220.66 | 3218.86 | 1.00050 [0.99978, 1.00100] |
| chelsea | alt | 3223.95 | 3222.23 | 1.00007 [0.99934, 1.00160] |
| coffee | main | 3399.40 | 3398.79 | 1.00039 [0.99952, 1.00073] |
| coffee | alt | 3407.85 | 3406.26 | 1.00075 [0.99990, 1.00391] |

Five of six intervals include one. The isolated operator saves about
half a millisecond per image, while the model takes 2.6–3.4 seconds.
That gives a sense of scale; neither the operator build nor the calling
context is identical to the wheel inside the model. There is no evidence
here for a practically significant detector speedup. The [main](../benchmarks/evidence/detector-main.tar.gz)
and [alternate](../benchmarks/evidence/detector-alt.tar.gz) layouts cover
the same three images. These comparisons establish no equivalence bound
and leave other models and images open. The reverse scan
was a secondary operator comparison and was only tested for correctness
in the full model.

## Reproduce and audit

* Frozen parent `b27d6335ee10c952492d0fe6cbaa4186d707afbd`, on z,
  Ryzen 9 9950X, microcode `0xb404035`, Linux 6.18.67, logical CPU 11,
  sibling 27, `amd-pstate-epp` with `performance`, Clang 23.1.5.
  Use the [build flags and pins](nms.md#replay) and [commands](../benchmarks/nms-plan.md#replay).
  Both arms use one CPU thread and identical inputs. Each layout and
  image has 30 paired blocks in randomized order.
* Two stress sessions were discarded at windows 3 and 4: other CPUs
  used 1.820 and 1.294 cores, above the 1.25 limit. Four `main` detector
  sessions were discarded at windows 72, 90, 13 and 49 when the busiest
  other CPU reached 98.85%, 77.51%, 96.56% and 99.60% respectively.
  The entire affected suite was repeated each time. The data of these six
  sessions were not kept. These runs predate
  [measurement of runnable wait](../benchmarks/README.md#host-activity)
  on CPU 11. Short interruptions and competition on that CPU could
  escape detection.
* The [reader](../benchmarks/nms_evidence.py) runs with
  `python3 -B benchmarks/nms_evidence.py --show`. It replays seven
  archives, including all 252 comparisons and
  7,560 paired blocks, without loading the model or LibTorch. Use
  `python3 -B benchmarks/record.py benchmarks/evidence/detector-main.tar.gz --show`
  for one layout's times and intervals. The checker binds the capture
  manifest and program hashes, regenerates synthetic inputs and checks
  all recorded dispatch paths, counts, units, orders, hashes and summaries.
  A replay assumes genuine measurements. The [Lean results](nms.md)
  cover the specified arithmetic and selection algorithms, independently
  of the empirical checks on the dispatcher and the full model.
