# Distance comparison measurements on Zen 5

These are timings for the [distance kernels and compiler pass](hypot.md).
The [midpoint census](norm-cells.md) tests rounding separately. Equal
words in a timing run cannot establish equality on all inputs.
The archives hold 174 comparisons and 5,220 paired blocks. The
[plan](../benchmarks/hypot-v2-plan.md) fixed the inputs and baselines first.

```sh
python3 -B benchmarks/hypot_evidence.py --show
python3 -B benchmarks/passes.py --show benchmarks/evidence/passes-hypot.json.gz
```

Host: Ryzen 9 9950X, one pinned core, Linux 6.18.67, Clang 23.1.5, glibc 2.44
and CORE-MATH commit `df4d068f`. Every timed pair produced identical output
bytes. Each range spans two link layouts and three input seeds unless a table
separates the layouts. Times are ns per element. `near` inputs put half of the
points within five steps of the threshold.

## AVX-512 comparison kernels

The baseline calls glibc `hypotf` or `hypot` once per element and packs the
answers into bits. The candidate returns the same bits. Data:
[`hypot-kernels.tar.gz`](../benchmarks/evidence/hypot-kernels.tar.gz).

| Workload | Layout | Baseline | Candidate | Ratio |
|---|---|---:|---:|---:|
| FP32, 4,096 | main | 1.98–2.10 | 0.0498–0.0565 | 35.1–41.4 |
| | alternate | 7.67–8.05 | 0.0558–0.0561 | 137–143 |
| FP32 `near`, 4,096 | main | 2.15–2.23 | 0.1295–0.1387 | 15.9–16.6 |
| | alternate | 7.71–7.80 | 0.1379–0.1383 | 55.7–56.6 |
| FP32, 65,536 | main | 6.77–6.81 | 0.0544–0.0562 | 120–125 |
| | alternate | 7.85–7.92 | 0.0550–0.0553 | 142–144 |
| FP32, 4,194,304 | both | 7.70–7.91 | 0.0806–0.0916 | 86.4–95.8 |
| FP64, 4,096 | both | 2.84–2.85 | 0.1117–0.1134 | 25.1–25.5 |
| FP64, 65,536 | both | 7.92–8.01 | 0.1118–0.1197 | 66.3–71.7 |
| FP64, 2,097,152 | both | 9.21–9.25 | 0.1553–0.1774 | 52.1–59.3 |
| FP32 in 3D, 4,096 | both | 0.258–0.262 | 0.0784–0.0799 | 3.26–3.31 |

**Use 35–41 for the first workload.** The larger ratios measure a slow
baseline. The alternate layout contains the same baseline instructions at
another address and takes almost four times as long, while the candidate
hardly changes. The baseline loop has one conditional branch per comparison.
At 65,536 elements it is slow in both layouts, and the FP64 baseline also
slows down there. The cause was not isolated.

The compiler suite below has a baseline with byte output and no such branch.
It takes 1.52–1.66 ns in both layouts and at both lengths. No session paired
it with these kernels.

The 3D baseline widens to binary64, takes a square root and narrows. It does
not call a library.

## Correctly rounded values

These loops store the norm. The candidate matched CORE-MATH on the measured
inputs. The baseline makes one scalar call per element. Data:
[`hypot-cr.tar.gz`](../benchmarks/evidence/hypot-cr.tar.gz).

| Workload, 4,096 elements | Baseline | Candidate | Ratio |
|---|---:|---:|---:|
| FP32, CORE-MATH | 2.96–3.15 | 0.191–0.201 | 14.7–16.4 |
| FP32 `near`, CORE-MATH | 2.96–3.15 | 0.189–0.199 | 14.9–16.6 |
| FP32, glibc | 1.44–1.65 | 0.188–0.202 | 7.7–8.7 |
| FP32 `near`, glibc | 1.54–1.65 | 0.184–0.197 | 8.0–8.8 |
| FP64, CORE-MATH | 3.30–3.39 | 0.339–0.341 | 9.7–9.9 |
| FP64 `near`, CORE-MATH | 3.30–3.38 | 0.340–0.341 | 9.7–9.9 |

## Compiler pass

Both arms compile the same C loop with byte output, `-O3 -march=native`,
strict floating point and no `errno`. The candidate adds `as-if-hypot`, which
assumes [correctly rounded calls](compiler-audit.md#opt-in-boundary-for-numerical-calls).
Data: [`hypot-llvm.tar.gz`](../benchmarks/evidence/hypot-llvm.tar.gz).

| Workload | Layout | Baseline | With the pass | Ratio |
|---|---|---:|---:|---:|
| FP32, 4,096 | both | 1.65 | 0.150 | 11.0 |
| FP32 `near`, 4,096 | both | 1.65–1.66 | 0.150 | 11.0–11.1 |
| FP32, runtime threshold, 4,096 | both | 1.65–1.66 | 0.150–0.151 | 11.0 |
| FP32, 65,536 | both | 1.52–1.65 | 0.150 | 10.2–11.1 |
| FP32 in 3D, 4,096 | both | 3.01 | 0.462–0.467 | 6.4–6.5 |
| FP64, 4,096 | main | 2.74 | 0.553–0.556 | 4.9–5.0 |
| | alternate | 2.74–2.75 | 0.371–0.372 | 7.4 |
| FP64, 65,536 | main | 7.84–7.89 | 0.552–0.553 | 14.2–14.3 |
| | alternate | 7.87–7.90 | 0.370–0.371 | 21.2–21.3 |

The FP64 candidate depends on the link layout by a factor of 1.5. The FP64
baseline has the same unexplained jump between the two lengths.

The pass took a median of 3.60 ms on a module with 128 copies of the test
functions, or 28.1 µs per copy. An empty pass took 0.10 ms. See
[the archive](../benchmarks/evidence/passes-hypot.json.gz).

## Neighbor graphs

This workload builds a complete neighbor list for 16,384 clustered points:
grid construction, counting sort, cell scan and output. The `pass` rows
change only the compiler. The `AVX-512` rows use different source with
compressed stores. Times are ns per point. Data:
[`hypot-spatial.tar.gz`](../benchmarks/evidence/hypot-spatial.tar.gz).

| Workload | Variant | Baseline | Candidate | Ratio |
|---|---|---:|---:|---:|
| 2D FP32 | pass | 4,780–4,838 | 2,462–2,527 | 1.91–1.95 |
| | AVX-512 | 4,701–4,825 | 309–317 | 14.8–15.5 |
| 2D FP64 | pass | 10,726–10,851 | 2,433–2,492 | 4.34–4.42 |
| | AVX-512 | 10,726–10,852 | 393–400 | 27.1–27.5 |
| 3D FP32 | pass | 11,797–11,866 | 4,358–4,430 | 2.67–2.72 |
| | AVX-512 | 11,795–11,854 | 682–729 | 16.2–17.4 |
| 3D FP64 | pass | 11,396–11,715 | 4,326–4,441 | 2.62–2.65 |
| | AVX-512 | 11,394–11,712 | 829–853 | 13.6–13.9 |

With the pass, 2D FP32 and FP64 take nearly the same time. Both still branch
on every candidate to append a neighbor, and the AVX-512 variant does not.
Branch mispredictions are a plausible limit, but no counters were recorded.

## Vector library controls

glibc also ships vector norms with a weaker accuracy contract. The archive
manifests record one unpaired measurement per suite on 4,096 inputs, so these
numbers give context and are not comparisons.

| Function | Wrong results of 4,096 | Time |
|---|---:|---:|
| `libmvec` `hypotf`, then `< r` | 606 | 0.112 |
| `libmvec` `hypot`, then `< r` | 569 | 0.253–0.261 |
| `libmvec` `hypotf` value | 606 | 0.105–0.114 |
| `libmvec` `hypot` value | 569 | 0.253–0.302 |
| Scalar glibc `hypot` value | 26 | 2.67–2.72 |

The [reader](../benchmarks/hypot_evidence.py) checks the recorded errors
in **norm values**. In particular the first two counts say nothing about
how many predicates would change at the tested radius. The first four
rows use random inputs. The last row counts errors on `near` inputs.
These controls leave open the gain against a paired vector baseline
with the same output format and rounding requirements. They cannot
isolate the contribution of vectorization.

No archived timing exists for PyTorch or for hardware division.
[The PyTorch script](../benchmarks/external_baselines.py) is kept.
