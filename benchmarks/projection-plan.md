# Exploratory device measurements for exact greedy projection

Use a private Colab T4 allocation. This is a screening experiment on a
shared host. Retain raw block order and all observations, including slow
runs. Do not generalize intervals across devices, machines or prompts.

## Inputs and correctness gate

Use the Qwen3-8B output shard and ordered [16 saved
queries](../tests/inference/qwen/evidence/head-records.txt) validated by
[screen.py](../tests/inference/qwen/screen.py). Use the first query and
the batch of 16 separately. Each decision returns the least index with
maximal **exact** BF16 dot and its exact integer score, with
[these input restrictions](../docs/exact-head.md). No decoding or
full-model inference is timed.

1. First run synthetic inputs with ties, non-multiple tile sizes, extrema,
   cancellation, all rows surviving, and out-of-contract rejection.
2. For real queries compare all three signed 128-bit arrays per query
   (lower, upper, exact) with CPU expectations before timing. Require the
   two interval implementations to agree on all endpoints. Independently
   check every enclosure, final score, winning index and survivor count.
   Recheck each timed result against this reference outside the interval.
3. Measure a separate cuBLAS SGEMM reference on inputs widened exactly
   to FP32, including a device maximum. Check the decision against the
   resulting FP32 scores. Record any difference from the integer winner.
   This uses different precision, arithmetic and memory. It cannot
   establish a speedup under the exact contract.

## Measurements

Compile with `nvcc -std=c++17 -O3 -arch=sm_75 --fmad=false --ftz=false
--prec-div=true --prec-sqrt=true -Xcompiler=-ffp-contract=off` and link
cuBLAS. Record compiler, driver, runtime, cuBLAS and device information.
Use the default CUDA stream and warmed, resident, prepacked arrays.

* Compare a signed-byte DP4A warp per dot with cuBLAS integer GemmEx
  (two byte columns per query in a single call). Both include interval
  construction, determination of the largest lower bound, selective
  exact recomputation and final reduction. Primary metric is paired
  device time DP4A / GemmEx at batch 16. Also report batch 1.
* Include an exact dense warp-per-row baseline with a device reduction,
  and the separate FP32 reference. All timings run through the final ID.
  Use two warmups and 30 interleaved blocks per batch and seed, seeds
  4173, 28144 and 63019. Shuffle variant order per block. Use CUDA events
  and synchronize the stop event. One full batch per observation. Also
  record host launch time and elapsed through synchronization. Record
  preparation, uploads and readback separately. A slow or failed
  allocation may end the pilot early. Never discard individual outliers.
* Report raw device milliseconds, medians and paired median ratios by
  seed with percentile intervals from 10,000 block resamples. These
  intervals describe variation under the resampling assumption only.
  Adjacent blocks can be correlated. No assertion of independent
  replications, optimal dense implementations or production throughput.
* The measured region excludes weight packing, query preparation,
  loading, host-device transfer, validation and previous model layers.
  Account for the extra resident weights and scratch buffers. All
  variants can reuse inputs. Repeating one query is not a representative
  serving workload. Preserve unexpected winners and failures.
