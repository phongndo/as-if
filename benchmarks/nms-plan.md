# CPU non-maximum suppression and Faster R-CNN

Freeze this plan before measuring the [Torch experiments](../docs/nms.md).
The primary operator comparison is the unmodified pinned torchvision CPU
kernel versus `sorted_forward_fma` for **all six NMS calls per image**.
The full-model question is whether replacing the NMS operator in the
official wheel with the same candidate affects single-image inference
latency. Test this candidate even if another scan wins in isolation.

## Conditions

Use z, one pinned logical CPU (11), one PyTorch CPU worker, masked
exceptions, nearest-even and gradual underflow. Use the pinned Nix
toolchain, Clang 23.1.5, C++20 `-O3 -march=native -fno-fast-math
-ffp-contract=off -fno-math-errno -fno-lto -fPIC`, and the same
LibTorch runtime in every arm. Keep the stock kernel, wheels, weights
and images unchanged. See [the input record](../docs/nms.md#replay)
for their sources and hashes. Seeds 11, 29 and 47 select `astronaut`,
`chelsea` and `coffee` respectively. They also seed pair order and the
synthetic score permutations. Report each seed separately; these are
three specific workloads. No extrapolation to COCO accuracy, video,
other CPUs or GPUs.

Require the frozen capture manifest, byte-identical indices in their
original order and unchanged staged tensor contents, including the
gaps of stride-two inputs. For each measured combination verify the
arithmetic and order decisions in a separate trace library. For the
model also check every intercepted call against the capture and the
unmodified final output (all float box and score words, int64 labels).
Exclude a run on any incorrect result. Reject the whole session for
loss of affinity, timer failure or excessive [host activity](README.md#host-activity).
Keep failed attempts and regressions in the report.

## Operator suites

The [matrix of comparisons](nms_time.py) is fixed as follows. A name
without a policy suffix, `stock`, denotes the **unmodified C++ CPU
operator**. A `_stock` suffix uses the original quotient and promotion
inside the chosen schedule. `floor` keeps the division and floors the
threshold. `twice` doubles at half; `fma` uses the fused half test.
Both use the residual at other supported thresholds. `sorted_` attempts
the adjacent-score check and can skip the library sort.

| Suite | Requests per trial | Comparisons per layout and seed |
|---|---|---:|
| `real` | Six captured calls in order | 3: stock vs both sorted FMA scans, sorted reverse vs sorted forward |
| `causes` | Same six | 13: stock vs scalar/forward/reverse stock, each of those vs its floor control, each floor vs FMA, each vector FMA vs its sorted version, each sorted stock vs sorted FMA |
| `proposals` | First five, threshold 0.7 | 4: sorted stock vs floor and floor vs FMA, both directions |
| `head` | Final call, threshold 0.5 | 11: stock vs both ordinary vector FMA scans; stock → floor → twice → FMA within each of the three schedules |
| `stress` | Five separate workloads | 10: stock vs both sorted FMA scans on each |

Stress inputs are 1,000 identical unit boxes, 1,000 disjoint unit boxes,
17 disjoint unit boxes, 257 disjoint boxes with zero area last in score
order (force a late area failure), and the six captured calls with
stride-two inputs. Synthetic scores are a shuffled permutation, threshold
0.7. Check the expected indices independently from geometry. Reuse the
same staged inputs within a comparison.

Time the [C++ dispatcher loop](nms.cpp) including argument conversions,
allocation, sort or shortcut, panel preparation and checks, selection,
output view, copy of counts and IDs, filling the remaining output with
`0xff`, and release of temporaries. Exclude initial tensor construction,
verification and hashes. Use the same `torch_call_dispatcher` wrapper in
both arms. Run both `main` and `alt` link orders; the original operator
and runtime stay fixed. Record time per complete workload in ns. Include
code sizes and hashes. The trace library is never timed.

## Model suites

For each candidate link order separately, compare `torch.ops.torchvision.nms`
from the official wheel to `sorted_forward_fma`. The [model driver](detector.py)
binds the chosen op at the same Python entry point outside the timed
region, bypassing the convenience wrapper on both sides. Check the
untouched model too. Run Faster R-CNN ResNet-50 FPN V2 in inference mode
on one image. Time `net([x])` including internal transforms, proposal
network, ROI heads, detections and postprocessing. Exclude model load,
image decoding and initial RGB tensor construction, callback setup,
output serialization, validation and hashes. One inference per arm per
block. Report elapsed time per image separately from the operator loops.

## Replay

```sh
make detector-fetch
make detector-capture
make -j2 bench-nms detector-check
env OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \
  python3 -B benchmarks/nms_time.py --suite real --cpu 11 --out DIR
make detector-time CPU=11 LAYOUT=main OUT=ANOTHER_DIR
```

Use fresh directories for each suite and layout. Run serially on a quiet
host from a clean recorded parent revision. Follow the [paired protocol](README.md):
`CLOCK_MONOTONIC_RAW`, warm both arms, calibrate the faster operator to
at least 0.5 ms per block arm, 30 randomized paired blocks for each
configuration, median of paired speed ratios and 95% percentile intervals
from 10,000 block resamples. Preserve the individual times, order,
repetitions, input and output hashes, and manifest for each accepted
session. Comparisons of mechanisms are secondary. No selection of a
fastest layout or pooling across workloads.
