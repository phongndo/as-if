# Exact non-maximum suppression on the CPU

An IoU threshold is a runtime double in torchvision. The CPU operator
divides in the boxes' precision and only **then** promotes the result.
For boxes `[0,0,10,1]` and `[0,0,3,1]`, scores `[2,1]`, the kernel
computes the quotient `3/10`. On the pinned operator:

| Boxes and scores | Threshold | Kept indices |
|---|---|---|
| float | double `0.3` | `[0]` |
| float | double extended from `0.3f` | `[0,1]` |
| double | double `0.3` | `[0,1]` |
| double | double extended from `0.3f` | `[0,1]` |

[`Promote.three_tenths`](../AsIf/Optimizations/DividePromote.lean)
checks the distinguishing float comparison. The [division proofs](divide.md)
cover the rounded quotient and promotion. The rest of the operator
includes a stable descending sort and greedy decisions: only a box
that survives all earlier decisions can suppress another box.

## Greedy order

[`AsIf.NMS`](../AsIf/Optimizations/NMS.lean) starts from the sorted
original IDs. `scalar` tests a live anchor against the remaining
unsuppressed IDs; `scalar_greedy` proves the result equals the rule
“keep this ID iff no earlier survivor hits it.” It allows an asymmetric
hit predicate. NaN inputs can make operand order significant.

`correct` changes the flag layout from original ID to score position.
It proves equality of **the whole ordered list**, for every input
length and every positive mask width. The packed loop ORs a full mask
per group, beginning with the group containing the anchor. It may
compare already dead entries, earlier positions, the anchor itself
and padding in the final group. The proof identifies the future bits
that can still be read and checks their lane numbers. `backwards_correct`
instead compares the candidate with groups of earlier survivors and
stops at the first nonzero mask. This version must exclude padding.
The `chain` example shows why ORing hits from dead anchors is wrong.

These theorems assume agreement of the two pair tests where required.
They do not verify the sort, tensor layout, memory accesses, C++ code
generation or the dispatcher. Replay them with `make check replay`.

## Replay

Use the pinned Nix environment on z (x86-64 Linux, CPython 3.14).
These optional fetches save public inputs privately under `.local/`.
The C++ program alone needs `make nms-fetch`; the detector fetch
includes that step. Run the steps in order.

```sh
make detector-fetch
make detector-capture
make nms-original
```

[`tools/reference.py`](../tools/reference.py) records full archive
SHA-256 values, validates selected source blobs and extracted libraries,
and installs the [hashed Python dependencies](../tools/detector-requirements.txt)
in an isolated virtual environment. No global packages are required.
Keep the detector weights, images, proposal tensors, reference outputs,
upstream sources and binaries local. The experiments use:

* [torchvision `4174d08e`](https://github.com/pytorch/vision/tree/4174d08e42fb04453a373a1208bb086913347adf)
  (BSD 3-Clause). Compile `torchvision/csrc/ops/nms.cpp` and
  [`cpu/nms_kernel.cpp`](https://github.com/pytorch/vision/blob/4174d08e42fb04453a373a1208bb086913347adf/torchvision/csrc/ops/cpu/nms_kernel.cpp)
  unchanged. The latter is Git blob `7be32c5e7040f3b02b2ff9d9fd58a0033f57796d`.
  The [build](../benchmarks/nms.mk) uses Clang 23.1.5, C++20, `-O3
  -march=native -fno-fast-math -ffp-contract=off -fno-math-errno -fno-lto
  -fPIC`. On the 9950X the kernel object has SHA-256
  `04df36b4bf091f1d442d3407a34a0c7b51aad88700c0088ed20bd93291b35e11`.
  Disassembly has three `vdivss` followed by `vcvtss2sd` and three
  `vdivsd` sites. These are static counts.
* The official PyTorch CPU `2.16.0+cpu` wheel for Linux x86-64,
  commit `3136e671b6655d0fc6b0ac390914ce030fdb473c`. The [C++ driver](../benchmarks/nms.cpp)
  uses its headers and LibTorch runtime, `libtorch_cpu.so` SHA-256
  `a5c589a3f16b1784c8b340f1a94b1568da1342c88cf0badf94a07356c1f016e0`.
  `vision::ops::nms` goes through the actual stable dispatcher.
* The separate official torchvision `0.29.2+cpu` wheel,
  commit `f12281517f1b2f6255904639b027c9436f3e5008`, as a second reference
  and to run Faster R-CNN ResNet-50 FPN V2 with the default test settings.
  `_C_stable.so` SHA-256
  `a81e500043addc46ea7759a92bb42b9a0a78aec3fd28dc782ee9075290265c81`.
  The [COCO weights](https://download.pytorch.org/models/fasterrcnn_resnet50_fpn_v2_coco-dd69338a.pth)
  have SHA-256 `dd69338a24b8d7381807e247652bdc356325bcbaf1cd3e092e00e0a1a58706bf`.
  This is a local research use; the upstream README cautions that
  dataset-specific terms can apply to pretrained models.
* Three scikit-image 0.26.0 examples, credited according to
  `skimage/data/_fetchers.py`: NASA's public-domain Eileen Collins
  photograph (`astronaut`), Stefan van der Walt's `chelsea` (CC0),
  and Rachel Michetti's `coffee` (CC0), courtesy of Pikolo Espresso Bar.
  [The capture driver](../benchmarks/detector.py) checks the PNG hashes,
  converts each image to a single RGB tensor, and loads the pinned
  weights with `weights_only=True` and strict state-dict checks.

## Captured calls

One CPU thread, inference mode, seed 257, one image at a time. First
run the untouched model. Then intercept `torchvision.ops.boxes.nms` to
record each actual call **after** class splitting or coordinate offsets.
Require byte-identical final float boxes, int64 labels and float scores.
Each image gave five calls with threshold `0.7` from the region proposal
network and one with `0.5` from the detection head.

| Image | Proposal counts in call order | Detection head input | Total NMS survivors | Final detections |
|---|---|---:|---:|---:|
| astronaut | 1000, 1000, 1000, 1000, 507 | 152 | 972 | 24 |
| chelsea | 1000, 981, 1000, 1000, 741 | 33 | 804 | 7 |
| coffee | 1000, 998, 1000, 1000, 741 | 201 | 969 | 15 |

`build/detector/inputs.json` SHA-256
`4fe672aa45b6380d85cc15fec03ce61907bcfffac3ecc767576baa1c25e6d3c8`
binds all RGB, request, index and final output hashes. On the reference
machine the [native replay](../benchmarks/nms.py) matched the wheel's
2,745 indices in order for 14,354 boxes, both contiguous and at stride
two with intervening bytes filled with `0xa5`. This is a small
detector workload, with no claim about COCO accuracy or other data.
