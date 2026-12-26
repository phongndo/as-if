# Exact non-maximum suppression on the CPU

On three captured images the [forward scan](nms-results.md) ran
13.54–13.96× as fast as scalar torchvision for the six NMS calls.
The reverse scan ran faster still. Separate pairings gave 6.74–7.27×
for changing the layout and vectorizing, 1.57–1.70× for skipping
the sort and [1.33–1.35×](nms-results.md#what-accounts-for-the-speedup)
for the threshold arithmetic. These ratios have different controls and
do not multiply. Against the installed wheel, the same images showed
no practical gain for Faster R-CNN as a whole.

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
length and every positive mask width. The packed and scalar hit tests
must agree for each pair of positions `a < b < n` in the supplied order.
There is no such premise for the diagonal or padding. The packed loop ORs a full mask
per group, beginning with the group containing the anchor. It may
compare already dead entries, earlier positions, the anchor itself
and padding in the final group. The proof identifies the future bits
that can still be read and checks their lane numbers. `backwards_correct`
instead compares the candidate with groups of earlier survivors and
stops at the first nonzero mask. This version must exclude padding.
The `chain` example shows why ORing hits from dead anchors is wrong.

[`Panel.forward_eq`](../AsIf/Optimizations/NMSPanel.lean) refines the
first scan. In each group, start with the active low bits minus the
suppressed bits. Select `ctz(live)`, clear that bit with `live & (live-1)`
and subtract the current hit mask. Only later groups get writes to their
suppression words. `Panel.clear` proves the bit trick for any positive
width; `walk_eq` bounds the number of selection and group steps by
`2n+1`. The proof permits a stale suppression word in the current group.
`Panel.reverse_eq` covers the other loop: read the current box, mask the
last survivor group, then write a survivor at `count ≤ current`. The
invariant simultaneously tracks the compacted prefix and unread suffix
of the same logical array. Only the prefix may suppress. IDs stay in a
separate immutable array.

[`sorted_identity`](../AsIf/Optimizations/NMSOrder.lean) proves a way to
bypass the sort. If every adjacent pair of scores passes ordered `≥`,
the stable descending permutation must be the identity. Equal scores,
including opposite zeros, keep increasing original IDs. NaNs prevent
the check from succeeding for `n > 1`. For a singleton every permutation
is the identity. `IoU.sorted_scan` composes this shortcut with the scans
below. The stable sort specification is a premise here. These theorems
leave the library sort, physical tensor and panel storage, C++ code
generation and dispatcher unchecked. Replay with `make check replay`.

## One guard for all pairs

Write `A` and `B` for the two rounded areas, `I` for the rounded
intersection, `S = RN(A+B)` and `D = RN(S-I)`. All operations use
round-to-nearest, ties to even, with gradual underflow. Keep the
parentheses: identical `[0,0,FLT_MAX,1]` boxes give `S = +∞` and
`I/D = 0`. Reassociating to `A+(B-I)` would give a quotient of one.

[`IoU.bounds`](../AsIf/Optimizations/IoU.lean) proves that if both area
**words** are below positive infinity in unsigned order, then

```
0 ≤ I ≤ min(A,B) ≤ D ≤ +∞.
```

This test excludes negative zero as well as negative, infinite and NaN
areas. A finite area forces both rounded differences and their operands
to be finite. In each dimension the clamped intersection extent is at
most the magnitude of either source extent, even if both dimensions
are inverted. Monotone rounding preserves the product bounds. Doubling
the smaller area is exact on the unbounded binary grid, so `S` is at
least that large or overflows to infinity. Subtracting `I` and rounding
again cannot go below the smaller area.

Consequently one unsigned interval check per area suffices to take the
[guarded residual path](divide.md#subtracting-from-the-exponent) for
**every** pair. For example, with a double threshold of `0.7` the
floored binary32 cutoff `c` has word `0x3f333333`. Require all area
words in `[0x0d000000,0x7f800000)` and test

```
fma(-c, D, I) > bitcast_float(bits(D) - 0x0c800000)
```

There is no per-pair sign or exponent test. This works even when
`D = +∞`. In general let `e` be the exponent field of the floored
cutoff, `25 ≤ e ≤ 151`, and `k = 151-e`. The area lower bound is
`(k+1)<<23` and the bit subtraction is `k<<23`.

## A fused test at one half

For the full interval of double thresholds `[0.5, 0.5+2⁻²⁴)`, allow
areas down to **positive zero**. The comparison becomes

```
RN(I / RN(S-I)) > 0.5   ↔   fma(3, I, -S) > 0.
```

[`IoU.half_fused`](../AsIf/Optimizations/IoUHalf.lean) accounts for
both roundings. First, the quotient test reduces to `D < 2I`. For
finite `S ≥ 2I`, if `S < 3I`, the exact difference falls below `2I`
by at least half the preceding gap. Indeed `S` is a multiple of the
spacing at `2I`, which is either the minimum unit or twice the spacing
at `I`. In the latter case a half-gap tie requires an odd significand
at `2I`: its even predecessor wins the tie. For `S ≥ 3I` monotonicity
suffices. Finally `3I-S` is an integer multiple of the smallest
subnormal, so a positive result cannot round to zero. Overflow of `S`
always gives a false decision. This also handles `I=S=0`, whose
quotient is NaN. `half32` and `half64` instantiate the pair theorem.

[`IoU.verified`](../AsIf/Optimizations/IoUCheck.lean) composes the
geometry, arithmetic, promoted comparison and both 16-lane schedules.
It quantifies over all binary32 coordinate words, all binary64 threshold
words and an arbitrary supplied order. An unsupported threshold or
failed area check selects the scalar reference for the whole call.
The observable is the complete list of original IDs in score order.
The theorem starts after sorting. It models neither NaN payload identity
nor exception flags, trapping or non-default floating-point controls.
The reference uses a chosen NaN per precision and ordered comparisons.
This is a source-level theorem; the C++ implementation and physical ISA
are separate checks.

[`IoU.scan_correct`](../AsIf/Optimizations/IoUScan.lean) extends the
result to the scalar, live-mask and in-place compaction loops and all
four policies below. `IoU.twice` connects a rounded addition to the
power-of-two quotient theorem, including an overflowing addition and
an infinite or zero denominator. `compare_eq` proves agreement on the
actual rectangles belonging to the call, without a pairwise guard.

### Why the rounding points matter

These binary32 rectangles share the origin; the table gives their
opposite corners as hexadecimal words. The first box always has height
one. The three [kernel-checked witnesses](../AsIf/Optimizations/IoUCheck.lean)
use the actual rounded areas and intersections.

| First width | Second width, height | Double threshold | Hit | Failed alternative |
|---|---|---:|---|---|
| `3f800003` | `3f800003,3fffffff` | 0.5 | yes | `RN(3I) = S` loses a strict hit |
| `3fc00026` | `3fc00025,3fb6db6d` | 0.7 | yes | using exact `S-I` with the correct quotient midpoint loses a hit |
| `3f800001` | `3f800001,3fb6db6e` | 0.7 | no | `17I > 7S` gives a false positive |

`make iou-isa` compares [hardware](../tests/isa/iou.c) against the
[Lean evaluation](../tests/isa/IoU.lean), with an independent integer
quotient oracle. On the 9950X, all 8,192 binary32 pairs matched: 3,381
half, 2,211 residual, 2,266 area and 334 threshold fallbacks. Another
1,048,576 binary64 pairs checked the fused test against hardware and
integer quotient rounding. `make iou-all` visits both boundary probes
for **every** finite sign-clear binary32 `I`: the last float below
exact `3I` and its successor (zero and the minimum subnormal for `I=0`).
It substitutes infinity if the finite probe would violate `S ≥ 2I`.
Of 4,278,190,080 probes, 4,269,801,472 were unmodified. Hardware
division and the FMA agreed with the exact binary64 comparison throughout;
using `RN(3I)` instead changed 706,041,257 decisions. These are boundary
tests, not the frequency of differences on detector inputs.

## Replay

Use the pinned Nix environment on z (x86-64 Linux, CPython 3.14).
These optional fetches save public inputs privately under `.local/`.
The C++ program alone needs `make nms-fetch`; the detector fetch
includes that step. Run the steps in order.

```sh
make detector-fetch
make detector-capture
make nms-original
make -j2 nms-check detector-check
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

## CPU operator experiments

[Separate dispatcher registrations](../experiments/nms/operator.cpp)
combine three schedules and four arithmetic policies. The scalar controls
are [generated](../experiments/nms/scalar.py) from the checked upstream
source with its license. They keep the tensor slices, allocations, stable
sort and both suppressed-ID tests. The [two AVX-512 scans](../experiments/nms/scan.cpp)
pack coordinates and rounded areas into groups of 16 in score order.
The forward loop visits live bits from least to most significant and
updates the masks for later groups. The reverse loop packs survivors
over consumed boxes. Its last mask excludes all lanes past the current
survivor count. In both directions the second operand of `MINPS` and
`MAXPS` is the one that `std::min` and `std::max` retain on ties and
unordered comparisons.

| Suffix | Comparison for the half interval | Other supported thresholds |
|---|---|---|
| `stock` | Promote the rounded float quotient | Same |
| `floor` | Compare the same quotient with the floored float threshold | Same |
| `twice` | `I+I > S-I` in float | Guarded residual |
| `fma` | `fma(3,I,-S) > 0` | Guarded residual |

The two division-free policies have identical setup and guards. On
rejection, the whole call goes to `torchvision::nms`, including a fresh
sort if the area check failed after sorting. A trace build reports
the final path. Eight additional `sorted_` variants of the two vector
scans [test adjacent scores](../experiments/nms/order.h) for descending
order on contiguous inputs up to 1,024 boxes. On success they use a
constant identity table (8,192 bytes). Otherwise they use the library
sort. This shares all ten underlying SIMD loops between the sorted
and ordinary registrations.

The CPU experiment requires a native AVX-512 target,
ordinary float strided tensors, `1 ≤ n ≤ INT32_MAX`, masked exceptions,
nearest rounding and gradual underflow. The CPU wrapper defers unsupported
inputs and controls to the original operator. It assumes sufficient
memory (320 bytes per group for panels, plus order, output, and masks),
valid tensor storage and indices from the library sort. It has no runtime
ISA dispatch. The comparison covers inference outputs, excluding allocator
behavior, unsupported dispatch keys, exception diagnostics and sticky flags.

`make nms-check` passed on z. The [raw buffer tests](../tests/kernels/nms.cpp)
checked 82,408 scan calls and 6,018,142 returned indices with read-only
inputs, guard pages at either end, output canaries, shuffled permutations,
lengths 1–257 and selected larger lengths through 4,097. Invalid sizes
and schedules were also rejected. The same tests passed with
`-O2 -fsanitize=address,undefined -fno-sanitize-recover=all`.
The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
which [hides it from UBSan](compiler-audit.md).
Score
guards also check signed-zero ties and inject an inversion or a
signaling NaN at each position through length 257 and selected lengths
up to 1,024. The [dispatcher tests](../benchmarks/nms_check.py) matched
all 20 variants against the unmodified source on 663 controls and 18 captured calls,
both contiguous and stride two, in two link layouts and a trace build.
They include the three boundary witnesses above, ties, exceptional
scores and coordinates, inverted boxes, setup boundaries, and a separate
probe for all 15 non-default masked rounding/FTZ/DAZ combinations.
Trace counts were 7,190 fallbacks, 6,780 promoted, 6,010 floored,
910 doubled, 910 fused half and 5,440 residual. There were 2,736
successful identity checks, 16,936 library sorts in the vector wrapper
and 7,568 calls that skipped this wrapper's order step.

`make detector-check` runs the official Python model and replaces only
the NMS callback with `forward_fma`, `reverse_fma` or their `sorted_`
versions. For each layout
and the trace build, all three images matched the reference RGB, request
and ordered index hashes and every final box, label and score byte.
Trace checks found five residual calls and one half call per image.
The identity path applied to all 15 proposal calls, including a tie
in the third `astronaut` call. All three head calls required a sort.
Six tensor views at five thresholds and five invalid input controls
also matched the reference outcomes.

With the flags above, `.text` is 16,714 bytes for `nms-kernel.o`,
59,450 for `nms-operator-main.o` (all 20 registrations and the scalar
controls), and 11,461 for `nms-scan.o` (both directions, five rules).
The latter has SHA-256 `d2c0cfcecf65750ea13deef2dabdb698a7fbb5265811d37d6b12270a90b22992`.
In its disassembly, only the first two rules use `vdivps`, and only
the promoted rule uses `vcvtps2pd`. The fused half loops use `vfmsub231ps`;
the residual loops use `vpsubd` and `vfmadd213ps` with a negative coefficient.
These are inspections and native tests. No machine-code equivalence
claim is made for the dispatcher or the scan.
