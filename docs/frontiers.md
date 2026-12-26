# Low precision, routing and training sums

These tests separate exact integer reductions from the floating-point
operations around them. They use synthetic inputs in one process. They
give no model timing, distributed training result or quality estimate.

| Computation | Rule | Lean covers |
|---|---|---|
| MXFP4 dot (`E2M1` codes) | Accumulate integers. Shift one operand by 12 for the unsigned `VPDPBUSD` input and subtract the correction | The shift identity, and a bound of 4,608 on a block of 32 |
| FP8 dot (`E4M3` codes) | Scale finite values by 2⁹ and map both NaN codes to zero | Absolute integer sum at most 1,683,627,180,032 on a block of 32 |
| Top-K expert routing | Break integer score ties by the lowest index | Any scan order gives the same selection when equal indices mean equal entries |
| Sum of worker gradients | Convert to a common fixed-point scale and add integers | Commutativity, associativity and splitting the worker list for equal-length vectors |

The proofs are in [FP8MXFP4](../AsIf/Optimizations/FP8MXFP4.lean),
[MoETopK](../AsIf/Optimizations/MoETopK.lean) and
[DetTraining](../AsIf/Optimizations/DetTraining.lean). They are integer and
list facts. No theorem covers the C kernels, the conversion of a gradient to
fixed point, or saturation. The training file also states that a loop can
stop and resume, and that independent parameters can be updated in any
grouping. Both follow directly from how the loop is defined. The
integer bounds in CLM-017a also include the [Q4×Q8 case](quantdot.md).
They allow splitting a block before scaling. They give no permission to
reorder rounded block updates.

## Check

The table records the earlier comparison on a Ryzen 9 9950X on
2026-12-21. Agreement between two paths can hide a common error.
The current [native test](../tests/kernels/llm_frontiers.c) adds the
independent checks below. Run it with `make llm-frontiers`.

| Test | With the rule | Without it |
|---|---|---|
| MXFP4, 1,024 × 1,024, VNNI against scalar | 0 of 1,024 words differ | not tested |
| FP8, 4,096 terms, forward against reversed | `488d1106` both ways | binary32 sum gives `488d1106` and `488d110c` |
| Top 8 of 256 with many ties, one scan against four merged shards | same experts | not tested |
| 1,024 gradients from 8 workers, forward against reversed | 0 differ | 619 differ in binary32 |
| 16 AdamW steps against 8 + 8 with a saved state | same words | not tested |

### Independent checks

- **MXFP4.** Decode sign, exponent and fraction directly. Apply the two
  scale exponents to the integer dot and accumulate blocks in the original
  order. Check the scalar and fast paths separately. The fixture uses
  normal scales.
- **E4M3.** Check all 256 code conversions. For the fixed 4,096-term
  vector, binary64 can represent every partial sum exactly because in
  units of 2⁻¹⁸ the sum of absolute products is at most
  `4096 × (448 × 512)² < 2^48`. Round that sum once and check both orders.
  The two binary32 control words in the table must also match.
- **Top-K (CLM-022a).** Count how many entries outrank each expert and
  check both IDs and score words against the scan and the four-shard
  merge. The test includes all 243 five-expert rows over {−1, 0, 1},
  with both zero signs represented and every K from 1 to 5. The Lean
  scan theorem supplies no shard-merge proof. Without the tie rule,
  `moe_tie_order_flip_counterexample` changes the winner. Even with it,
  the [C comparator](../kernels/x86_64/llm_frontiers.h) leaves NaN
  unordered. At K = 1 with scores NaN and 1, whichever arrives first
  survives. The test uses finite scores.
- **Gradients (CLM-022b).** Round each gradient to the nearest integer
  in units of 2⁻²⁴, with ties to even. Compare each conversion against
  truncation followed by a check of the fractional part, then check
  forward, reverse and balanced integer sums. The test requires exactly 619
  binary32 disagreements. Integer order independence follows from the
  three laws above. The number 619 depends on this generator and order.
- **AdamW.** Copy the state after eight steps and continue with the
  same gradients. Compare all parameter and moment words and both
  accumulated powers against the uninterrupted path. The
  [integer reference](../tests/training/adamw.py) rounds each binary32
  operation independently. `python3 -BO tests/training/adamw.py`
  regenerates the six fingerprints for parameters and moments at
  steps 8 and 16 and checks the C constants. Fingerprints can collide.
  The resume comparison itself checks individual words.

## Limits

- Each conversion and every intermediate integer sum must fit. The
  fixture uses eight gradients of magnitude below 0.33 per parameter.
- Order independence does not make a sum more accurate.
- The two dot products fix a block layout. A different block scale changes
  the result.
- The [T4 pilot](../tests/colab/evidence/t4-pilot.txt) records two FP8
  words, MXFP4 and routing digests, gradient disagreement counts and a
  final AdamW parameter digest. The [CUDA suite](../kernels/cuda/asif_h100.cu)
  prints the binary32 count but only gates the integer count. It does
  not run the CPU resume test. No Apple or TPU run of this panel has a
  tracked log. See the [accelerator notes](accelerators.md).
