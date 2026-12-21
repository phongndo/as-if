# Low precision, routing and training sums

Four small computations whose result usually depends on order or tiling, and
a rule for each that removes the dependence. The inputs are synthetic and
fit in one core's cache. Nothing here measures a model, a distributed run or
output quality. No archived timing exists.

| Computation | Rule | Lean covers |
|---|---|---|
| MXFP4 dot (`E2M1` codes) | Accumulate integers. Shift one operand by 12 for the unsigned `VPDPBUSD` input and subtract the correction | The shift identity, and a bound of 4,608 on a block of 32 |
| FP8 dot (`E4M3` codes) | Scale each code by 2⁹ and accumulate in 64-bit integers | A bound below 2⁴¹ on a block of 32 |
| Top-K expert routing | Break equal scores by the lowest index | Any scan order gives the same selection when equal indices mean equal entries |
| Sum of worker gradients | Convert to fixed point and add integers | Splitting the list of workers keeps the sum |

The proofs are in [FP8MXFP4](../AsIf/Optimizations/FP8MXFP4.lean),
[MoETopK](../AsIf/Optimizations/MoETopK.lean) and
[DetTraining](../AsIf/Optimizations/DetTraining.lean). They are integer and
list facts. No theorem covers the C kernels, the conversion of a gradient to
fixed point, or saturation. The training file also states that a loop can
stop and resume, and that independent parameters can be updated in any
grouping. Both follow directly from how the loop is defined.

## Check

[`llm_frontiers.c`](../tests/kernels/llm_frontiers.c) fails if a rule does
not hold on its fixed input. `make llm-frontiers` runs it. On a Ryzen 9 9950X
on 2026-12-21:

| Test | With the rule | Without it |
|---|---|---|
| MXFP4, 1,024 × 1,024, VNNI against scalar | 0 of 1,024 words differ | not tested |
| FP8, 4,096 terms, forward against reversed | `488d1106` both ways | binary32 sum gives `488d1106` and `488d110c` |
| Top 8 of 256 with many ties, one scan against four merged shards | same experts | not tested |
| 1,024 gradients from 8 workers, forward against reversed | 0 differ | 619 differ in binary32 |
| 16 AdamW steps against 8 + 8 with a saved state | same words | not tested |

`moe_tie_order_flip_counterexample` in the routing file shows that a plain
strict comparison picks a different expert when tied scores arrive in another
order.

## Limits

- Fixed-point gradients must stay within the chosen range. The test uses
  magnitudes below 0.33.
- Order independence does not make a sum more accurate.
- The two dot products fix a block layout. A different block scale changes
  the result.
- Earlier runs on Apple, NVIDIA and TPU hardware have no tracked log. See the
  [accelerator notes](accelerators.md).
