# Which vocabulary rows can an exact decoder skip?

[Replay](running.md#exact-head-replay) · [Qwen3 trajectories](qwen.md) · [Kernel](../kernels/head.h)

## When the first tests let a wrong answer through

At `e34a2cc4`, changing either tie comparison in `head_choose` to a
strict score-only test passed the synthetic checks. Recompile just the
native kernel after replacing `!head_better(upper[i], i, best, winner)`
with `upper[i] <= best`, or separately `head_better(score, i, best, winner)`
with `score > best`. In both variants, use the following BF16 input.

| Row | First weight | Second weight |
|---|---:|---:|
| 0 | `3f00` | `0000` |
| 1 | `3f00` | `3f80` |

With input (`3f80`, `0000`) both exact scores are 1/2. The estimate
prefers row 1, while the upper endpoint for row 0 equals the exact score
of row 1. The unmodified path visits both and chooses 0. The first
mutation skips row 0. The second visits it but keeps 1. These are
deliberately injected failures. The original comparison is correct.

Another surviving mutation replaces the `0x3f80` limit of `head_pack`
by `0x4300`. With a zero activation and weight rows 0 and `3f81`, the
invalid second weight can evade later checks because the scorer never
needs its exact dot. Contract rejection belongs at packing time.

The revised [checker](../tests/inference/qwen/screen.py) exercises both
paths, decodes every BF16 word in both positions against exact binary64
scaling of the embedded FP32 bits and compares the root operation with
Python's integer square root around perfect squares. It reconstructs
centers and radii with unbounded integers on the small synthetic cases
and one query per larger width. In a repeat mutation run all three
changes failed, as did setting both implementations' radii to a constant
`2^117` which preserves containment but defeats pruning. An ASan and
UBSan build on z passed the extended synthetic suite. None of those
mutations is in the production path.
