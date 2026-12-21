# Paged and shared-prefix inference

[Reproduce](running.md#smol-paged-replay) · [Failure controls](inference-audit.md#two-tests-that-accepted-the-wrong-experiment) · [Original claims](claim-register.md)

CLM-021. On the pinned SmolLM2-135M Q4_0 workload, the tested paged
schedules reproduce the contiguous decision scores, tokens and live
K/V words. This result holds on the tested CPUs. It says nothing about
concurrent writes to a shared pool or a different attention reduction.

## What failed

The [inherited experiment](inference-audit.md#two-tests-that-accepted-the-wrong-experiment)
checked a different workload. Only eight of 64 purported greedy choices
were selected from scores. The old score hash `b493a82063dae7af` and
the reported 2.22× and 2.67× speedups do not characterize greedy serving.
The separate sampling test really did sample at all 64 steps, but it
compared only the last rows and timed different thread counts together
with caching. Its timing cannot isolate the benefit of sharing a prefix.
Neither test measured time to first token.

There was also a [silent failed append](inference-audit.md#a-failed-append-can-look-like-token-zero).
Since `1e7f3d55` the [append operation](../kernels/x86_64/llm_smol.h)
takes the next position, returns status and optionally writes scores.
Callers select tokens separately, only after success. A failed append
does not advance the sequence. The tests include exhaustion while
copying the last shared page and checks of the reference counts on
release. Pool membership, coherent live metadata, matching model and
exclusive mutation are caller responsibilities.

## Observed behavior

Runs at `1cbf3aad` and `ff67d3a7` used Clang 23.1.5 on the Ryzen 9
9950X and Apple Clang 21 on the M5 Pro. We checked the Q4_0 file against
the same [pinned SHA-256](../tests/inference/replay.py). Both schedules
walk attention in logical order in 16-position tiles. Requests are
interleaved sequentially. The eight participants parallelize computations
within a request.

| Test | Compared with contiguous on each CPU | Occupied pages |
|---|---|---|
| [Greedy](../tests/kernels/llm_paged_attn.c), 8 requests, 41 common + 4 private inputs, page size 8 | 64 tokens, 3,538,944 scores including one post-generation row per request, 2,442,240 live words per cache plane | 21 of 96 reserved, versus 56 private |
| [Sampled](../tests/kernels/llm_smol_serve.c), 4 requests, 32 common + 7 private inputs, page size 16 | 64 tokens and nucleus sizes, 3,145,728 scores, 1,244,160 live words per plane, retained parent prefix | 10 of 10, versus 16 private |
| Same, page size 7, order 3,1,0,2 | Same checks, with a partial last prefix page copied on append | 21 of 21, versus 32 private |

All listed comparisons passed. Greedy uses eight participants on both
paths and alternates request direction during decoding. The final
generated token is consumed, leaving 53 live positions. Both hosts
printed the same score checksum `ce6e75ea2d0f8abd`. This is weaker
cross-host evidence than a direct word comparison. The [checker](../tests/inference/pages.h)
also rejects a changed first score, an identical nonfinite value in
both copies, a sign change of zero in live K and a one-bit V change.
It ignores uncommitted capacity.

Sampling uses a single-thread contiguous control, eight participants
for paged inference, `T=0.8`, `K=40`, Min-P 0.05, Top-P 0.90 and
seed `0x20261220`. It consumes 15 of the 16 choices, leaving 54 live
positions per request. After checking both schedules against that
control on each CPU, we directly compared the two control traces.
All 22,536,448 bytes agreed. The stream contains IDs, all scores and
K then V for each request in order. SHA-256
`2727d48756f102479e57755242ec56cb1f2f6d7ae73e589de670b06b14e348b2`.
The sampler uses the same source on both hosts. Agreement cannot
detect a shared error in the sampling distribution.

For request 2's first row, adding fixed pseudorandom signs times
`10^-4`, `10^-3` or `10^-2` changed 0, 11 or 23 out of 1,000 coupled
Philox decisions respectively. The sign pattern changes between
magnitudes. These are different draws for one frozen row at each
magnitude. The previous extrapolation to 51% divergence over 64 tokens
assumed independent, identical per-step hazards. The experiment did not
test that assumption or measure actual 64-token trajectories.

### Which pages count?

Let `B` be the page size, `P` the common prefix length, `L > P` the
final live length and `R` the number of diverging children. For these
append-only schedules each child owns `ceil(L/B) − floor(P/B)`
pages in addition to the shared full pages. With a retained parent,
add `ceil(P/B)` pages once. With a released parent, add only
`floor(P/B)`. At `B=7` the retained partial page costs one more than
a full-page-only formula would predict. This counts live pages. Memory
reserved for empty pages, metadata, weights and workspaces is separate.

## What the Lean model covers

[The model](../AsIf/Optimizations/PagedAttention.lean) has total maps
for the pool and page tables. It proves preservation of a contiguous
representation under a write assuming no earlier logical block aliases
the destination. Isolation assumes the write is disjoint from the
sibling's active physical blocks. Neither premise proves the C allocator,
reference counts, fresh-page copying or failure behavior.

The tile and attention theorems transport equality of live reads through
the same pure computation. `tileEval`, scaling, addition, division and
multiplication are supplied functions. Batch independence follows
from mapping that computation over an immutable pool. The page savings
identity concerns given page counts. The split-order witness reuses a
LayerNorm proof about adding `(2^24,1,1)` in binary32. It shows how a
reassociation can matter. It does not derive those partials from a
particular attention input or require every correct algorithm to follow
one reduction tree.

Prefix sharing and copy-on-write are established techniques in
[PagedAttention](https://arxiv.org/abs/2309.06180). This study tests
their interaction with a specific arithmetic order and quantized model.
