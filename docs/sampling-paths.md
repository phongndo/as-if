# What sharing a seed measures

**CLM-034.** On one Qwen3-8B request, changing just the prefill schedule
changes 35.63616% of four-token sequences when both decoders use the
same 32-bit seed, uniformly weighted. The corresponding distance
between the two string laws under independent fresh uniform draws
within each decoder is 6.14335%. These answer different questions.
Neither measures answer quality. [Replay instructions](running.md#finite-draw-replay)

## One draw

Use the [finite sampler](sampling.md) with N = 2²⁴. For the two
lists of candidates, let aᵢ and bᵢ be the counts of draws selecting
ID i. Include zero counts for missing tokens. A coupling is a joint
choice of the two IDs with these specified marginal frequencies.
No coupling can place more than min(aᵢ,bᵢ) draws on (i,i). Assign
that many slots for each common ID, then pair the remaining slots
arbitrarily. The residual supports are disjoint. This realizes the
minimum mismatch, total variation (TV), exactly on this finite grid.

* **Same draw** takes the intersection of the two intervals for each
  ID in the sampler's probability order. A rank swap can move both
  intervals even when their lengths barely change.
* **ID order** repacks the **integer counts** in ascending ID order.
  This preserves each one-step law over a uniform grid. Reordering
  binary32 additions could change that law. Repacking changes the
  seed-to-token function. It cannot be used as a bit-preserving
  replacement for the current sampler.
* **TV** uses optimal *pair-specific* matching. It can require knowing
  both distributions. A fixed independently implemented sampler faces
  a different optimization problem.

For the last distinction, assign each possible draw to one token.
This is exactly a memoryless worker-task assignment with N workers
and demands equal to the integer counts. The worst disagreement/TV
ratio over all pairs is the largest number of draws reassigned by a
one-unit transfer. The forward bound follows by decomposing any pair
into transfers along excesses and deficits and applying the triangle
inequality. The reverse follows by taking a maximizing transfer.
For all count laws on five labels and N ≥ 3, a factor below three
is impossible by [the ICALP 2020 lower bound, Theorem 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.99/LIPIcs.ICALP.2020.99.pdf).
[Berger et al.](https://arxiv.org/abs/2008.10709) give polylogarithmic
upper bounds and a Ramsey obstruction as the number of labels grows.
These are established results, independently rediscovered here in
weaker forms. Those hard distributions need not be reachable from a
particular top-K or min-P filter.

A simple bound for sparse distributions is useful for the ID-order
variant. With at most k positive tokens per side, at most k times TV
can disagree. To see this, work in counts and put D = N TV. Every
prefix offset is at most D in absolute value. With identical supports,
the union of the gaps between corresponding boundaries has size at
most (k−1)D. Otherwise there are at most k−1 shared positive labels.
For each, overlap falls short of the smaller interval's length by at
most D. If one interval contains the other there is no loss, and
otherwise a shift of an endpoint bounds the loss. Adding these losses
to D proves the bound. It is sharp for arbitrary sparse counts with
N ≥ k. Move one draw from the first to the last ID across k−1 common
nonempty intervals, leaving all intermediate counts unchanged. This
is a bound for a common fixed ordering. Independently sorting by
decreasing probability admits [a zero-TV counterexample](sampling.md#equal-frequencies-opposite-decisions).

## From cylinders to stopped strings

Use fresh independent uniform draws at each depth. For a shared token
prefix h write a(h,i) and b(h,i) for the conditional counts. For each
extension i, multiply the two path masses separately. EOS is absorbing
and supplies N identical continuations at each later depth. For a
given full string the maximum number of matching draw sequences is

* **unrestricted** — the minimum of the two products of conditional
  counts, by applying the one-draw matching argument to whole strings
* **conditional at each step** — the product of the conditional minima
  if each decoder must have its own prescribed next-token law given
  the *joint* past.

For the second statement, restrict attention to joint histories with
a common prefix. At each such history no more than the conditional
minimum can choose a particular next ID together. Induction bounds
the diagonal mass for any full string. The construction above applied
at each shared prefix attains every one of these bounds simultaneously.
After disagreement, independent continuations preserve both marginals.
One may instead couple the two remaining laws by any fixed matching
at each pair of different prefixes. Unrestricted whole-string matching
can condition on future draws and need not respect the stronger
requirement. This distinction also appears in
[maximal agreement couplings](https://arxiv.org/abs/1608.01511).

Sum over shared strings and subtract the result from N raised to the
depth. Dividing by the same power gives probability of **any first
disagreement by this depth**, not just different IDs at the last
position. For a specific same-draw implementation, replace the minimum
at each step by the integer overlap for that ID.

## Frozen prompt, live conditional states

The [Qwen3 study](qwen.md) pins the real BF16 weights, tokenizer
and custom eager decoder. This experiment uses one CPU thread,
PyTorch 2.16.0+cpu and the 22 raw token IDs of
[`held`](../tests/inference/qwen/prompts.json). Compare prefill of
all 22 tokens at once with 21 followed by one. Both decode one token
at a time. Scores are 151,936 BF16 values widened to binary32. We use
the as-if sampler on all rows, including reserved rows. This is not
a claim about default generation in Transformers or any vendor API.

For every prefix possible under **both** laws, [branch.py](../tests/inference/qwen/branch.py)
computed the two next-score vectors. Prefixes with zero probability
under one law cannot rejoin as equal strings. Pruning prefixes
impossible under just the shared-draw coupling would be unsound.
Example after IDs 10613 and 311, the two path counts are
`551754 × 12135661` and `609882 × 11318428`. Both are positive,
the product of minima is smaller than their minimum by 450,911,576,682,
and the original shared-draw intersection is empty.

The [compact evidence](../tests/inference/evidence/held.json.gz)
contains 165 paired states, two ordered conditional count lists per
state, hashes of the complete score vectors, separate K and V digests,
runtime metadata and source hashes. All three digests differ across
the two prefill plans at each paired state. No EOS occurred in these
supports. [joint.py](../tests/inference/joint.py) gives the following
percentages from integer arithmetic.

| Tokens | Common strings | String TV | Conditional minimum | Same draw | ID order |
|---:|---:|---:|---:|---:|---:|
| 1 | 12 | 4.566467 | 4.566467 | 22.466481 | 14.569592 |
| 2 | 37 | 5.045718 | 5.527280 | 23.199094 | 15.597600 |
| 3 | 115 | 5.388900 | 6.588960 | 25.169470 | 17.094934 |
| 4 | 365 | 6.143355 | 8.068862 | 35.636553 | 19.544876 |

ID order worsens the local mismatch at 22 of the 165 states and ties
at 96. At history (6966,705) the mismatch grows from 1,234,146 to
2,070,893 draws. These states do not have equal visitation probabilities.

### Checks and weaknesses

* The first traversal resumed from depth two. An independent fresh
  traversal on the same Ryzen 9 9950X reversed the order of both plans
  and siblings. Every paired row, including raw scores, compared
  byte-for-byte. Only the order flag in the manifests differed.
  The decoder and libraries are common dependencies.
* On all 330 score vectors, the [integer oracle](../tests/inference/law.py)
  evaluated the same intended polynomial and rounding order
  independently of C, checked every probability, reconstructed
  filters and cuts, and compared all N branch results per vector.
  The retained summary does not contain the raw score vectors. A
  fresh capture requires weights. No mathematical accuracy guarantee
  for the polynomial or the decoder follows.
* [Negative controls](../tests/inference/test_joint.py) check grid
  totals, duplicate IDs, missing and unreachable prefixes, stopping
  and exact agreement by enumerating all pairings of small trees.
  A normalized redistribution or an exchange of sibling payloads
  can change distances while preserving the selected seeded example.
  The structural verifier alone will accept such a different tree.
  The retained byte identity and fresh full replay serve separate
  roles. A digest cannot show that a decoder assigned the right
  scores to a prefix.

## All 32-bit seeds, request 0

The actual generator uses the same key across several counters.
We therefore also ran [a partitioned enumeration](../tests/inference/seeds.py)
of **all** 2³² seed words with the checked conditional tables.
No assumption about independence of high bits is needed for these
counts. Each row below is cumulative.

| Tokens | Original mapping | ID order |
|---:|---:|---:|
| 1 | 964,913,897 | 625,757,232 |
| 2 | 996,378,493 | 669,906,052 |
| 3 | 1,080,995,386 | 734,218,089 |
| 4 | 1,530,561,286 | 839,440,746 |

On the [64 partitions](../tests/inference/evidence/held-seeds.txt)
the x86-64 Clang 23.1.5 run with a constant-rank shortcut agreed
byte-for-byte with the Apple M5 Pro Clang 21 run scanning the intervals.
The CPU replays share the frozen tree, C Philox and transition compiler.
Small samples also agree with the independent Python implementation.
The full Qwen3 model was evaluated on the Ryzen. A difference between
these counts and the table under independent draws is expected. Neither
calculation is a statistical estimate over prompts or a PRNG quality test.

For a local check, `make smol-seeds` builds the enumerator, runs small
samples and verifies the retained counts. It does not enumerate 2³²
seeds again. After that target, use
`python3 -BO tests/inference/seeds.py --sweep build/held-seeds`
with a fresh output directory for the full domain. Reusing a directory
resumes its completed partitions. The [fresh-draw calculation](../tests/inference/joint.py)
uses the same tables and no seeded generator. At four tokens its
35.636553% same-draw disagreement and 6.143355% string TV have a
different sample space from 1,530,561,286 mismatches in 2³² seeds.

### Holding punctuation fixed

After the prefix `14283 518 432`, the first plan allocates draws in
order `13 → 8445537, 11 → 7223865, 448 → 1107814`. The split plan
gives 8,388,608 each to 11 then 13. Of N draws, 16,720,287 change
ID, while only 1,164,743 have to change to reproduce the second
distribution. We selected seed 6 **after** inspecting seeds 0 through
6 for this history. In [live decode](../tests/inference/qwen/seeded.py)
the production C sampler selected the three tokens above, then
a comma (11) versus a period (13). The first four state and score
digests and counts matched the frozen evidence.

We also fed each punctuation choice into both states, leaving subsequent
sampling unchanged. After the comma, the next 20 sampled tokens all
matched, although between 121,570 and 144,957 of 151,936 logit words
differed at each step. After the period the very next draw chose
IDs 362 and 3555. The [two-by-two intervention](../tests/inference/qwen/evidence/seed6.txt)
reproduced in reverse evaluation order. Once histories diverge, their
later logits mix different text and arithmetic effects. The matching
suffix is one example. Multiplying same-draw probabilities along that
chosen history would not give an unconditional probability of survival.

## Smaller-model control

For the pinned [SmolLM2 Q4_0 trace](paged-attention.md), add a
deterministic signed perturbation to each frozen score, rounding each
addition in binary32. Masks differ across amplitudes. For request 2
at step 0 the complete one-step counts were as follows.

| Magnitude | TV × N | Same draw × N | ID order × N | Changed in 1,000 fixed counters |
|---:|---:|---:|---:|---:|
| 0.0001 | 1,033 | 1,596 | 2,533 | 0 |
| 0.001 | 9,892 | 334,007 | 27,464 | 11 |
| 0.01 | 104,030 | 592,590 | 244,537 | 23 |

Both CPUs checked all probabilities and all final draws for this
row and its three variants. On [all rows](../tests/inference/evidence/draws.txt)
the two CPUs produced identical summaries. Each `smol` line gives
request, step, perturbation index, two nucleus lengths, the three
integer distances in table order, and the sample count. Each `qwen`
line uses a label and omits the sample count. Other rows use the native
probabilities with independent filter and cut checks. Reusing logits
after a hypothetical disagreement is only a row experiment.

### Interpretation and prior art

Order dependence of categorical inverse sampling is known, including
[Oberst and Sontag's counterfactual examples](https://proceedings.mlr.press/v97/oberst19a/oberst19a.pdf).
[Shared Gumbel noise in language models](https://arxiv.org/abs/2411.07180)
specifies another coupling.
[Angel and Spinka](https://arxiv.org/abs/1903.00632) study simultaneous
coupling with shared randomness. Their randomness budget differs from
mapping exactly N equally likely inputs to fixed counts. Optimal
couplings also appear in [speculative decoding](https://arxiv.org/abs/2310.15141).
The contribution here is empirical and methodological. It connects
a particular finite arithmetic implementation to every jointly
reachable history of a short live run, and then to every seed for one
request. It establishes no priority claim for coupling theory.
