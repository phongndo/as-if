# Greedy decoding with batched verification

Suppose the last committed row chooses token `A`. Draft `B C D` from
the history ending in `A`, and evaluate `A B C D` together. Row `A`
chooses `B` and row `B` chooses `X`. Keep `A B`, including **both**
score vectors. Remove the cache entries for `C D` from every layer.
The next call must start with `X`, even if row `D` would have chosen
something else.

The [Lean proof](../AsIf/Optimizations/Greedy.lean) compares the resulting
sequence of `(token, score vector)` pairs and the final key/value cache
in every layer with processing one token at a time. It covers any draft
function on the committed history and known next token. The number of
errors made by that function can affect cost without affecting the
result. Check with `make check replay`.

## Causality and state

In [Causal.lean](../AsIf/Semantics/Causal.lean), `step` sends one input
through the entire stack. In contrast, `batch` visits each layer once,
projects every new position into the cache, then answers each query
from its own visible prefix. A position's index is the old cache length
plus its index in the batch. Position-dependent projections and queries
are allowed. Each can include arbitrary arithmetic, weights and residual
connections. `masked_eq` shows how an ordered online fold that skips
masked entries before arithmetic can implement a prefix fold even in
the presence of arbitrary trailing padding.

* `Layer.batch_cons` peels one token out of this layer-wise evaluation.
  The head sees precisely the cache it would have seen on its own. The
  tail starts with the updated cache and keeps the same position indices.
* `batch_cons` lifts that identity through any number of layers.
  `Model.evaluate_teacher` gives all the prompt rows and cache contents.
* `Model.discard` keeps the first `k` output rows and trims the last
  `n−k` entries from every layer after a batch of `n`. This gives exactly
  the state and rows of `k` individual steps, even for `k = 0` or `k = n`.
  There is no hypothesis that the rejected suffix is plausible.

These are statements about a deterministic causal computation with
the **same per-position functions** in every execution. In particular
the arithmetic used to produce one row must be independent of the
shape of the batch. A library that changes reduction trees, performs
arithmetic on masked entries, or includes hidden mutable state needs a
separate argument. [The 41-token example](matrix.md) shows why this
matters. The [decoded matrix kernels](x86.md#fixed-pitch-tiles) address
one component of that argument. The proof here has no premise that the
optimized execution already agrees with a sequential decoder.

## Acceptance and stopping

`Policy.accept` starts with the last committed scores. The row produced
by proposal `i` validates proposal `i+1`, never proposal `i` itself.
`kept_prefix`, `pending` and `boundary` identify the retained prefix,
the scores for the next decision, and the first mismatch when there is
one. If a chosen token is an end marker, keep that token, its scores
and its cache entries, then stop. A limit of zero requires no calls.

`Model.committed` gives the state immediately after rollback.
`Model.resume` says that following it with ordinary decoding for the
remaining budget produces the complete reference result. This includes
proposals rejected at their very first token. In `Model.speculate`
the first token is already known, ensuring at least one committed token
per call (`progress`). This accounts for the correction after rejection
and the extra decision after a fully accepted block, without leaving a
pending unevaluated token at the budget boundary. `Model.greedy` proves
equivalence for the whole run and `Model.request` includes the prompt.

The policy can be any deterministic choice and stopping rule of these
types. For actual greedy decoding, [Argmax.lean](../AsIf/Optimizations/Argmax.lean)
proves that a left-to-right strict-improvement scan selects the **first**
maximum. `Tree.first_eq` allows an arbitrary tree of maxima, including
duplicate leaves, followed by an ordered search for the first index with
that value. The tree must cover every index and no other. `certify`
instead checks one proposed ID: every earlier entry must be strictly
smaller and every later entry at most as large. `Argmax.greedy` combines
the tree version with batched verification over [floating-point ranks](../AsIf/Float/Ordered.lean).
The two zeros tie. For native comparisons we require finite scores;
rank zero assigned to NaNs would have different semantics.

## Related work and scope

* [llama.cpp's speculative decoding guide](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/docs/speculative.md)
  describes `ngram-simple`, map variants and iterative next-token
  lookup. These proposal strategies already exist. Batch invariance is
  also an explicit goal of upstream work such as
  [#31504](https://github.com/ggml-org/llama.cpp/pull/31504) and
  [#32081](https://github.com/ggml-org/llama.cpp/pull/32081).
* [Li, §§3–6](https://arxiv.org/html/2610.03228v2#S3) tests how a
  current execution path and retained state can independently affect
  future decisions. Identical visible IDs can conceal state divergence.
  In the 24-task RTX study, request speedup was 1.742× over ordinary
  execution and 1.035× over the matched target path. This motivates
  charging both prompt and generation work and keeping a matched
  target-only implementation as a separate baseline.
* [Chordiya, §§4–7](https://arxiv.org/html/2607.17283#S4) discusses
  the row offset, rollback, and how the actual cost of verification
  changes with batch size. That study includes distributional tests
  for stochastic sampling. Our theorem is about deterministic choices;
  it makes no claim about a sampling distribution or random stream.

The logical cache consists of live ordered cells, with no allocation
history, free slots or allocator cursor. A diagnostic comparison of
serialized sequence bytes must separately check logits and later
continuation. It cannot establish that unused memory or all runtime
state is identical.
