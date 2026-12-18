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

The [serialized handoff and rejection test](retained.md#a-rejected-guess-can-change-a-later-token)
shows what can happen when the arithmetic changes with batch size.
On raw `c`, adding one incorrect comma guess changes stock greedy
generation from `, 2` to `, 1`. The stock verifier correctly discards
the guess, but its retained cache already differs. A second rejected
guess can hide the difference in the text.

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

## Executing the protocol

The [driver](../benchmarks/greedy.c) runs the [pinned SmolLM2 BF16
weights and llama.cpp](llama.md) on one CPU worker. Use these commands
in the Nix shell on z:

```sh
make llama-build smol-fetch
make greedy-native greedy-isa greedy-text
make greedy-reference greedy-check greedy-sanitize
python3 -B benchmarks/greedy_time.py --cpu 11 --check
```

`make bench-greedy` combines the native, Lean, image, trajectory,
sanitizer and timing-driver checks. The default CPUs are 11 for
inference and 6 for the controller. The [build rules](../benchmarks/llama.mk)
use Clang 23.1.5, `-O3 -march=native -fno-fast-math -ffp-contract=off
-fno-lto`; the two instrumented builds add `-O2` and ASan/UBSan.
The C driver, verification code and C matrix implementation are
instrumented in the model test. The external libraries, assembly and
C++ proposal code are outside that instrumentation.

There are three distinct controls:

* `greedy-plain` has no matrix or attention hooks. It generates the
  reference by consuming the prompt and continuation one token at a time
  with a scalar strict-improvement scan. Python also checks every choice
  by maximizing the actual returned scores with first-index tie breaking.
* The timed `serial` command runs one token at a time with pass-through
  matrix hooks, dispatch checks and the vector selector. `plain` in the
  [trial plan](../benchmarks/greedy-plan.md) denotes **target only** with
  one batched prompt, fixed-pitch mode U and one token per subsequent call.
  Both use the same driver as the speculative arms.
* With stock batching, the original 41-token input changes 431,620 of
  945,884 serialized bytes **at the end of that same prompt**, before
  consuming a different ID. With zero generation budget the stock and
  sequential cache SHA-256 digests are
  `64d391bb8addb0814c1b0a661443069dc280bc4028394b75eb0c8493a6bee522` and
  `7c86251733a54503c11c237f5f63eaeceed7d2e393d992bd165c4bab1fe87e87`.
  Asking for eight further tokens gives `3711 418 4962 28 351 253 3890 418`
  under stock batching and `2049 418 216 39 42 36 37 28` sequentially.
  Mode U with verification reproduces the sequential result. These
   observations alone do not separate the effects of the KV differences
   and the differing last prompt scores. [Restoring the same prefix in
   a second reader](retained.md) isolates the cache effect, including a
   two-token prompt with an identical first choice.

### Search and rollback

The [online proposer](../experiments/greedy/verify.c) appends the known
first token and looks for a previous occurrence of the last four IDs,
then three, then two. Within a length the last occurrence with a known
continuation wins. A 64-bit key has room for four 16-bit IDs. `L` copies
forward from that continuation, including overlap. `I` instead repeats
the search with a new suffix after each guess, always using the original
dictionary. `A` extends the chosen match backwards, then uses total widths
3, 6, 9 or 12 for matches of 2, 3–4, 5–7 or ≥8 IDs. The remaining budget
caps all proposals. For the two upstream controls a [small wrapper](../benchmarks/greedy_ngram.cpp)
passes the committed vector and last decision separately to the actual
[`common_ngram_simple_draft`](https://github.com/ggml-org/llama.cpp/blob/9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567/common/ngram-map.cpp#L49-L110).
The wrapper disables debug logging and truncates to the available room.
The comparison concerns proposal functions in the same verification
loop. It does not measure a separate server or upstream sampler.

The context has 256 cells, one sequence, and a batch and microbatch
capacity of 128. Each new token gets its explicit absolute position and
output flag. `llama_process` and `llama_synchronize` precede every score
read. After checking the returned offsets, the driver keeps one logit
vector of 49,152 binary32 words for the prompt and one for **each**
committed output. It removes entries from `prefix + kept` onwards with
`llama_memory_seq_rm` on sequence 0. Minimum and maximum positions must
match after each evaluation and rollback. The ordinary path asks only
for the final prompt scores. The diagnostic path also requests every
prompt row.

In diagnostic mode the second context consumes **all** proposed IDs
one by one. It saves a serialized copy at the last accepted position
before entering any rejected branch. The check compares each score word,
each choice, and the full sequence state at the end of the call. If a
suffix was rejected, the trimmed main state must equal the saved state.
The driver clears the second context, restores that snapshot, verifies
its bytes again, then continues. Comparisons use
`LLAMA_STATE_SEQ_FLAGS_NONE`. In this build the encoding for `n` cells
is `752 + 23052 n` bytes: a 16-byte header, `n` triples `(position,1,0)`,
16 bytes of configuration and 60 arrays of `n` 384-byte FP16 rows
with 12 bytes of metadata per array. [The independent reader](../benchmarks/greedy.py)
checks these fields and reconstructs every proposal from the committed
history. It compares the returned IDs, scores, live KV bytes, stop flag
and detokenized bytes to the separate reference.

### Coverage on the 9950X

* The [finite-row test](../tests/kernels/greedy.c) checked 797,160 short
  acceptance walks, 7,680 guarded arrays (16–65,536 entries) and 797,157
  draft walks in each build. Cases include subnormals, signed zeros,
  repeated maxima, overlapping continuations and conflicting matches.
  The [Lean consumer](../tests/isa/Greedy.lean) evaluated `Argmax.scan`
  and `Policy.accept` on 2,048 other walks with 10,230 native maxima,
  including 438 terminal and 779 rejected walks. Optimized and sanitized
  streams had SHA-256
  `17198f5ac8780e03a4743d5221da375ba3cf9a491c431c7aad4bf9ed3551ad0c`.
  This is a differential check against executable definitions.
* `greedy-text` matched all 12,684 fixed-tile bytes in both mapped
  layouts, plus the two earlier 4×2 tiles. It checked the 613-byte
  ggml function in all three executables and replayed the [decoded
  product equivalence](x86.md#from-individual-tiles-to-whole-matrices).
  The compiled selector, dispatcher, attention and runtime remain
  empirical. All scores used here were finite; the identification with
  native comparisons requires that condition and default MXCSR controls.
* The [boundary cases](../benchmarks/greedy_check.py) force all retained
  lengths 1–12 for a width-12 proposal, include end markers at the first
  position, within a block and at the budget, and reach the last cell
  with 128+128 positions. The 29 cases checked 20,054,016 returned score
  words, 31,764,412 final state bytes, 1,452 shadow rows and 14 restores.
  Diagnostic tapes are disallowed in timing runs. Three executables
  each rejected nine malformed command or CPU controls.
* The [12 fixed requests](../benchmarks/greedy_inputs.py) contain 571
  prompt IDs and produce 705 more. Each optimized layout matched all
  172,228,608 returned score words and 163,161,072 final state bytes
  across 60 arm/input combinations. The 57 additional diagnostic requests
  on the first layout checked 8,002 rows (393,314,304 score words),
  2,622 state comparisons covering 5,289,455,088 bytes and 305 restores.
  `serial` already processes every row separately and is omitted from
  those 57. The ASan/UBSan build reproduced the boundary, ordinary and
  diagnostic counts and digests. The [reference file](../benchmarks/greedy-reference.jsonl)
  contains the IDs and SHA-256 digests, with no large tensors or weights.

Correctness here means matching this greedy model. It often fails the
task it was given: it kept `total`, `Friday` and `London` in the three
edit requests. High draft acceptance can reflect that copying behavior.
The [paired timings](greedy-results.md) separate the cost of the full
request from generation, including the cases where verification lost.
