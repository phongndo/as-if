# Preserving greedy generation in SmolLM2

**Primary comparison:** the three edit requests in `edit`, fixed-pitch
target only (`plain`) versus the same target with adaptive history lookup
(`adjust`). Primary metric: time for a complete resident request. Analyze
the randomized pairs in each input and link layout separately. Retain
every prompt, including any on which no accepted draft or speedup occurs.
The small inputs are [fixed here](greedy_inputs.py) before generating
their responses. There is no claim about edit quality or how often
these workloads occur.

## Contract and scope

Use the [same library, BF16 weights and compiler settings](../docs/llama.md)
as the matrix study: f16 KV, one CPU worker, one sequence, context 256,
`n_batch = n_ubatch = 128`. Generate greedily until the first EOG or
64 new tokens; consume even that last token. No sampling, other requests,
cross-request cache sharing or external drafts. CPU 11 on z, controller
on CPU 6. Keep the standard and reversed link layouts. Build the
`ngram-simple` proposer from the pinned `common/ngram-map.cpp`; disable
its debug log. The wrapper materializes a history vector each call.

Every arm must match the separate noninterposed one-token executable
on prompt IDs, last prompt scores, generated IDs, stop status, all
generated score words, serialized sequence bytes and decoded output.
Forward the prompt in one call except for `serial`. Use the preset
chat template for chat inputs and the ordinary tokenizer for raw
inputs. The inputs have no answer or proposal tape. A diagnostic run
must also check uncommitted branches and every commit boundary against
a second, one-token context. Allow no such reference calls inside
timing runs. Check that the original 41-token negative control still
diverges under stock batching. Stock batching is ineligible as an
exact timing baseline.

## Comparisons

Use `SUITES` in the input file in order. Only `edit` is primary. The
three seeds 11, 29 and 47 assign three **different** prompts per group;
they randomize arm order, never generation. `question` and `code` probe
generalization and `pattern` intentionally stresses repetition. Also
compare the pinned upstream proposal routine (default and smaller
window), fixed widths, iterative lookup, the one-token reference path,
forced ggml rows, matching compiler kernels, deliberately poor drafts,
and the short upstream control on repetitive input. These comparisons
isolate the effect of speculation from the cost of prompt processing
and of changing matrix implementations. Report realized call counts,
accepted guesses, proposed guesses and rollback, separating the known
first token from any speculative gain.

## Timing

The complete request starts before clearing sequence memory. It includes
prompt formatting and tokenization, model processing, score retrieval,
decision, drafting, batch construction, synchronization, dispatch and
position checks, keeping the requested score copies and proposal IDs,
rollback, and final detokenization. The secondary generation interval
runs from the last prompt score copy to the final commit, including the
first choice. Report both paired ratios from the same calls. Exclude
loading and context creation, reading commands, serializing the final
cache, diagnostics, IPC, hashing and analysis. Use `CLOCK_MONOTONIC_RAW`.
Check the actual output SHA-256 for every measured call. Record both
arm times and thread wait counters, including warmups.

Follow [the host and statistical protocol](README.md): one complete
request per sample, check at least 500 µs in calibration, randomized
order within 30 paired blocks, 10,000 paired bootstrap resamples,
per-window and overall CPU and runnable-wait limits, including the
inference thread's own samples as in [the tile study](tiles-plan.md).
Exclude an entire session on any limit violation and retain the reason.
No timing-driven resizing, pooling across prompts or changes to the
primary arm. The benchmark implementation and all preflight hashes
must be checkpointed on a clean revision before timings.
