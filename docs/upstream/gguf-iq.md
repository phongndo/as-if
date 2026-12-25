# Draft llama.cpp discussion on IQ3 file creation

Unsent. The [IQ patch](../../benchmarks/gguf_quant/iq/lanes.patch) depends
on this study's [K patch](../../benchmarks/gguf_quant/lanes.patch).
Keep the two comparisons separate.

## Proposed discussion

Can we batch the distance calculations for nearby candidate scales in the
IQ3 neighbour search? The [prototype](../gguf-quant.md#the-iq-types)
computes per-level errors once, shares a neighbour list among scales that
land on the same table point, and retains the scalar order for choosing a
winner. Ties keep the earlier candidate. This builds on the problem
addressed by [IQ2 caching](https://github.com/ggml-org/llama.cpp/pull/31910).
[IQ4 halfway points](https://github.com/ggml-org/llama.cpp/pull/31201)
accelerate a different search.

With an importance matrix on a quarter of Qwen3-1.7B, eight threads and
warm files, the [two sessions](../../benchmarks/gguf-quant-iq-plan.md)
gave 2.699–2.701× for IQ3_XXS and 2.787–2.794× for IQ3_S with AVX2 copies.
The comparison was against a build that already has our K changes and AVX2
copies. These are times for creating files, with the same file digest in
each comparison. The CPU, compiler options and input size restrict the result.

Would you consider a standalone change for these two formats if it writes
identical files against the current tree? The [scale proposal](https://github.com/ggml-org/llama.cpp/pull/35058)
touches the same code. The reference must be fixed before comparing outputs.

## Before submitting

Extract a standalone IQ change. Repeat the [block and file comparisons](../../tests/kernels/gguf_quant_iq.py)
with the recipient's release options, then time plain stock against that
change on the full model. Keep the control for ties and report any changed
file. [LaneSearch](../../AsIf/Optimizations/LaneSearch.lean) establishes
properties of the abstract search. Shared lists, lookup tables, dispatch
and the compiled C still require testing. The archived comparison can be
checked offline with `python3 -B benchmarks/gguf_quant_evidence.py --iq`.
