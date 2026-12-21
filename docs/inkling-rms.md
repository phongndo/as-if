# RMSNorm on the Inkling 2 Mini path

Matching the sum of squares cannot always reconcile CPU and Metal. A
16-element row with seven ones, nine zeros and zero epsilon has exact
mean `7/16` in both precisions. On the Apple M5 Pro the CPU scale was
`3fc18490`. Metal returned `3fc1848f`. **No nonnegative binary32 denominator
has that rounded binary32 reciprocal.** The latter word is the correctly
rounded real reciprocal square root in this example.

This observation matters when optimizing an existing program. A more
accurate single rounding can still violate a two-operation contract.
The [ordered CPU optimization](ordered-mean.md) retains both roundings
and parallelizes a different part of the calculation.

## Three targets

Use binary32 data, round to nearest with ties to even, and write `R` and
`D` for binary32 and binary64 rounding. The reference stages are

1. Form `p[i] = R(x[i] * x[i])`. Start with +0 and take
   `s = D(s + p[i])` in increasing index order.
2. Take `m = R(D(s/n))` and `a = R(m + ε)`.
3. Take `g = R(1 / R(sqrt(a)))` and `y[i] = R(x[i] * g)`.

These stages follow the [CPU source](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/ops.cpp)
and [accumulator type](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/vec.h)
at `1579b02` for the F32 operator. The other two scale references in the
synthetic study are `R(1 / sqrt(a))` and the single rounding of the real
formula with exact sum, mean and epsilon addition. Epsilon here denotes
the exact value of the input binary32 word. The
[Metal source](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-metal/kernels/norm.metal#L120-L166)
uses parallel float dot products and SIMD sums and spells the final
expression as division by a square root. Source spelling does not settle
which roundings survive compilation. This experiment cannot identify
an individual GPU instruction.

## Separate the final rounding from reduction order

The [model-free probe](../tests/inference/inkling/rms_probe.cpp) creates
an `n×n` tensor on each physical backend. Row `k` contains `k` ones and
`n-k` zeros, for every `1 ≤ k ≤ n` at 13 widths from 1 through 2304.
The second pass reverses both traversal and placement. The graph runs
on CPU and MTL0 with disjoint buffers. Readback checks every unit lane
for the same finite positive scale, every zero for +0, and the input for
changes. Every partial sum of these squares is an exactly representable
integer in binary32. Even fused multiply-add and different legal tree
shapes leave that sum unchanged. For power-of-two widths and zero
epsilon, the mean and root argument are exact as well.

Two physical runs reproduced the complete transcript, SHA-256
`82e5589497b66312777bbd7389a83c8f34f292fe80c885abf9aef464e008207a`.
The [retained words](../tests/inference/inkling/rms_m5.u32) suffice to
reconstruct it. The [integer oracle](../tests/inference/inkling/rms_probe.py)
compares squared midpoints. A [separate MPFR check](../tests/inference/inkling/rms_probe_mpfr.c)
rounds the stages individually and refines outward bounds for the real
formula. All 8,708 width, population and epsilon combinations agreed
between the two references. The CPU matched the staged reference throughout.

| Width | ε bits | CPU and Metal differ | Metal scale impossible by final reciprocal | CPU misses real | Metal misses real | Metal misses direct on rounded argument |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 16 | `00000000` | 1 | 1 | 2 | 1 | 1 |
| 128 | `00000000` | 24 | 7 | 27 | 7 | 7 |
| 128 | `358637bd` | 30 | 11 | 35 | 15 | 3 |
| 2304 | `00000000` | 631 | 216 | 634 | 311 | 223 |
| 2304 | `358637bd` | 643 | 190 | 612 | 291 | 329 |

Each row counts distinct `k`. The 7/16 case rules out even a deliberately
biased square-root approximation followed by the CPU reciprocal. The other
misses show why substituting a correctly rounded direct reciprocal square
root is also insufficient as a general Metal emulator. The test makes no
claim about arbitrary input populations or another Metal build.

## Captured model rows

Use the [original setup](inkling.md#what-ran), the same serialized
16-token CPU prefix and the two next decode operations. The reload
state digest is `e2c7b2f1a023116acf8a28ea0d16a334984b07048fdf2a2259baa780140f0bdc`.
Simply inspecting an input at operator exit is unreliable. On the CPU
193 of 400 edges reused the input storage per step. A first attempt
also missed the Metal copy of the CPU embedding lookup.

The [observer](../tests/inference/inkling/rms.h) plans graph stops, then
captures the producer value before the consumer and takes a separate
copy of the output. For every still-distinct source it checks the
original bytes again, including the uploaded embedding. Plain, planning
and capture runs in both repeat orders had the expected final logits
and serialized states. The [reader](../tests/inference/inkling/rms.py)
also checks each value normalization against the earlier layer trace.
These controls limit the [observer effect](inkling.md#measuring-can-change-the-answer).
They cannot establish the state of every unobserved intermediate.

Apply the staged reference to **each backend's own input**. The CPU
matched all 832 rows at both steps. Metal differed as follows.

| Step | Width | Rows changed / observed | Output words changed | Largest word distance | Rows with a reciprocal gap |
| --- | ---: | ---: | ---: | ---: | ---: |
| d0 | 2304 | 139 / 448 | 298,698 | 3 | 23 |
| d0 | 128 | 122 / 384 | 13,801 | 3 | 51 |
| d1 | 2304 | 141 / 448 | 306,586 | 3 | 16 |
| d1 | 128 | 144 / 384 | 16,212 | 3 | 60 |

This is a conditional operator comparison. Earlier layers can already
have diverged. No token decision or quality effect follows from these
counts.

## A one-lane impossibility proof

Intersect the preimages of the final rounded multiply across lanes.
Each captured row admits exactly one common positive binary32 scale.
For every scale missing from the image of the rounded reciprocal the
reader additionally finds a single positive lane that suffices on its own.

For positive finite `x` the function `R(x * R(1/d))` is nonincreasing in
the nonnegative denominator word `d` from +0 through +∞. Two adjacent
denominators whose results strictly straddle `y` exclude every possible
denominator. [Lean](../AsIf/Optimizations/ReciprocalGap.lean) proves
monotonicity, the exclusion rule, the synthetic 7/16 case and these two
specific d0 witnesses. The other witnesses receive integer checks.

| Width | Row and lane, zero-based | x | y | Adjacent denominators | Corresponding results |
| ---: | --- | --- | --- | --- | --- |
| 2304 | 7, 3 | `3e597068` | `3eb320fe` | `3f1b6013`, `3f1b6014` | `3eb320ff`, `3eb320fd` |
| 128 | 1, 0 | `3fd39fb6` | `3f22a6a9` | `40268a2b`, `40268a2c` | `3f22a6aa`, `3f22a6a8` |

A different last operation can produce the excluded word. The proof
does not recover the actual denominator, accumulation order, compiler
flags or machine instructions. See also [direct rounding](direct-root.md)
and [the staged operation](staged-root.md).

## Reuse to investigate

The three Q, K and V control gates each normalize a pair of rows. In
20 of 24 visits the current row is byte-identical for all three and
its normalized output agrees. The other row has three distinct messages.
Sharing only the repeated current row would remove 40 width-2304
reductions and scale passes per step on this trace. Sharing the whole
tensor is incorrect. A runtime would still need to establish source
identity, alias lifetime, the same rounding contract and a profitable
layout. No speedup from that change is included here.

[Replay instructions](running.md#ordered-rmsnorm)
