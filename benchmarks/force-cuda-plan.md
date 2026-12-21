# Direct reciprocal roots in a tiled force calculation

The [previous pilot](direct-cuda-plan.md) found a gain in dependent
chains and little change in a streaming normalization. Can a computation
with both substantial reuse and real dependencies benefit? This plan
applies to an exploratory private NVIDIA T4 run. Check performance at
the interaction loop level. Do not infer time for a simulation, an
integration step or an inference pass.

## Contract and admission

One thread owns one target particle. Use a shared-memory tile of
sources, processed in increasing index order, including self. Start
each acceleration component at +0. Round in binary32 with nearest,
ties to even, gradual underflow and explicit single-rounding FMAs.
For `dx,dy,dz`, subtract target position from source position.
With softening squared `2^-12`, evaluate

```
d = fma(dx,dx, fma(dy,dy, fma(dz,dz, 2^-12)))
r = RN(1 / sqrt(d))
s = mass * (r * (r * r))
a[k] = fma(delta[k], s, a[k])
```

Each product outside an FMA rounds separately. The direct root
rounds once. Position coordinates lie in [−1,1) and masses in [1,2).
The squared distances are normal. Force coincidences by repeating
positions. Nonzero signed differences exercise cancellation in the
outer accumulation. Only the returned acceleration words matter,
including zero signs. Keep the traversal order identical across arms.

The baseline is `__frsqrt_rn`. Compare the upward-multiply correction
with the general PTX estimate and with the normal-only estimate, the
normal-only all-nearest correction using `7/16` and `RN(g*r)` where
`r` here denotes the compensated residual, and a linear normal-only
specialization qualified on the actual device. Include the widened
binary64 path as a source-level comparator. Report the raw estimate
as an accuracy and throughput control, without a same-contract ratio.
Check every output bit against the intrinsic before timing, with
freshly poisoned output storage. Require finite baseline results.
Retain per-input identities and full-output hashes plus sampled
words for independent CPU verification.

Test the one-time qualification idea independently of timings. For
a deterministic estimate satisfying the relative bound, only six
reduced inputs can break the linear correction. Test all 762 normal
and five subnormal lifts for the general estimate, and all normal
lifts for the normal-only estimate. Report latency separately.
Substitute all nine failing reduced pairs, including both possible
bad estimates when applicable, and verify that they are rejected.
Also force a failure of the `3/8` coefficient in the all-nearest
variant. Test for changes of the hardware estimate on repetitions.
Cross-check qualification against a device-wide sweep of the new
normal-input kernels, with integer midpoint and seed checks. A
discrepancy rules out use of the shortcut on that build. Keep
eligibility separate from an architectural guarantee.

## Measurements

Use 40,960 particles, 128 threads per tile, unroll factor four, for
the primary paired contrast of native time divided by normal-only
upward correction time. Repeat at 4,096 and 20,480 particles and at
20,480 with tiles of 256 and unroll factor eight. These are multiples
of the block size. No tail traffic is timed. Use seeds 11, 29, 47,
five warmup blocks, 30 measured blocks, all admitted arms once per
block in shuffled order. Time single launches with CUDA events and
stop synchronization in the same stream. Include shared-memory loads,
barriers, arithmetic and output stores. Exclude transfers and setup.
Preserve all positive finite observations. Report ratios by seed,
a pooled median and a paired bootstrap interval within this run.
Show absolute times and regressions. Check for changes of ranking
with geometry. These intervals omit shared-host and runtime-to-runtime
variation.

Use the [same pinned compiler options](../tests/inference/qwen/t4.py)
as before and retain the code listing. The working set fits well
under 1 GiB. The previous widened chain took about 9 ms per 67 million
updates, so the largest case alone could take around 24 seconds for
that arm. Allow up to four minutes of device execution and six minutes
including compilation and retrieval, under 0.30 CU at rates below
3 CU per hour. Stop the private allocation promptly, including on failure.
