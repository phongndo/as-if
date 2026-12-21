# Direct reciprocal square root on a shared T4

The primary question is whether removing the second rounding of
`1.0f/sqrtf(x)`, under an explicitly different contract, admits a faster
implementation than CUDA's **direct** `__frsqrt_rn`. Only the latter
serves as the primary baseline. Require RN-even binary32 of the exact
reciprocal square root of a positive finite input. Ignore flags. Positive
normals alone give a separate specialization. No replacement of a pair
of rounded operations follows from this experiment.

## Admission before timing

Use one private T4 with the pinned [compiler arguments](../tests/inference/qwen/t4.py).
Record GPU name, target, driver, memory, toolkit, PTX, SASS and hashes.
Use [direct.cu](../tests/colab/direct.cu) and [the integer acceptance
test](../tests/colab/root_oracle.h). For every positive finite binary32
word, check the two exact squared midpoint inequalities with integer
products for **each measured map**, on separately materialized outputs.
Use all 255 exponent partitions. Keep the first failure and total per
partition. Stop on any wrong device intrinsic or directed result. The
normal-only mode may use a flushing estimate but still requires gradual
underflow on all other operations. Verify the actual estimate bounds
separately from the output. Force the two known failing seed/mode pairs
and corrupt outputs in the same verifier that admits the benchmarks.

A shorter linear correction adds `1.25·2⁻⁴⁸` to half the corrected
residual. A local integer search on near-midpoint pairs suggests it
survives a tighter seed bound of `1.75·2⁻²⁴`. It fails for some seeds
permitted by PTX. Allow this arm only on the domain where the full
physical census passes and always label it device-specific. Also try
binary64 sqrt and reciprocal followed by one conversion. Treat the
two-step binary32 expression as a different numerical contract and
count its disagreements. Do not include it in a speed ratio.

## Timing

The primary contrast is intrinsic elapsed time divided by directed
elapsed time with four independent chains per thread on positive
ordinary inputs. Secondary tests are a single dependency chain,
a bandwidth-sensitive pointwise map, a map with 1 in 1024 subnormals,
and a three-component normalization using identical noncontracted
squares, left-to-right sums and final multiplies. Keep all seed
specializations out of the mixed case. Initialize chains in [0.5, 2).
For unit vectors use random signs. Repeated reciprocal square roots
converge near one. The chains investigate instruction throughput at
fixed grid size, without a claim about model speed.

Use three distinct deterministic input seeds (11, 29, 47), 256
threads per block, 262144 threads and 256 updates per thread in
the chain cases. Maps have 2²⁴ values, normalization has 2²¹
vectors. Check every result bit against the intrinsic before timing.
Warm five randomized blocks, then measure 30 blocks with independent
randomized order for each task and seed. One launch per arm and block,
CUDA events on the same stream, synchronize the stop event. Exclude
transfers, checks and setup. Retain all positive finite measurements,
including slow trials. Summarize within-block ratios by seed and
overall median with a paired resampling interval. Report reversals
and regressions. This is exploratory evidence on one shared instance.
The interval does not cover run-to-run, host or architecture variation.

Budget less than 1 GiB of device memory, 2 minutes for compile and
run, 5 minutes including setup and retrieval under expected conditions.
At less than 3 CU/hour this is an estimated 0.25 units or less. Release
the allocation on error. A partial census or partial set of timings is
not a completed run.
