# Claim register

[Research guide](README.md) · [Critical assessment](critical-assessment.md) · [Verification scope](../VERIFICATION.md) · [Run the checks](running.md)

The original CLM-001 through CLM-025 entries below are historical
hypotheses from `75a79f767b7779d53a85dfc01bfbd352a951f669`. Several
aggregate independent properties or contain false conclusions. Use the
review decisions first. An unreviewed statement remains **unresolved**.
[Baseline and test environment](review.md).

## Review decisions

Each decision applies to the proposition in its row. The linked study
records counterarguments, conditions, examples and replay limits.
The numerical oracle, source, object and runtime can disagree even
when the same identifier covers all of them.

| ID | Proposition | Classification | Discriminating evidence |
|---|---|---|---|
| CLM-010 | The inherited Vulkan cube root returns quiet NaNs on z | Refuted | [Physical signaling-NaN results with software control](verification-tiers.md#physical-result-for-clm-010) |
| CLM-010 | The corrected shader meets the finite, infinity, zero and quiet-NaN contract on the tested AMD pipeline | Reproduced under stated assumptions | [Independent integer midpoint checks over the full input domain](verification-tiers.md#corrected-vulkan-cube-root). The previous timing and other devices remain separate. |
| CLM-019 | The old Vulkan tests establish execution of every row and submission | Refuted | [Missing work and reruns](verification-tiers.md#incomplete-vulkan-model-batches) |
| CLM-019 | The new full trace reader checked every selected device invocation and input file at 45848cb4 | Refuted. Corrected trace reproduced on the AMD GPU and software control for the fixed prompt | [Stale output, alias, argument and write omissions](inference-audit.md#when-a-fresh-trace-was-missing) |
| CLM-011 | The inherited comparison passes preserve ordinary accepted IR | Refuted | [Binding, progress, loop and libm counterexamples](compiler-audit.md). The replacements have a narrower caller contract. [Zero-work sweep failures](review.md#successful-status-with-no-work) weaken the historical coverage evidence. |
| CLM-015 | The tile reduction theorem suffices for end-to-end attention | Refuted | [Scaling and leaf rounding](attention-boundary.md) |
| CLM-017 | Spelling the Q4 recurrence with separate JAX primitives preserves its roundings | Refuted | [Independent integer reference, CPU objects and barriers](inference-audit.md) |
| CLM-018 | The scalar and AVX-512 inverse-root results on z satisfy the direct contract in contiguous 65,536-word blocks | Reproduced under stated assumptions | [Exhaustive integer comparison and mutation](rsqrt-cr.md#exponent-restoration-outside-the-reduced-interval) |
| CLM-018 | Each computed pair of binary32 terms represents the exact midpoint square | Refuted | [First loss, exhaustive split and adjacent sign checks](rsqrt-cr.md#an-inexact-split-that-still-gets-the-sign-right) |
| CLM-018 | A rounded square root followed by a rounded reciprocal equals one rounding | Refuted | [Input census, threshold analysis and scope of machine tests](rsqrt-cr.md) |
| CLM-019 | Inherited CPU JAX and serial native C agree on the demonstration scores and cache | Refuted | [Full word comparisons](inference-audit.md#same-prompt-and-tokens-different-logits-and-persistent-state) |
| CLM-019 | Corrected serial and batched schedules match on the tested CPU inputs | Reproduced under stated assumptions | [Schedule matrix and limits](inference-audit.md#prompts-continuations-and-compiler-settings) |
| CLM-019, CLM-021 | The original CUDA and paging tests checked all choices | Refuted | [Corrupted logits and NULL outputs](inference-audit.md#two-tests-that-accepted-the-wrong-experiment) |
| CLM-020 | The original Philox list identity certifies concurrent inference and the natural-number example demonstrates vendor softmax drift | Overstated | [Statements and replacement checks](sampling.md#what-the-inherited-checks-establish) |
| CLM-021 | Generic paged attention selects the correct row for every positive page size | Refuted on z with native Clang | [Two-token witness and optimized IR](inference-audit.md#page-selection-after-loop-vectorization) |
| CLM-021 | The corrected page walk produces the expected decision and cache data on the exercised callers | Reproduced under stated assumptions | [Runtime-size probes on x86 and Arm and full model on z](inference-audit.md#walk-a-contiguous-run-within-one-page) |
| CLM-021 | The tested corrected paged paths preserve every decision score and live child cache word | Reproduced under stated assumptions | [Contiguous and paged runs on two CPUs](paged-attention.md#observed-behavior). The Lean pool model is abstract. |
| CLM-021 | The original allocated memory and speed gains follow from live page counts and the two timing loops | Refuted | [Occupancy and unequal work](paged-attention.md#what-failed) |
| CLM-024 | The abstract equivalence establishes physical lanes across the stated ISA set | Overstated | [Vector-length and exceptional-case audit](cross-audit.md) |
| CLM-025 | All inherited scalar outputs are correctly rounded over binary32 | Refuted | [Exact and interval counterexamples](math-audit.md) |
| CLM-025 | Corrected scalar functions meet the revised numerical contracts | Partially supported | [Versioned, per-function ledgers](../tests/oracle/evidence/full/index.tsv) and [oracle boundaries](math-audit.md#full-scalar-sweeps-on-z). Each complete ledger is exhaustive for its recorded binary and comparison only. |
| CLM-026 | Two Q4_0 prefixes with identical logits are interchangeable for all later continuations | Refuted | [Single-key counterexample, control on two CPUs and independent tile arithmetic](inference-audit.md#an-invisible-rotary-key-can-change-a-later-decision) |
| CLM-027 | Changing only Qwen3-8B prefill attention can change a later CPU choice even with exact readout | Reproduced under stated assumptions | [CPU paths and all vocabulary rows](qwen.md#a-changed-decision-after-the-cache-was-built) |
| CLM-028 | Ordinary Qwen3 execution is invariant under batching and prompt splits | Refuted | [Schedules on three model sizes](qwen.md#comparing-shapes-within-one-execution-environment) |
| CLM-029 | Fixing projection and attention geometry suffices for arbitrary chunking | Refuted | [Tested batch controls and a seven-token failure](qwen.md#pinning-attention-as-well) |
| CLM-030 | Matching native decisions imply lossless interchange of BF16 prefix states | Refuted | [Crossed CPU and L4 continuations](qwen.md#crossing-the-cache-and-decoder) |
| CLM-031 | The integer residual guard preserves the least-index exact BF16 dot winner under its domain and packing contract | Independently verified for the mathematical algorithm, reproduced under stated assumptions for C | [Proof, direct all-row comparison and CPU replication](exact-head.md#an-exact-decision-with-precomputed-weight-summaries) |
| CLM-032 | With only sequential FP32 partial sums and no preprocessing, every weight past the first per row may be necessary for an exact decision | Independently verified | [Sharp adaptive query bound, positive BF16 inputs, at least three columns](exact-head.md#how-much-raw-weight-information-is-necessary) |
| CLM-033 | Equal token frequencies on the 24-bit uniform grid can coexist with opposite decisions for every shared draw after a BF16 projection is reassociated | Independently verified in the arithmetic model, reproduced on two CPUs | [Constructive model, exact grid and native checks](sampling.md#equal-frequencies-opposite-decisions) |
| CLM-034 | The one-prompt Qwen3-8B prefill experiment separates seeded disagreement from string TV at four choices | Reproduced under stated assumptions | [Whole tree, live controls and all seeds on two CPUs](sampling-paths.md) |
| CLM-035 | Common exact translations preserve top-P membership in the CPU implementation, or direct division suffices | Refuted | [Two proved counterexamples and exhaustive fixed-gap test](sampling.md#a-common-shift-can-remove-a-token) |
| CLM-036 | The normalized binary32 reciprocal with one upward update is correctly rounded below the sharp seed bound | Independently verified in the significand model | [Lean proof and failing boundary seed](staged-root.md#a-sharp-seed-condition) |
| CLM-037 | A fixed residual bias can preserve both roundings after a shared estimate | Reproduced under stated assumptions | [Numerical bounds, finite integer check and physical sweep](staged-root.md#can-one-estimate-replace-both-instructions) |
| CLM-038 | Removing a division improves throughput on the specified Zen 5 vector workloads | Reproduced under stated assumptions on hot inputs, refuted as a general speed claim | [Two timing trials, including regressions](staged-root.md#timing-and-limits) |
| CLM-039 | Late LLVM reciprocal lowering preserves the staged map on z and improves independent hot-loop throughput | Reproduced under stated assumptions | [All-word map, smaller application tests, compiler baselines and regressions](staged-root.md#late-llvm-lowering) |
| CLM-040 | Scaling tiny inputs by exact conversion or subtraction preserves the rounded root and reciprocal, and can avoid a large throughput loss | Independently verified in the IEEE model for the two identities, reproduced under stated assumptions on Zen 5 | [Proof, exhaustive lane tests, paired measurements and limits](staged-root.md#removing-subnormal-inputs-to-square-root) |
| CLM-041 | Two upward FMAs followed by one nearest FMA can finish the reciprocal, including from a shared root estimate | Reproduced under stated assumptions with an integer case check | [Sharp interval, three square-root counterexamples and prior art](staged-root.md#a-reciprocal-with-three-fmas) |
| CLM-042 | One estimate can replace two on a T4 while preserving both roundings of the output | Reproduced under stated assumptions. The primary guarded kernel regressed. The final-output variant improved feedback throughput only | [All words, directed rounding mutations, code and paired trials](staged-root.md#sharing-the-estimate-on-a-physical-t4) |
| CLM-043 | Two summation orders account for every T4 Qwen3-8B score at the tested shapes | Reproduced under stated assumptions, order identification unresolved | [CPU integer and native reconstruction](projection-order.md#results-on-the-original-model-scores) |
| CLM-044 | Exactly ⌊(n−1)/2⌋ queries with ≤4 active labels suffice and are necessary to verify a proposed fixed binary reduction tree | Independently verified within the Lean model. Upper bound uses actual binary32 probe arithmetic. Lower bound assumes access via the pruned tree | [Sharp budgets, negative controls and prior art](projection-order.md#how-many-sparse-tests-does-a-fixed-tree-need) |
| CLM-045 | Changing only the query count flips a unique greedy decision on a three-column synthetic example | Reproduced on one T4 with cuBLAS SGEMM. No quality conclusion | [Full score replay and limits](projection-order.md#predictions-on-fresh-synthetic-data) |
| CLM-047 | The ordered Q4 × Q8 recurrence permits the guarded fused update | Independently verified in the IEEE model | [Hypotheses, reachable failures and missing runtime links](q4-columns.md#arithmetic-contract) |
| CLM-047 | Guarded columns reduce steady-state single-thread prefill time versus the packed row runtime | Reproduced under stated assumptions | [Forward timings and weaker decode evidence](q4-columns.md#complete-forward-passes) |
| CLM-007 | Positive AVX-512 and FMA features suffice to lower the inherited odd algorithm | Refuted | [Software FP compiler failure and correction](compiler-audit.md#software-floating-point-target-selection) |
| CLM-048 | Binary64 square root then binary64 reciprocal, narrowed to binary32, gives the direct answer for positive finite binary32 | Independently verified by Lean through a modeled x86 leaf, reproduced on z and a T4 | [Midpoint separation and trust boundary](direct-root.md#where-a-wider-calculation-is-safe) |
| CLM-049 | Two seven-operation binary32 corrections suffice after any estimate within 2.5 U | Independently verified by Lean with the stated rounding modes | [Correction graphs, limits and controls](direct-root.md#corrections-for-an-estimate-accurate-to-25-u) |
| CLM-050 | Two affine finishing operations can replace three uniformly at the PTX radius | Refuted for the specified residual and final FMA | [Three-point obstruction](direct-root.md#why-a-common-affine-correction-cannot-work-at-the-ptx-bound) |
| CLM-051 | A fixed function meeting the PTX estimate bound can be qualified for the shorter ending by 511 tests and no fewer in this model | Independently verified in Lean. The broader 767-input set ran on T4 | [Necessary and sufficient conditions](direct-root.md#qualify-a-fixed-estimate-function) |
| CLM-052 | Direct root substitution reduces the time of a tiled all-pairs force calculation | Reproduced on one T4 under stated assumptions. Streaming cases near parity. General performance unresolved | [Paired observations and limitations](direct-root.md#tiled-force-calculation) |
| CLM-052 | Matching symbolic arithmetic at `52777be7` excluded discarded results and clobbered loop counters | Refuted by listing mutations. Both archived candidate listings pass the corrected CPU checks | [T4 register controls](direct-root.md#register-mutations-in-the-t4-readers) |
| CLM-053 | The reduced AVX2 and AVX-512 algorithms at `bde267eb` compute the direct answer | Reproduced under stated assumptions on z. Conditional word proof for AVX2, partial support for the general AVX-512 derivation | [Proof scope and compiled sweeps](direct-root.md#improve-the-seed-before-the-short-ending) |
| CLM-054 | Narrowing the product of separately rounded binary64 square root and reciprocal gives the direct binary32 answer for positive finite inputs under RN | Independently verified, including the modeled 47-byte leaf. Exhaustive lane observations on z | [Closest cut and byte proof](direct-root.md#overlap-the-wider-operations) |
| CLM-055 | The unscaled x86 graphs round directly under their seed bounds | Independently verified in Lean for positive finite inputs, with AVX2 subnormals lifted. Exhaustive tests on z support seed accuracy | [Graphs and scope](direct-root.md#skip-exponent-reduction-on-x86) |
| CLM-056 | Removing exponent reduction always improves x86 performance | Refuted on z. Hot AVX-512 loses to the reduced implementation. Both widths beat serial widening on ordinary inputs | [Repeat protocol and paired results](direct-root.md#cpu-performance-across-workloads) |
| CLM-057 | Integer conversion and bias subtraction can lift positive subnormals exactly before AVX2 direct reciprocal root | Independently verified for positive lanes given the seed bound. Exhaustive word tests under Clang and GCC on z | [Proof and scope](direct-root.md#avoid-subnormal-arithmetic-on-avx2) |
| CLM-057 | Both lifts beat the multiply wrapper on the all-subnormal map | Reproduced under stated assumptions on z. Ordinary maps show no consistent improvement | [Paired repeats](direct-root.md#avoid-subnormal-arithmetic-on-avx2) |
| CLM-058 | For a fixed Inkling prefix, selecting more output rows preserves the final logit bits | Refuted on the M5 Pro Metal path. Reproduced under stated assumptions on its CPU path | [Output width and chunk controls](inkling.md#a-large-bit-count-can-have-a-small-probability-effect) |
| CLM-059 | Exchanging only the prefill V records can change a greedy continuation on either backend | Reproduced under stated assumptions for one prompt, with distinct synthetic one-step boundaries | [Factorial intervention and half-word walk](inkling.md#which-state-carries-the-decision) |
| CLM-060 | The edited cell must still affect the later CPU logits directly to explain the token flip | Refuted at this boundary. Earlier writes suffice. Behavior on reachable pairs remains unresolved | [Split the edit from first-step writes](inkling.md#how-the-effect-survives-a-round-of-decoding) |
| CLM-061 | A tensor observer that requests a graph cut but copies no data is harmless | Refuted on Metal. Reproduced under stated assumptions on CPU. Retained logits and states are the controls | [Observer interventions](inkling.md#measuring-can-change-the-answer) |
| CLM-062 | Changing only the square-root approximation or the sum can reconcile CPU and Metal RMSNorm outputs | Refuted for 7/16 and two observed lanes by kernel-checked Lean proofs. Physical agreement between repeats on one M5 Pro | [Reciprocal exclusion and replay](inkling-rms.md) |
| CLM-063 | Rounding a binary32 square before widening always makes the final binary32 mean independent of the binary64 summation order | Refuted by a minimal triple in Lean and families of compiled midpoint rows | [Order dependence](ordered-mean.md#why-the-guard-is-needed) |
| CLM-064 | Two nonnegative equal-length reductions with equal grid mass differ by at most one representable word per internal addition | Independently verified in Lean for nearest-even sums. The narrowed-mean guard follows. Traversal and machine behavior have empirical checks | [Tree, endpoints and assumptions](ordered-mean.md#a-certificate-in-representable-steps) |
| CLM-065 | Guarded RMSNorm beats the installed ggml CPU operator on the recorded decode sequence | Reproduced under stated assumptions on one Zen 5 core. Short rows and forced fallback lose to row tiling. End-to-end effect unresolved | [Paired measurements](ordered-mean.md#paired-results) |
| CLM-066 | Stripe accumulation and a serial tail preserve the narrowed ordered sum or mean under the endpoint guard | Independently verified in Lean for the non-NaN list model. Compiler matching, memory, poisoning and machine refinement have partial evidence | [Compiler contract](ordered-llvm.md#what-the-pass-changes) |
| CLM-067 | A short interval can certify an arbitrary consumer of the rounded mean even when two means are possible | Independently verified in Lean including a sharp width threshold and reciprocal-product bound. Reproduced for final scales. No consistent improvement on the primary capture | [Scale-only optimization](ordered-llvm.md#a-second-use-of-the-bound) |
| CLM-068 | An opt-in LLVM transformation accelerates the same C normalization loop on two Inkling captures | Reproduced under stated assumptions on one 9950X core. Slower on forced replay. Model-level speed and applicability to other loop shapes unresolved | [Paired compiler trials](ordered-llvm.md#results-and-controls) |
| CLM-069 | Two signed sums differ by at most the value of `n−1` successive grid steps above a separately reduced 1-norm | Independently verified in Lean given a finite upper endpoint. Sharpness for two sums unresolved. | [Independent reductions](ordered-sums.md#a-bound-from-a-third-reduction) |
| CLM-070 | A binary32 magnitude sum can certify a parallel binary64 sum of binary32 terms for the serial binary32 return value | Independently verified in Lean for the guarded list model. Reproduced on two CPUs with the integer reference. | [Mixed guard](ordered-sums.md#putting-the-bound-into-code) |
| CLM-071 | Knowing the exact factored error bound suffices to round the radius before testing narrowing endpoints | Refuted at overflow. The stronger representable bound justifies the split for these reductions. | [Overflow witness](ordered-sums.md#two-ways-a-guard-can-mislead) |
| CLM-072 | Guard decisions on the signed panel agree across x86-64 and arm64 for each fixed contraction policy tested on both | Reproduced on Ryzen and Apple CPUs for split and fused endpoints. Switching policies changes individual decisions even with identical totals. | [CPU scope](ordered-sums.md#replication-and-limits) |
| CLM-073 | x86-64 and `FLT_EVAL_METHOD=0` suffice for per-operation binary64 rounding in the tested loops | Refuted on Clang 23.1.5 with SSE2 disabled, including three-term rows. Both plugins now decline. | [Excess precision](ordered-llvm.md#excess-precision-with-sse2-disabled) |
| CLM-074 | An LLVM guard preserves ordered signed sums and two dot products at a single binary32 narrowing | Reproduced under stated assumptions on the x86 panel with two contraction policies. General IR refinement and speed unresolved. | [Versioned loops](ordered-sums.md#automatic-versioning-in-llvm) |
| CLM-075 | Moving a one-hot target together with its logit preserves the CPU cross-entropy result | Refuted in both directions with a unique maximum. MPFR and the pinned ggml CPU operator agree on the order dependence. | [Loss controls](ordered-loss.md) |
| CLM-076 | An ordered double sum of 1 and at most 2²⁹ nonnegative binary32 terms with a common cap always narrows to 1 exactly under two inequalities | Independently verified in Lean in the IEEE model. The cap must hold for the actual terms. | [Necessary and sufficient conditions](ordered-loss.md#exactly-when-can-the-sum-be-replaced-by-one) |
| CLM-077 | The one frozen scalar candidate reproduces every raw output word of each per-function ledger's candidate | Independently verified by exhaustive paired execution on z. One function is a self-control. This transfers the comparison contract only. | [Rebuild and raw differential](math-audit.md#do-the-results-transfer-to-one-candidate-build) |
| CLM-078 | Two scalar glibc exponential selections differ at precisely two words, determined in a model by residual contraction alone | Independently reproduced under pinned x86 dispatch. The counterexamples were already reported in 2020. | [Dispatch and masks](vector-exp.md#which-fma-matters) |
| CLM-079 | Degrees 10, 8, 7, 6, 6 and 5 suffice for the six fitted binary32 exponentials | Exhaustive empirical verification on Zen 5, two compiler builds and two specific input layouts. | [All-word census](vector-exp.md#observations) |
| CLM-080 | Smaller degrees are impossible in the stated shared-polynomial family | Exact rational certificates and an evaluation bound for three expression trees. Other reductions, intermediate repairs and scale rules remain open. | [Degree obstruction](vector-exp.md#a-degree-bound-that-permits-the-scales-to-change) |
| CLM-081 | A vector cubic preserves this scalar glibc path, and the eight-scale kernel improves on narrowed vector double throughput | Host equivalence exhaustively checked. Paired measurements support the speed result on this CPU. Four-lane speed is inconsistent. | [Array measurements](vector-exp.md#measured-throughput) |
| CLM-082 | Matching Q8_0 bytes imply matching raw expert dots across the two CPU libraries | Refuted by a three-product example and the selected Inkling captures. The stronger two-product support bound is proved for decoded trees. | [Separation cases](inkling-dot.md#first-separate-quantization-from-accumulation) |
| CLM-083 | An activation alone can decide whether splitting an FMA is safe for all weights and incoming accumulators | Independently verified for the finite group model. Exhaustive four-code peak check and narrower C checks. Guarded implementation lost the exploratory timing. | [Criterion and observed failures](inkling-dot.md#when-may-a-fused-update-be-split) |
| CLM-084 | A uniform factor of 128 can be restored after the rounded dot | Proved in the nearest-even model with arbitrary lane lengths and at most 64 horizontal levels. The sharp general shift limits are 115 with gradual underflow and 92 with the normal-or-zero condition. | [Bounds](inkling-dot.md#how-far-can-the-scale-move) |
| CLM-085 | Both VPINSRW merge operands can change with no observable effect | Proved for the modeled broadcast bits and addresses. Refuted for observable status on a finite seed. The restricted two-edit improvement reproduced on Zen 5. | [Counterexample and controls](inkling-dot.md#two-dead-inputs-that-slowed-the-loop) |
| CLM-086 | Faster raw and packed dots can keep one pinned CPU order | Reproduced on selected projections and one CPU. First pack loses. Grouping regresses for Clang on reused weights. Application impact unresolved. | [Paired results](inkling-dot.md#what-was-faster) |
| CLM-087 | One raw byte permute can replace a masked literal shuffle exactly when all positions agree on 32 probes | Proved for defined byte vectors and the specified bitwise class. Physical execution on the generated suite. LLVM refinement partially supported. | [Criterion](byte-lookup.md#which-shuffles-qualify) |
| CLM-088 | The synthesized permute beats stock Clang on reused packed gate/up | Reproduced for one CPU and the eight-lane contract. No material gain over manual Clang. Larger stream results mixed. | [Two layouts](byte-lookup.md#paired-measurement) |
| CLM-089 | Two lookahead hints accelerate the raw streamed projection | Unresolved. Three excluded sessions. Proved address bounds and line coverage for specific patterns do not establish a cache or performance result. | [Coverage and exclusions](byte-lookup.md#a-separate-unresolved-prefetch-experiment) |

## Evidence Type Legend

| Code | Meaning |
|---|---|
| **`[P]`** | **Formal Lean 4 proof**: imported through [AsIf.lean](../AsIf.lean), audited by [tests/Audit.lean](../tests/Audit.lean) strictly within `{propext, Classical.choice, Quot.sound}` (zero `sorry`/`admit`/`native_decide`/local axioms), and freshly replayed by `leanchecker --fresh --verbose AsIf`. |
| **`[E]`** | **Exhaustive empirical check**: enumerates the entire input domain (e.g., all $2^{32}$ `binary32` bit patterns or all $2^{16}$ narrow words) on physical hardware. |
| **`[S]`** | **Sampled or workload-specific experiment**: tested on specific prompts, models, matrices, seeds, or stratified/adversarial vectors. |
| **`[B-PR]`** | **Pre-registered paired-block benchmark**: follows [benchmarks/README.md](../benchmarks/README.md) with frozen plan, dual link layouts, bootstrap intervals, and tracked archive in `benchmarks/evidence/`. |
| **`[B-EX]`** | **Exploratory timing**: single-script timing without pre-registered dual-link-order bootstrap protocol. |
| **`[C]`** | **Unproved assumption, semantic-bridge gap, or unexecuted target**: explicitly marks what is NOT proved or NOT run on real hardware. |

---

## Master Claim Table (`CLM-001` – `CLM-025`)

### CLM-001 — Divisor-257 Image Channel Quantization
- **Evidence Types**: `[P]` `[E]` `[C]`
- **Claim**: Exact threshold agreement on ordered intervals (`equal_of_sharedEdges`) and integer optimality `257 * 0xff00ff = 2^32 - 1` (`unique_nearest_on_grid`), with C implementation verified exhaustively across `channel.c` and LLVM IR checked by `FileCheck`.
- **Implementation**: [experiments/quantize257/channel.c](../experiments/quantize257/channel.c), [llvm/channel.check](../llvm/channel.check)
- **Lean Theorems**: [AsIf/Semantics/Thresholds.lean](../AsIf/Semantics/Thresholds.lean) (`equal_of_sharedEdges`), [AsIf/Optimizations/Quantize257.lean](../AsIf/Optimizations/Quantize257.lean) (`unique_nearest_on_grid`)
- **Assumptions & Gaps `[C]`**: Theorems cover abstract threshold crossings and integer grid spacing; relating C/LLVM floating-point rounding to the integer grid is verified empirically (`make exhaustive`), not proved in Lean. Earlier pilot timings are excluded.
- **Test / Evidence**: [experiments/quantize257/check.c](../experiments/quantize257/check.c), [docs/evidence.md](evidence.md)
- **Reproduction**: `make ir asm smoke exhaustive` (local CPU, no external weights).

### CLM-002 — Exact FP32 → BF16 Rounding, Subnormal Lift, and Raw-ELF CPU Proofs
- **Evidence Types**: `[P]` `[E]` `[B-PR]` `[C]`
- **Claim**: Bias-shift rounding (`BF16.biasShift_eq_spec`) and subnormal-lift workaround (`BF16Lift.lift_correct`, proving `VCVTNEPS2BF16` mismatches exactly on `±[0x00008001..0x007fffff]`) preserve exact IEEE-754 RNE BF16 including gradual underflow, signed zeros, infinities, and NaN payloads; decoded raw-ELF proofs cover 39 B scalar (`as_if_bf16`) and 316 B packed AVX-512 (`as_if_bf16_row`).
- **Implementation**: [kernels/x86_64/bf16.S](../kernels/x86_64/bf16.S), [kernels/x86_64/row.S](../kernels/x86_64/row.S), [kernels/aarch64/bf16.S](../kernels/aarch64/bf16.S)
- **Lean Theorems**: [AsIf/Kernels/BF16Correct.lean](../AsIf/Kernels/BF16Correct.lean) (`finite`, `infinity`, `nan`), [AsIf/Optimizations/BF16Lift.lean](../AsIf/Optimizations/BF16Lift.lean) (`mismatch`, `lift_correct`), [AsIf/X86/BF16Scalar.lean](../AsIf/X86/BF16Scalar.lean) (`correct`), [AsIf/X86/BF16Row.lean](../AsIf/X86/BF16Row.lean) (`correct`)
- **Assumptions & Gaps `[C]`**: Assumes hand-transcribed x86 ISA semantics (`AsIf/X86/Scalar.lean`, `Packed.lean`), non-wrapping 64-bit addresses, immutable code mapping, and unobserved FP exception flags. ARM64 `bf16.S` is exhaustively hardware-tested (`0 / 2^32`) on Apple M5 Pro, not ELF-decoded in Lean.
- **Test / Evidence**: [docs/bf16.md](bf16.md), [docs/x86.md](x86.md), `benchmarks/evidence/bf16-{primary,controls,stream}.tar.gz`
- **Reproduction**: `make x86-text scalar-isa cpu-all row-text packed-isa packed packed-all lowering artifacts evidence-core` (local Zen 5; ARM64 requires Apple M5 Pro / ARM64 host).

### CLM-003 — Vulkan SPIR-V 1.3 and Live-Captured RADV RDNA 2 BF16 Binary Proof
- **Evidence Types**: `[P]` `[E]` `[S]` `[C]`
- **Claim**: A 956 B SPIR-V 1.3 shader and the 132 B RADV-compiled RDNA 2 wave64 binary (`gfx1036`, Mesa RADV) both decode in Lean, satisfy race-free arbitrary-schedule equivalence (`any_order`, `exact_of_decode`), and produce `0 / 2^32` errors on physical AMD RDNA 2 and Lavapipe.
- **Implementation**: [kernels/vulkan/bf16.spvasm](../kernels/vulkan/bf16.spvasm), [tests/kernels/vulkan.c](../tests/kernels/vulkan.c)
- **Lean Theorems**: [AsIf/GPU/Dispatch.lean](../AsIf/GPU/Dispatch.lean) (`race_free`, `any_order`), [AsIf/GPU/SPIRV.lean](../AsIf/GPU/SPIRV.lean) (`decoded`, `exact_of_decode`), [AsIf/GPU/AMDCode.lean](../AsIf/GPU/AMDCode.lean), [AsIf/GPU/AMDScalar.lean](../AsIf/GPU/AMDScalar.lean)
- **Assumptions & Gaps `[C]`**: Hand-transcribed SPIR-V/RDNA 2 models (checked against AMD XML fields via `tools/check_rdna.py`); driver binary layout pinned to one Mesa RADV version; cannot inspect instructions actually fetched by GPU hardware.
- **Test / Evidence**: [docs/gpu.md](gpu.md), `benchmarks/evidence/radv.json`
- **Reproduction**: `make gpu-soft shader-check evidence-records` (local CPU/Lavapipe); `make gpu gpu-amd gpu-isa gpu-capture gpu-all` (requires physical AMD RDNA 2 GPU with RADV).

### CLM-004 — Exact `sqrt(x) < y`, Monotone Chains, and RMS Audio Silence Elimination
- **Evidence Types**: `[P]` `[E]` `[B-PR]` `[C]`
- **Claim**: Adjacent-product Tuckerman rules (`RN(√x) < y ↔ x ≤ RD(a·y)`), dynamic FMA filtering (`RootFMA`), 32-step monotone-chain preimage pullback (`Chain`), and `sqrt(r/w)` audio silence threshold elimination (`RMS`) preserve exact IEEE-754 Booleans across all `binary32`/`binary64` encodings (including NaNs, infinities, signed zeros, and subnormals), implemented as refusal-controlled LLVM 23 passes (`as-if`, `as-if-fma`, `as-if-cuts`).
- **Implementation**: [llvm/AsIf.cpp](../llvm/AsIf.cpp), [llvm/Chain.h](../llvm/Chain.h)
- **Lean Theorems**: [AsIf/Optimizations/RootCompare.lean](../AsIf/Optimizations/RootCompare.lean) (`binary32`, `binary64`, `sound`), [AsIf/Optimizations/RootFMA.lean](../AsIf/Optimizations/RootFMA.lean) (`correct`, `filter_correct`), [AsIf/Optimizations/Chain.lean](../AsIf/Optimizations/Chain.lean), [AsIf/Optimizations/RMS.lean](../AsIf/Optimizations/RMS.lean)
- **Assumptions & Gaps `[C]`**: Excludes `errno`-observable calls, FP status flags, traps, and fast-math flags (explicitly refused by pass). LLVM C++ pass implementation itself is not formally verified in Lean (checked by FileCheck + exhaustive native tests).
- **Test / Evidence**: [docs/root.md](root.md), [docs/chains.md](chains.md), [docs/rms.md](rms.md), `benchmarks/evidence/root-*.tar.gz`, `benchmarks/evidence/rms-*.tar.gz`, `benchmarks/evidence/passes.json.gz`
- **Reproduction**: `make plugin root-ir root-proof root-native root-edges root-all chain-ir chain-proof chain-native rms-isa rms-all evidence-core` (FFmpeg audio fixture requires `make ffmpeg-build speech-fetch`).

### CLM-005 — Exact Quotient (`x/y > c`) and Fused-Difference (`x/(y-x) > c`) Elimination
- **Evidence Types**: `[P]` `[E]` `[B-PR]` `[C]`
- **Claim**: Exact division-free thresholds for `RN(x/y) > c` (`as-if-divide*`) and FMA-fused `RN(x / RN(y-x)) > c` for `c ∈ {0.5, 1}` (`as-if-divide-difference`) over all binary32/binary64 encodings; unit-threshold comparison reaches `2.26–2.42×` on Zen 5, whereas binary64 midpoint product for `0.3f` regresses to `~0.5×` (preserved negative result).
- **Implementation**: [llvm/Divide.h](../llvm/Divide.h)
- **Lean Theorems**: [AsIf/Optimizations/Divide.lean](../AsIf/Optimizations/Divide.lean), [AsIf/Optimizations/DivideDifference.lean](../AsIf/Optimizations/DivideDifference.lean), [AsIf/Optimizations/DividePromote.lean](../AsIf/Optimizations/DividePromote.lean), [AsIf/Optimizations/DivideResidual.lean](../AsIf/Optimizations/DivideResidual.lean)
- **Assumptions & Gaps `[C]`**: Threshold `c` must be positive, finite, and normal; LLVM pass C++ code validated by tests, not mechanized in Lean.
- **Test / Evidence**: [docs/divide.md](divide.md), [docs/difference.md](difference.md), [docs/quotient-results.md](quotient-results.md), `benchmarks/evidence/quotient-*.tar.gz`, `benchmarks/evidence/passes-quotient.json.gz`
- **Reproduction**: `make divide-proof divide-isa divide-native promote-isa promote-all difference-isa difference-all difference-native evidence-quotient`.

### CLM-006 — Exact CPU Non-Maximum Suppression (NMS) and IoU Guard
- **Evidence Types**: `[P]` `[S]` `[B-PR]` `[C]`
- **Claim**: Exact bit-vector panel NMS (`NMS`, `NMSPanel`), sorted-bypass theorem (`NMSOrder.sorted_identity`), and division-free IoU bounds (`IoU.bounds`) preserve the exact torchvision NMS output list; operator speedup is `13.54–13.96×` on 3 captured Faster R-CNN images, while whole-detector speedup is `< 0.1%` (`1.00007–1.00079×`, preserved negative result).
- **Implementation**: [benchmarks/nms.cpp](../benchmarks/nms.cpp)
- **Lean Theorems**: [AsIf/Optimizations/NMS.lean](../AsIf/Optimizations/NMS.lean) (`scalar_greedy`, `correct`, `backwards_correct`), [AsIf/Optimizations/NMSPanel.lean](../AsIf/Optimizations/NMSPanel.lean) (`forward_eq`, `reverse_eq`, `walk_eq`), [AsIf/Optimizations/NMSOrder.lean](../AsIf/Optimizations/NMSOrder.lean) (`sorted_identity`), [AsIf/Optimizations/IoU.lean](../AsIf/Optimizations/IoU.lean) (`bounds`)
- **Assumptions & Gaps `[C]`**: Stable sort specification is a premise; C++ codegen, tensor layout, and PyTorch dispatcher are outside Lean proofs. Detector capture requires external torchvision weights (`make detector-fetch`).
- **Test / Evidence**: [docs/nms.md](nms.md), [docs/nms-results.md](nms-results.md), `benchmarks/evidence/nms-*.tar.gz`, `benchmarks/evidence/detector-*.tar.gz`
- **Reproduction**: `make iou-isa iou-all evidence-vision` (offline); `make detector-fetch detector-capture nms-original nms-check detector-check` (external assets).

### CLM-007 — Correctly-Rounded Binary16 and BF16 FMA via Directed Round-to-Odd
- **Evidence Types**: `[P]` `[E]` `[B-PR]` `[C]`
- **Claim**: Two directed `binary32` FMAs (round-to-odd) compute single-rounded `binary16` and `bfloat16` FMA across all $2^{48}$ input triples (`as-if-odd`), avoiding double-rounding witnesses (`6e00 3c03 0400` in binary16; `3fc0 3f83 1780` in BF16).
- **Implementation**: [llvm/Odd.h](../llvm/Odd.h)
- **Lean Theorems**: [AsIf/Optimizations/OddFMA.lean](../AsIf/Optimizations/OddFMA.lean), [AsIf/Optimizations/OddBits.lean](../AsIf/Optimizations/OddBits.lean)
- **Assumptions & Gaps `[C]`**: Requires EVEX static directed rounding (`{rd-sae}`/`{ru-sae}`) or equivalent; status flags/traps unobserved.
- **Test / Evidence**: [docs/odd.md](odd.md), `benchmarks/evidence/odd-*.tar.gz`
- **Reproduction**: `make odd-proof odd-shapes odd-native odd-isa evidence-core`.

### CLM-008 — Single-FMA Exact BF16 FMA (`BFOne`) and Exact 48-Bit Error Census
- **Evidence Types**: `[P]` `[E]` `[B-PR]` `[C]`
- **Claim**: One nearest-even `binary32` FMA plus an unsigned addend-magnitude test (`far`) computes exact single-rounded BF16 FMA over all $2^{48}$ triples (`BFOne.lane_correct`); exact combinatorial proof (`BFOne.Census`) establishes `732,836,715,056` double-rounding errors among `278,189,309,952,000` ordered finite triples (`0.26343%`); paired LLVM pass `as-if-bfpack` achieves `1.5811–1.5905×` over `as-if-odd` on warm Zen 5 rows (while elementwise `as-if-bfone` loses and handwritten paired 2-FMA `odd` remains fastest).
- **Implementation**: [llvm/BFOne.h](../llvm/BFOne.h), [benchmarks/bfone.c](../benchmarks/bfone.c)
- **Lean Theorems**: [AsIf/Optimizations/BFOne/Bits.lean](../AsIf/Optimizations/BFOne/Bits.lean) (`lane_correct`), [AsIf/Optimizations/BFOne/Midpoint.lean](../AsIf/Optimizations/BFOne/Midpoint.lean) (`isolate`), [AsIf/Optimizations/BFOne/Census.lean](../AsIf/Optimizations/BFOne/Census.lean) (`errors`, `triples`), [AsIf/Optimizations/BFOne/LLVM.lean](../AsIf/Optimizations/BFOne/LLVM.lean), [AsIf/Optimizations/BFOne/Packed.lean](../AsIf/Optimizations/BFOne/Packed.lean)
- **Assumptions & Gaps `[C]`**: Status flags/traps/alternate rounding modes excluded; LLVM lowering verified via IR/native/UBSan tests, not mechanized inside LLVM.
- **Test / Evidence**: [docs/bfone.md](bfone.md), [docs/bfone-results.md](bfone-results.md), `benchmarks/evidence/bfone-*.tar.gz`, `benchmarks/evidence/passes-bfone.json.gz`
- **Reproduction**: `make bfone-proof bfpack-proof bfone-census bfone-replay bfone-shapes bfone-native bfone-isa evidence-bf16`.

### CLM-009 — Exact `hypot(x, y) < r`, Pythagorean Ties, CR `hypotf`, and Raw-ELF / RDNA 2 Proofs
- **Evidence Types**: `[P]` `[E]` `[S]` `[B-PR]` `[C]`
- **Claim**: Formal IEEE-754 `hypot`/`hypot3` specification with kernel-checked Pythagorean ties in both parities (`tie_{even,odd}_binary{32,64}`), Sterbenz's Lemma (`AsIf/Float/EFT.lean`), 2-FMA guarded fast path + exact Sterbenz fallback (`HypotCompare`, `HypotExact`), raw-ELF AVX-512 proofs (`121 B`, `456 B` loop `row32_correct`, `126 B`, `154 B` CR block), live-pinned RADV RDNA 2 ISA (`164 B`, SHA-256 `c5101e17...`, `21.74×` vs FP64 pairwise), live-pinned Apple M5 Pro ARM64 (`80 B`), and LLVM pass `as-if-hypot` (`174` pre-registered paired comparisons on Zen 5).
- **Implementation**: [kernels/x86_64/hypot_lt.S](../kernels/x86_64/hypot_lt.S), [kernels/aarch64/hypot_lt.S](../kernels/aarch64/hypot_lt.S), [kernels/vulkan/hypot_lt_asif.spvasm](../kernels/vulkan/hypot_lt_asif.spvasm), [kernels/metal/asif_metal.metal](../kernels/metal/asif_metal.metal), [llvm/Hypot.h](../llvm/Hypot.h)
- **Lean Theorems**: [AsIf/Float/Hypot.lean](../AsIf/Float/Hypot.lean), [AsIf/Float/EFT.lean](../AsIf/Float/EFT.lean), [AsIf/Optimizations/HypotCompare.lean](../AsIf/Optimizations/HypotCompare.lean), [AsIf/Optimizations/HypotExact.lean](../AsIf/Optimizations/HypotExact.lean), [AsIf/X86/HypotLoop.lean](../AsIf/X86/HypotLoop.lean), [AsIf/X86/HypotCRBlock.lean](../AsIf/X86/HypotCRBlock.lean), [AsIf/GPU/AMDHypot.lean](../AsIf/GPU/AMDHypot.lean), [AsIf/AArch64/HypotBlock.lean](../AsIf/AArch64/HypotBlock.lean), [AsIf/RISCV/HypotBlock.lean](../AsIf/RISCV/HypotBlock.lean)
- **Assumptions & Gaps `[C]`**: Guarded fast path regresses (`0.93×` on M5 Pro) when 50% of inputs lie within `±5` ULPs of the boundary; RISC-V `HypotBlock` is cross-assembled only; Metal 4 AGX binary is opaque.
- **Test / Evidence**: [docs/hypot.md](hypot.md), [docs/hypot-results.md](hypot-results.md), [docs/apple-silicon.md](apple-silicon.md), `benchmarks/evidence/hypot-*.tar.gz`, `benchmarks/evidence/passes-hypot.json.gz`
- **Reproduction**: `make hypot hypot-text hypot-ir hypot-native gpu-hypot-soft evidence-math` (local); `make gpu-hypot-bench gpu-hypot-isa` (AMD RDNA 2).

### CLM-010 — Exact `cbrt` Comparison Elimination & All-$2^{32}$ Pure-FP32 CR `cbrtf`
- **Evidence Types**: `[P]` `[E]` `[B-PR]` `[C]`
- **Claim**: Exact monotone `cbrt` preimage theorem (`CbrtCompare`, `as-if-cbrt`) and pure-FP32 TwoProd + Halley + integer `clz`/`FindUMsb` `cbrtf_cr` achieving `0 / 4,294,967,296` differences vs CORE-MATH/exact cube midpoints across AMD Zen 5, AMD RDNA 2 (`0.1678 ns/el`), Apple M5 Pro NEON (`2.30×` vs Apple `libm`), Apple Metal 4 (`92.88B/s` compute-64), and NVIDIA L4 (`32.15 Gelem/s`, parity with CUDA `cbrtf`).
- **Implementation**: [kernels/x86_64/math_core_cr.h](../kernels/x86_64/math_core_cr.h), [kernels/vulkan/cbrtf_cr.spvasm](../kernels/vulkan/cbrtf_cr.spvasm), [kernels/metal/asif_metal.metal](../kernels/metal/asif_metal.metal), [kernels/cuda/asif_h100.cu](../kernels/cuda/asif_h100.cu), [llvm/Cbrt.h](../llvm/Cbrt.h)
- **Lean Theorems**: [AsIf/Float/Cbrt.lean](../AsIf/Float/Cbrt.lean), [AsIf/Optimizations/CbrtCompare.lean](../AsIf/Optimizations/CbrtCompare.lean)
- **Assumptions & Gaps `[C]`**: Correctness of the Halley + TwoProd `cbrtf_cr` implementation itself is established by exhaustive all-$2^{32}$ enumeration (`make cbrt-all`), not a Lean proof of the polynomial/Halley body. CUDA/Metal GPU `cbrtf` baselines are documented non-CR (`≤ 1` ULP or SFU).
- **Test / Evidence**: [docs/cbrt.md](cbrt.md), [docs/apple-silicon.md](apple-silicon.md), [docs/accelerators.md](accelerators.md), `benchmarks/evidence/cbrt.tar.gz`, `.local/evidence/nvidia_l4_evidence.json`
- **Reproduction**: `make cbrt cbrt-all cbrt-ir cbrt-native gpu-cbrt-soft evidence-math` (local); `make gpu-cbrt-all gpu-cbrt-bench` (RDNA 2).

### CLM-011 — Monotone Preimage Framework & 45 Registered LLVM 23 Passes (`as-if-*`)
- **Evidence Types**: `[P]` `[E]` `[B-PR]` (for `explog`) / `[B-EX]` (for later passes) `[C]`
- **Claim**: `AsIf.Optimizations.MonotoneCompare` proves general monotone preimage elimination over `Format`; `llvm/AsIf.cpp` registers `45` pass names (`10` core/BF16/divide/root/chain passes + `35` elementary/special-function comparison passes through `as-if-century`), each verified by FileCheck (with fast-math and `errno` refusal controls), exhaustive all-$2^{32}$ native Zen 5 differential checks (`0` diffs), and 4-target `llc` codegen (`sm_90`, `gfx1100`, `aarch64`, `riscv64`).
- **Implementation**: [llvm/AsIf.cpp](../llvm/AsIf.cpp) + 39 `llvm/*.h` headers
- **Lean Theorems**: [AsIf/Optimizations/MonotoneCompare.lean](../AsIf/Optimizations/MonotoneCompare.lean), [AsIf/Optimizations/ActivationGate.lean](../AsIf/Optimizations/ActivationGate.lean), plus `*Compare.lean` modules (`TanhErfCompare` through `CenturyCompare`)
- **Assumptions & Gaps `[C]`**: **Important distinction**: `MonotoneCompare`, `RootCompare`, `Divide`, `HypotCompare`, and `CbrtCompare` prove theorems directly on `AsIf.Float.Format`/`Grid`; later `*Compare.lean` modules (`LgammaCompare`..`CenturyCompare`) prove abstract `Int → Int` order-theoretic templates assuming monotonicity/cut hypotheses. Concrete pass soundness relies on exhaustive all-$2^{32}$ native testing (`tests/llvm/*_native.c`) against `math_core_cr.h`, not Lean verification of `llvm/*.h`. Cross-TU scalar speedups (`5×–10,951×`) reflect eliminating calls to slow scalar DF math kernels, not realistic whole-application gains.
- **Test / Evidence**: [docs/explog.md](explog.md), [docs/actgate.md](actgate.md), [docs/math-core-cr.md](math-core-cr.md), `benchmarks/evidence/explog.tar.gz`, `tests/llvm/*.{ll,c}`, `.local/evidence/zen5_p39_century_evidence.txt`
- **Reproduction**: `make explog-ir explog-native century-ir century-native multiarch-codegen` (or `make -f llvm/targets.mk` targets; full `llvm/targets.mk check` sweeps all passes).

### CLM-012 — Batch vs. Serial Arithmetic Divergence in Stock `llama.cpp` BF16 & Fixed-Pitch Assembly Tiles
- **Evidence Types**: `[P]` `[S]` `[B-PR]` `[C]`
- **Claim**: On pinned unmodified `llama.cpp` (`9f7ebbcb`, SmolLM2-135M BF16, Zen 5), stock batched prefill diverges from serial single-token execution (`55,000,591 / 55,001,088` logit words across 36 sweeps; greedy flips on seed 11 len 63 and seed 29 lens 41/63/64/128) due to single-chain `llamafile_sgemm` vs two-chain `ggml_vec_dot_bf16` and tiled attention at `n ≥ 64`; fixed-pitch decoded AVX-512 tiles (`4×2`, `4×3`, `8×1`) + vector attention reproduce serial bits across `1–8` workers with `2.78–2.81×` speedup vs forced row fallback (`1T`, 64-tok) and `~2.48×` at `4T` (while 8-worker single-token calls are slower).
- **Implementation**: [experiments/matrix/product.c](../experiments/matrix/product.c), [experiments/matrix/team.c](../experiments/matrix/team.c), [benchmarks/matrix.c](../benchmarks/matrix.c), [benchmarks/pool.c](../benchmarks/pool.c)
- **Lean Theorems**: [AsIf/X86/DotTile.lean](../AsIf/X86/DotTile.lean), [AsIf/X86/FixedProduct.lean](../AsIf/X86/FixedProduct.lean), [AsIf/X86/FixedInterleave.lean](../AsIf/X86/FixedInterleave.lean), [AsIf/X86/PanelProduct.lean](../AsIf/X86/PanelProduct.lean), [AsIf/X86/LibraryRow.lean](../AsIf/X86/LibraryRow.lean)
- **Assumptions & Gaps `[C]`**: Specific to one pinned CPU library (`libggml-cpu.so` SHA-256 `94591677...`), one 135M BF16 model, and Zen 5 AVX-512 BF16; context `< 512` (below split-KV threshold). Requires external `llama.cpp` build and BF16 weights.
- **Test / Evidence**: [docs/matrix.md](matrix.md), [docs/tiles-results.md](tiles-results.md), [docs/team.md](team.md), [docs/team-results.md](team-results.md), `benchmarks/evidence/matrix-*.tar.gz`, `tiles-*.tar.gz`, `team-*.tar.gz`
- **Reproduction**: `make evidence-vision evidence-inference` (offline replay); `make llama-build smol-fetch matrix-check matrix-ubsan matrix-sweep fixed-library` (live with external weights).

### CLM-013 — Exact Two-Row Readout-Selection Counterexamples (`[xd`, `."l`) and Causal Interventions
- **Evidence Types**: `[P]` `[S]` `[C]`
- **Claim**: Toggling `mask=2` (last logit only) vs `mask=3` (both logits) on pinned SmolLM2-135M BF16 flips greedy tokens (`[xd`: `28 ↔ 77`; `."l`: `1764 ↔ 23`) with byte-identical KV caches; single-coordinate interventions flip the winner in both directions (coordinate `1326` 1-ULP shift crossing a BF16 midpoint on `[xd`; coordinate `377` exact BF16 halfway tie `0xbfbe8000` vs `0xbfbe8001` on `."l`), backed by Lean-checked certificates for all 74 distinct 49,152-word score rows and `.rodata`/GGUF binding checks.
- **Implementation**: [benchmarks/readout.c](../benchmarks/readout.c), [tools/check_readout_bindings.py](../tools/check_readout_bindings.py)
- **Lean Theorems**: [AsIf/X86/ReadoutLayout.lean](../AsIf/X86/ReadoutLayout.lean), [AsIf/X86/Activation.lean](../AsIf/X86/Activation.lean), [AsIf/X86/Mean.lean](../AsIf/X86/Mean.lean), [AsIf/Optimizations/PackedWinner.lean](../AsIf/Optimizations/PackedWinner.lean)
- **Assumptions & Gaps `[C]`**: Prompts were targeted near-ties on one 135M BF16 model and do not measure real-world flip prevalence.
- **Test / Evidence**: [docs/readout.md](readout.md), `benchmarks/evidence/readout.xz` (`107 MB`), `benchmarks/evidence/readout-edits.xz` (`3.7 MB`)
- **Reproduction**: `make evidence-records bench-test` (offline lossless archive replay); `make readout-isa readout-bindings readout-certs readout-check readout-team` (requires pinned BF16 model).

### CLM-014 — Retained KV-Cache Divergence (`A train`) and Exact Speculative Greedy Verification
- **Evidence Types**: `[P]` `[S]` `[B-PR]` `[C]`
- **Claim**: Identical first token (`314`) with stock-batch vs serial KV cache diverges on the very next token (` is 10` vs ` is moving at a`); `AsIf.Optimizations.Greedy` proves arbitrary-draft batched verification with rollback preserves exact `(token, scores)` and KV state of sequential decoding; preselected edit prompts run `1.43–2.40×` faster on Zen 5, though SmolLM2-135M failed all three edit tasks by copying input text (preserved negative caveat).
- **Implementation**: [benchmarks/greedy.c](../benchmarks/greedy.c), [benchmarks/greedy_ngram.cpp](../benchmarks/greedy_ngram.cpp)
- **Lean Theorems**: [AsIf/Semantics/Causal.lean](../AsIf/Semantics/Causal.lean) (`batch_cons`, `Model.discard`), [AsIf/Optimizations/Greedy.lean](../AsIf/Optimizations/Greedy.lean) (`committed`, `resume`, `greedy`), [AsIf/Semantics/Rejected.lean](../AsIf/Semantics/Rejected.lean)
- **Assumptions & Gaps `[C]`**: Proof assumes per-position computation is batch-shape independent (which requires fixed-order kernels such as CLM-012).
- **Test / Evidence**: [docs/retained.md](retained.md), [docs/greedy.md](greedy.md), [docs/greedy-results.md](greedy-results.md), `benchmarks/evidence/retained.xz`, `benchmarks/evidence/greedy-*.tar.gz`
- **Reproduction**: `make evidence-inference evidence-records` (offline); `make retained-check rejected` (requires pinned BF16 model).

### CLM-015 — Scale-Invariant Power-of-Two Online Softmax & FlashAttention
- **Evidence Types**: `[P]` `[S]` `[B-EX]` `[C]`
- **Claim**: Standard FlashAttention `exp(m₁ - m₂)` rescaling fails IEEE-754 distributivity (`standard_flash_rescale_not_distributive`: `0x3fc00000 ≠ 0x3fc00001`), causing `113–124 / 128` output drifts across `Bc ∈ {16, 256}`; integer-exponent power-of-two rescaling (`2^(k_old - k_new)`) distributes bit-exactly across all 4 rounding modes under `NormalSafe`, equates 1-pass tiled online accumulation to 2-pass global accumulation (`online_pow2_eq_twopass`), has a 3-ISA raw-ELF pillar (`OnlineRescale`), and matches hash `5c53b4e5dc8cbbfc` (`N=2048`) across all 7 physical silicons (4 vendors).
- **Implementation**: [kernels/x86_64/online_rescale.S](../kernels/x86_64/online_rescale.S), [kernels/aarch64/online_rescale_neon.S](../kernels/aarch64/online_rescale_neon.S), [kernels/riscv/online_rescale_rvv.S](../kernels/riscv/online_rescale_rvv.S), [kernels/vulkan/llm_softmax_pow2.spvasm](../kernels/vulkan/llm_softmax_pow2.spvasm), [kernels/metal/asif_llm.metal](../kernels/metal/asif_llm.metal)
- **Lean Theorems**: [AsIf/Optimizations/OnlineSoftmax.lean](../AsIf/Optimizations/OnlineSoftmax.lean) (`standard_flash_rescale_not_distributive`, `fadd_scaleDown_distrib`, `online_pow2_eq_twopass`, `batch_eval_invariant`), [AsIf/X86/OnlineRescale.lean](../AsIf/X86/OnlineRescale.lean), [AsIf/AArch64/OnlineRescaleNEON.lean](../AsIf/AArch64/OnlineRescaleNEON.lean), [AsIf/RISCV/OnlineRescaleRVV.lean](../AsIf/RISCV/OnlineRescaleRVV.lean) (`three_isa_online_rescale_equiv`)
- **Assumptions & Gaps `[C]`**: `online_pow2_eq_twopass` requires `NormalSafe` (breaks if logit spread `Δk > 126` forces subnormal intermediates); outer loops and software `exp2` (`max_err = 0.87 ULP`) are tested, not ELF-proved; Metal 4 software `exp2` softmax is `0.75×` vs HW SFU and TPU v5e sequential `lax.scan` is `6.15×` slower than `jax.nn.softmax`.
- **Test / Evidence**: [docs/online-softmax.md](online-softmax.md), [docs/accelerators.md](accelerators.md), `.local/evidence/{nvidia_l4,nvidia_t4,google_tpu_v5e}_evidence.json`
- **Reproduction**: `make llm-softmax online-rescale-text gpu-llm-soft` (local); `make gpu-llm` (RDNA 2).

### CLM-016 — Canonical 32-Lane `RMSNorm` and Two-Pass `LayerNorm` / `GroupNorm`
- **Evidence types** include arithmetic proofs, conditional ISA models, direct comparisons and historical hashes.
- **Claim under review.** Ordered 32-lane passes can be specified independently of chunking. Reassociation and one-pass variance can change binary32 results. A fixed row digest does not establish arbitrary device equivalence. The inherited Vulkan RMSNorm guarantee is [refuted on sparse rows](inference-audit.md#three-independent-rmsnorm-failures-clm-016).
- **Implementation**: [kernels/x86_64/rmsnorm.S](../kernels/x86_64/rmsnorm.S), [kernels/x86_64/layernorm.S](../kernels/x86_64/layernorm.S), [kernels/x86_64/llm_rmsnorm.h](../kernels/x86_64/llm_rmsnorm.h), [kernels/x86_64/llm_layernorm.h](../kernels/x86_64/llm_layernorm.h)
- **Lean Theorems**: [AsIf/Optimizations/RMSNorm.lean](../AsIf/Optimizations/RMSNorm.lean), [AsIf/Optimizations/LayerNorm.lean](../AsIf/Optimizations/LayerNorm.lean), [AsIf/X86/RMSNorm.lean](../AsIf/X86/RMSNorm.lean), [AsIf/X86/LayerNorm.lean](../AsIf/X86/LayerNorm.lean) (+ `AArch64` & `RISCV` counterparts)
- **Assumptions and gaps.** RMSNorm rounds sqrt and division separately. LayerNorm supplies a reciprocal-square-root function as a parameter in Lean. [The new RMSNorm scalar and streaming proof](../AsIf/Optimizations/RMSArithmetic.lean) is separate from the ISA loop models and requires full paired blocks. See the [active vector length review](cross-audit.md) for RISC-V.
- **Test / Evidence**: [docs/rmsnorm.md](rmsnorm.md), [docs/layernorm.md](layernorm.md), `.local/evidence/{nvidia_l4,google_tpu_v5e}_evidence.json`
- **Reproduction**: `make llm-rmsnorm rmsnorm-text llm-layernorm layernorm-text gpu-rmsnorm-soft` (local); `make gpu-rmsnorm` (RDNA 2).

### CLM-017 — Exact Quantized Dot Products & Tiled GEMM (`Q4_0 × Q8_0`, `MXFP4`, `FP8 E4M3`)
- **Evidence Types**: `[P]` `[S]` `[B-EX]` `[C]`
- **Claim**: Exact integer-arithmetic bias identities (`vnni_unsigned_bias_identity`, `mxfp4_vnni_bias_identity`) and overflow-free block bounds (`|Q4×Q8| ≤ 32,768`, `|MXFP4| ≤ 4,608`, `|E4M3| < 2^41`) prove exact tile-invariant `VPDPBUSD`/`SDOT`/`INT64` accumulation; 3-ISA raw-ELF proofs cover `QuantDot` and `PackedGemm` (`sdot_gemm_2x2_eq_vnni_gemm_2x2`); cross-silicon hashes match across Zen 5, RDNA 2, Apple M5 Pro, Metal 4, NVIDIA L4/T4, and Google TPU v5e (`Q4_0 = 88f781674f057025`, `MXFP4 = ce3d2d8ef3081efc`).
- **Implementation**: [kernels/x86_64/quantdot_vnni.S](../kernels/x86_64/quantdot_vnni.S), [kernels/x86_64/packed_gemm_vnni.S](../kernels/x86_64/packed_gemm_vnni.S), [kernels/aarch64/quantdot_sdot.S](../kernels/aarch64/quantdot_sdot.S), [kernels/aarch64/packed_gemm_sdot.S](../kernels/aarch64/packed_gemm_sdot.S), [kernels/riscv/quantdot_rvv.S](../kernels/riscv/quantdot_rvv.S), [kernels/riscv/packed_gemm_rvv.S](../kernels/riscv/packed_gemm_rvv.S)
- **Lean Theorems**: [AsIf/Optimizations/QuantDot.lean](../AsIf/Optimizations/QuantDot.lean), [AsIf/Optimizations/FP8MXFP4.lean](../AsIf/Optimizations/FP8MXFP4.lean), [AsIf/X86/QuantDot.lean](../AsIf/X86/QuantDot.lean), [AsIf/X86/PackedGemmVNNI.lean](../AsIf/X86/PackedGemmVNNI.lean), [AsIf/AArch64/PackedGemmSDOT.lean](../AsIf/AArch64/PackedGemmSDOT.lean), [AsIf/RISCV/PackedGemmRVV.lean](../AsIf/RISCV/PackedGemmRVV.lean)
- **Assumptions & Gaps `[C]`**: `FP8 E4M3` and `MXFP4` are source-proved + hardware-tested (not ELF-decoded); RVV is cross-assembled only.
- **Test / Evidence**: [docs/quantdot.md](quantdot.md), [docs/frontiers.md](frontiers.md), [docs/accelerators.md](accelerators.md)
- **Reproduction**: `make llm-quantdot quantdot-text llm-frontiers gpu-quantdot-soft` (local); `make gpu-quantdot` (RDNA 2).

### CLM-018 — Direct reciprocal square root and related device claims

The [input census and split audit](rsqrt-cr.md) distinguish the direct
and staged operations and the exact integer identities from the executed
roundings. The original text at `75a79f76` conflated an all-encoding
claim with a reduced grid, device samples and timings. Its universal
inference and speed comparisons are withdrawn. Use the [separate device
records](accelerators.md) for CUDA and XLA and the [Apple scope](apple-silicon.md)
for Metal. Hardware and backend conclusions require their individual
checks. The theorem about the first word above one does not verify
device residual arithmetic.

### CLM-019 — 6-Silicon, 4-Vendor Bit-Exact 30-Layer SmolLM2-135M `Q4_0` Inference
- **Evidence Types**: `[P]` (component models) `[S]` `[B-EX]` `[C]`
- **Claim**: On one 41-token English prompt with pure `Q4_0` SmolLM2-135M-Instruct weights (`SHA-256 dd00ccd6...`), six physical silicon engines across AMD (Zen 5, RDNA 2), Apple (M5 Pro ARM64, Metal 4), NVIDIA (Tesla T4 CUDA, `0 / 2,923` approx PTX), and Google (TPU v5e INT8 MXU) produce identical hashes for 24 generated tokens, 49,152 final logits, and 30-layer K/V caches (`797,952` f32 words including `11,520` zero-padding slots; AMD CPU vs Vulkan checked byte-for-byte = `3,191,904` bytes SHA-256 `a8fa9690...`), invariant across `B=1` vs `B=41` and `1T`/`8T`/`16T`, whereas stock `cuBLAS` on the same T4 drifts on `83.7–90.8%` of outputs between `B=1` and `B=41`.
- **Implementation**: [kernels/x86_64/llm_smol.h](../kernels/x86_64/llm_smol.h), [kernels/cuda/asif_smol_cuda.cu](../kernels/cuda/asif_smol_cuda.cu), [kernels/tpu/asif_smol_tpu.py](../kernels/tpu/asif_smol_tpu.py), [kernels/metal/asif_transformer.metal](../kernels/metal/asif_transformer.metal), [tests/kernels/llm_smol.c](../tests/kernels/llm_smol.c)
- **Lean Theorems**: [AsIf/Optimizations/TransformerBlock.lean](../AsIf/Optimizations/TransformerBlock.lean), [AsIf/Optimizations/RoPE.lean](../AsIf/Optimizations/RoPE.lean), [AsIf/Optimizations/TransformerCompose.lean](../AsIf/Optimizations/TransformerCompose.lean)
- **Assumptions & Gaps `[C]`**: **Single model (135M `Q4_0`) and single 41-token prompt.** Lean proves abstract component composition, NOT end-to-end equivalence of the C/Vulkan/Metal/CUDA/JAX runtime implementations. Exploratory comparison vs `llama.cpp` (`12,237` vs `6,013` tok/s) uses different activation scales and diverges after token 18, so it does NOT prove a speedup at identical numerical output. Requires external `smol-q4_0.gguf` weights.
- **Test / Evidence**: [docs/smol-4silicon.md](smol-4silicon.md), [VERIFICATION.md](../VERIFICATION.md), `.local/evidence/{nvidia_t4_smol,google_tpu_v5e_smol}_evidence.json`
- **Reproduction**: `make smol-fetch llama-build && bash tools/prepare-smol.sh && make llm-smol gpu-smol && python3 tools/compare-smol.py` (Zen 5 + RDNA 2); external hardware required for Apple/NVIDIA/TPU.

### CLM-020 — Deterministic Non-Greedy Sampling (`Top-K`, `Min-P`, `Top-P`) & `Philox-4x32-10`
- **Evidence Types**: `[P]` `[S]` `[C]`
- **Claim**: Strict canonical tie-breaking `(prob desc, token_id asc)`, concrete binary32 1-ULP `Top-P` nucleus-flip counterexample (`0x3f666667` vs `0x3f666666` flips support `{0,1} → {0,1,2}`), exact `Philox-4x32-10` Salmon et al. test vector (`rfl`), exact 24-bit uniform conversion (`philox_uniform24_exact_f32`), and bit-exact non-greedy SmolLM2-135M sampling across Zen 5 (`1T B=1 == 8T B=41`), Apple M5 Pro, and NVIDIA T4 (`Philox` verified across 3 vendors).
- **Implementation**: [kernels/x86_64/llm_sampling.h](../kernels/x86_64/llm_sampling.h), [tests/kernels/llm_sampling.c](../tests/kernels/llm_sampling.c)
- **Lean Theorems**: [AsIf/Optimizations/Sampling.lean](../AsIf/Optimizations/Sampling.lean) (`topP_1ulp_drift_flip_counterexample`, `philox4x32_10_zero_vector`, `philox_uniform24_exact_f32`, `sampleBatch_independent`), [AsIf/Sampling/NucleusPhilox.lean](../AsIf/Sampling/NucleusPhilox.lean)
- **Assumptions & Gaps `[C]`**: Native C sampler verified by differential testing, not extracted from Lean; real-model check requires `.local/refs/smol-q4_0.gguf`.
- **Test / Evidence**: [docs/sampling.md](sampling.md), `.local/evidence/zen5_nucleus_philox_evidence.txt`
- **Reproduction**: `make llm-sampling` (synthetic tests run locally without weights; real-model check requires `smol-q4_0.gguf`).

### CLM-021 — PagedAttention, Copy-on-Write Prefix Caching, and Split-KV Drift Counterexample
- **Evidence Types**: `[P]` `[S]` `[B-EX]` `[C]`
- **Claim**: Canonical 16-token logical-tile PagedAttention over arbitrary scrambled physical pages (`blockSize > 0`) and CoW shared prefixes produces bit-identical outputs to contiguous unpaged causal attention (`pagedPow2Attn_eq_contiguous`, `prefixShare_after_cow_append`, `prefixCache_block_savings`), whereas parallel Split-KV tree reduction diverges (`splitKV_order_drift_counterexample`: `0x4b800001` vs `0x4b800000`); verified with `0 / 393,216` logit diffs on SmolLM2-135M across Zen 5 (`2.22×`) and Apple M5 Pro (`2.67×`), and unified CoW + Philox serving (`block_size ∈ {16, 7}`, `0 / 196,608` logits, `1.83×` Zen 5 / `4.13×` M5 Pro).
- **Implementation**: [kernels/x86_64/llm_paged_attn.h](../kernels/x86_64/llm_paged_attn.h), [tests/kernels/llm_paged_attn.c](../tests/kernels/llm_paged_attn.c), [tests/kernels/llm_smol_serve.c](../tests/kernels/llm_smol_serve.c)
- **Lean Theorems**: [AsIf/Optimizations/PagedAttention.lean](../AsIf/Optimizations/PagedAttention.lean), [AsIf/Optimizations/PagedPrefixELF.lean](../AsIf/Optimizations/PagedPrefixELF.lean)
- **Assumptions & Gaps `[C]`**: CoW page-table runtime in C is tested, not formally verified end-to-end; real-model checks require `smol-q4_0.gguf`.
- **Test / Evidence**: [docs/paged-attention.md](paged-attention.md)
- **Reproduction**: `make llm-paged-attn llm-smol-serve` (synthetic tests run without weights; SmolLM2 tests require `smol-q4_0.gguf`).

### CLM-022 — Deterministic MoE Top-K Routing, DDP AllReduce, and `AdamW`
- **Evidence Types**: `[P]` `[S]` `[C]`
- **Claim**: Canonical lowest-index tie-breaking makes MoE Top-K routing order- and shard-merge-invariant (vs concrete tie-flip counterexample `moe_tie_order_flip_counterexample`); fixed-point lattice gradient AllReduce (`gradAllReduce_append`) achieves `0 / 1,024` order diffs (vs `619 / 1,024` in FP32); 16-step `AdamW` (`hash=ae5ca3912830072f`) matches across Zen 5, Apple M5 Pro, NVIDIA L4/T4, Google TPU v5e, and `8+8` checkpoint/resume.
- **Implementation**: [tests/kernels/llm_frontiers.c](../tests/kernels/llm_frontiers.c), [kernels/cuda/asif_h100.cu](../kernels/cuda/asif_h100.cu), [kernels/tpu/asif_tpu_v6e.py](../kernels/tpu/asif_tpu_v6e.py)
- **Lean Theorems**: [AsIf/Optimizations/MoETopK.lean](../AsIf/Optimizations/MoETopK.lean), [AsIf/Optimizations/DetTraining.lean](../AsIf/Optimizations/DetTraining.lean)
- **Assumptions & Gaps `[C]`**: Evaluated on synthetic small-scale tensors (`P=1024`, `E=256`), not multi-node distributed training; fixed-point AllReduce assumes gradients fit within lattice dynamic range without saturation.
- **Test / Evidence**: [docs/frontiers.md](frontiers.md), [docs/accelerators.md](accelerators.md), `.local/evidence/{nvidia_l4,google_tpu_v5e}_evidence.json`
- **Reproduction**: `make llm-frontiers` (local CPU).

### CLM-023 — Scientific Linear Algebra & Deterministic FlashAttention Backward Across 5 Backends
- **Evidence Types**: `[P]` `[S]` `[B-EX]` `[C]`
- **Claim**: Pure-FP32 deterministic implementations of 1024-pt Radix-2 FFT + PowerSpec (using 0-ULP `sincosf_cr`), `64×64` SPD Cholesky + TRSM (using 0-ULP `cr_rsqrtf` + `Dot2`), `64×64` Power-of-Two FlashAttention-2 Forward + Full Backward (`dQ`/`dK`/`dV`), and `64×64` Compensated `Dot2` / Ozaki-slice GEMM produce `0` bit differences across all 9 canonical hashes on AMD Zen 5, Apple M5 Pro CPU, Apple Metal 4 GPU, NVIDIA T4 CUDA (`--fmad=false`), and JAX/XLA GPU (`lax.optimization_barrier`).
- **Implementation**: [kernels/x86_64/sci_linalg.h](../kernels/x86_64/sci_linalg.h), [tests/kernels/sci_linalg.c](../tests/kernels/sci_linalg.c), [tests/kernels/scilin_det_train.c](../tests/kernels/scilin_det_train.c), [tests/kernels/metal_scilin_det.m](../tests/kernels/metal_scilin_det.m), [kernels/tpu/asif_scilin_tpu.py](../kernels/tpu/asif_scilin_tpu.py)
- **Lean Theorems**: [AsIf/Optimizations/SciLinAlg.lean](../AsIf/Optimizations/SciLinAlg.lean), [AsIf/Optimizations/SciLinComposition.lean](../AsIf/Optimizations/SciLinComposition.lean)
- **Assumptions & Gaps `[C]`**: Small matrix sizes (`64×64` / `128×128`, `N=1024` FFT); JAX/XLA suite hardware-verified on T4 GPU and stdlib-verified locally, NOT executed on physical TPU; `lax.optimization_barrier` incurs `2.3×–69×` slowdown on GPU.
- **Test / Evidence**: [docs/sci-linalg.md](sci-linalg.md), [docs/accelerators.md](accelerators.md), `.local/evidence/{zen5,apple_m5_cpu,apple_m5_metal4,nvidia_t4,jax_xla_t4}_scilin_det_evidence.txt`
- **Reproduction**: `make sci-linalg tpu-dryrun` (local CPU); Metal 4 / CUDA / XLA runs require external GPUs.

### CLM-024 — 39-Pillar 3-ISA Raw-ELF Equivalence Framework (`x86-64 AVX-512` == `ARM64 NEON` == `RISC-V RVV 1.0 VLA`)
- **Evidence Types**: `[P]` `[S]` `[B-EX]` `[C]`
- **Claim**: 39 numerical leaf kernels (`HypotBlock`, `QuantDot`, `PackedGemm`, `EFTDot2`, `RMSNorm`, `LayerNorm`, `OnlineRescale`, `RoPE`, `FFTBfly`, `LayerNormAffine`, `TRSMUpdate`, `CompSGD`, `AdamWMoments`, `AttnScoreShift`, `AdamWWeightUpdate`, `SwiGLURes`, `MoETop2Merge`, `LoRAMerge`, `FlashAttnVAcc`, `CFGLerp`, `CMulConj`, `ResAddScale`, `RMSNormBwd`, `FlashBwdDS`, `LayerNormBwd`, `CrossEntropyBwd`, `PowerSpec`, `MSESq`, `MomentumSGD`, `SwiGLUBwd`, `AXPBY`, and the 8-kernel EFT/double-float suite `EFT2Sum`, `EFT2Prod`, `EFTCompFMA`, `DFAdd`, `DFMul`, `DFDiv`, `DFSqrt`, `DFRsqrt`) are decoded from raw ELF bytes in Lean across x86-64 AVX-512, ARM64 NEON, and VLA RISC-V RVV 1.0 (`VLEN ≥ 128`), pinned via `tools/check_text.py`, proved lane-equivalent across all 3 ISAs under finite-input hypotheses, and live-pinned on physical Zen 5 and Apple M5 Pro (e.g., Pillar #39 `DFRsqrt`: `106 B == 96 B == 82 B`, `hash=86dc656b709840bd` identical on Zen 5 `0.1460 ns/el` and M5 Pro `0.5478 ns/el`).
- **Implementation**: `kernels/x86_64/*.S`, `kernels/aarch64/*.S`, `kernels/riscv/*.S`, [tools/check_text.py](../tools/check_text.py)
- **Lean Theorems**: `AsIf/X86/*.lean`, `AsIf/AArch64/*.lean`, `AsIf/RISCV/*.lean`, [AsIf/Optimizations/EFTComposition.lean](../AsIf/Optimizations/EFTComposition.lean), [AsIf/Optimizations/TransformerBwdComposition.lean](../AsIf/Optimizations/TransformerBwdComposition.lean)
- **Assumptions & Gaps `[C]`**: **Zero physical RISC-V or QEMU RVV execution** (cross-assembly + hand-transcribed Lean model only). AArch64 ISA lacks a randomized standalone differential suite comparable to `make x86-isa`. Equivalence theorems assume finite inputs (default QNaN encodings differ between x86 and ARM/RISC-V), non-aliasing memory, non-wrapping addresses, and default RNE rounding. `DF*` proofs establish 3-ISA operational equivalence and concrete 48-bit witnesses, NOT general real-number error bounds over all inputs. Many modules share repetitive single-loop proof structure.
- **Test / Evidence**: [docs/multi-arch.md](multi-arch.md), `.local/evidence/zen5_p39_century_evidence.txt`, `.local/evidence/apple_m5_core100_evidence.txt`
- **Reproduction**: `make x86-isa multiarch-text df-rsqrt-text arm64-sdot-text riscv-rvv-text proof replay` (local Zen 5 + cross-assembly; live ARM64 execution requires ARM64 host).

### CLM-025 — 100-Function Zero-FP64 Pure-FP32 Math Core Across 5 Physical Backends
> **Refuted for correct rounding.** See [independent counterexamples](math-audit.md). Historical cross-backend agreement is a separate question.
- **Evidence Types**: `[P]` (partial components) `[E]` (cross-backend + ephemeral MPFR) `[B-EX]` `[C]`
- **Claim**: 100 unary `binary32` functions (plus `sincosf`) in `kernels/x86_64/math_core_cr.h` (pure FP32 + integer EFT/RTO + Bloom-filtered hard-point tables, zero FP64 hardware) produce `0` differences across all $2^{32}$ inputs on 5 physical backends: AMD Zen 5 scalar C, AMD Zen 5 16-wide AVX-512 (`math_core_avx512.h`), Apple M5 Pro 4-wide NEON (`math_core_neon.h`), Apple M5 Pro 20-core Metal 4 GPU (`asif_math_core_cr.metal`), and NVIDIA Tesla T4 CUDA (`--fmad=false --ftz=false --prec-div=true --prec-sqrt=true`, `0` `.approx`/`.ftz` PTX leaks in `k_cr_only`).
- **Implementation**: [kernels/x86_64/math_core_cr.h](../kernels/x86_64/math_core_cr.h), [kernels/x86_64/math_core_avx512.h](../kernels/x86_64/math_core_avx512.h), [kernels/aarch64/math_core_neon.h](../kernels/aarch64/math_core_neon.h), [kernels/metal/asif_math_core_cr.metal](../kernels/metal/asif_math_core_cr.metal), [tests/kernels/metal_math_core_cr.m](../tests/kernels/metal_math_core_cr.m)
- **Lean Theorems**: [AsIf/Optimizations/MathCoreCR.lean](../AsIf/Optimizations/MathCoreCR.lean) (sign symmetries, subnormal double-rounding witness, Payne-Hanek alignment, `exp2` split), [AsIf/Optimizations/SimdBloomGuard.lean](../AsIf/Optimizations/SimdBloomGuard.lean) (Bloom no-false-negative, LUT split, masked patch)
- **Assumptions & Gaps `[C]`**: **Critical trust boundary**: Lean proves only structural lemmas, NOT the 100 C function bodies or hard-point tables. Correct rounding against exact real values was checked during development via ephemeral 256-bit MPFR sweep scripts (using a `double` pre-filter + `±32` f64-ULP midpoint check; `#1–#14` in `tests/kernels/math_core_cr.c` compare against host `glibc` `double`). Cross-backend sweeps compare against our own C header `as_if_*_cr` (shared reference). No permanent tracked MPFR audit script yet covers all 100 functions. Scalar CPU execution is `10–30×` slower than `libmvec`. Baseline error counts on GPU include documented 1–3 ULP builtins and naive composite FP32 expressions.
- **Test / Evidence**: [docs/math-core-cr.md](math-core-cr.md), `.local/evidence/{zen5_avx512,apple_m5,apple_m5_neon,nvidia_t4}_core*_evidence.txt`
- **Reproduction**: `make math-core-cr math-core-avx512` (local Zen 5; `--all` sweeps all $2^{32}$ inputs); Apple M5 Pro NEON/Metal 4 and NVIDIA T4 CUDA require external hardware.

---

## Trust-Chain and External-Hardware Summary

| Dependency / Risk Class | Affected Claims | How an Independent Reviewer Can Audit |
|---|---|---|
| **Shared C reference + ephemeral MPFR pre-filter** | `CLM-025`, `CLM-011` (`#13–#35`) | Run a clean-room 256-bit MPFR sweep over `kernels/x86_64/math_core_cr.h` |
| **Hand-transcribed Lean ISA models (esp. unexecuted RVV)** | `CLM-002`, `CLM-003`, `CLM-009`, `CLM-012`, `CLM-015`, `CLM-016`, `CLM-017`, `CLM-024` | Run `make x86-isa`; execute `kernels/riscv/*.S` under `qemu-riscv64 -cpu rv64,v=true` |
| **Abstract `Int → Int` templates vs concrete C++ LLVM passes** | `CLM-011` (`as-if-lgamma` .. `as-if-century`) | Inspect `llvm/*.h`, check refusal controls, run `tests/llvm/*_native.c` |
| **Exploratory (non-pre-registered) timings** | `CLM-015`–`CLM-025` | Re-benchmark under [benchmarks/README.md](../benchmarks/README.md) with matched baselines |
| **External hardware required** | Apple M5 Pro (`CLM-002`, `009`, `010`, `015`–`025`); AMD RDNA 2 (`CLM-003`, `009`, `010`, `015`–`017`, `019`); NVIDIA L4/T4 (`CLM-010`, `015`–`020`, `022`, `023`, `025`); Google TPU v5e (`CLM-015`–`019`, `022`) | Local CPU checks + Lavapipe + `tpu-dryrun` + `cuda-ptx-check` + `multiarch-codegen` run without external hardware |
| **External model weights / binaries required** | `CLM-006` (torchvision Faster R-CNN), `CLM-004` (FFmpeg speech), `CLM-012`–`014`, `CLM-019`–`021` (`llama.cpp` + SmolLM2-135M) | Offline archives replay without downloads via `make evidence` |
