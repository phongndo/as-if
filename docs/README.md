# Research guide

[Research handoff](research-handoff.md) · [Optimization portfolio](optimization-portfolio.md) · [Verification tiers and reproduced false positives](verification-tiers.md)
[Independent baseline review and counterexamples](review.md) · [Cross-CPU audit](cross-audit.md) · [TwoSum errors](addition-errors.md) · [Product errors](product-errors.md) · [Training and scientific kernels](training-audit.md) · [Quantized inference](inference-audit.md) · [JAX arithmetic](jax-audit.md) · [Small-angle sine](tiny-sinpi.md) · [Rounding scaled pairs](pair-scaling.md)

[Run the checks](running.md) · [Benchmark protocol](../benchmarks/README.md) · [Verification scope](../VERIFICATION.md) · [Claim register](claim-register.md) · [Critical assessment](critical-assessment.md) · [Roadmap](../ROADMAP.md)

Start with [a conversion that loses one bit](bf16.md). Then follow the
[CPU](x86.md) or [GPU](gpu.md) study to see how the proof relates to the
instructions. Each study describes its assumptions. A theorem about one
kernel covers only part of a full model run.

## Numerical computing

| Question | Studies |
| --- | --- |
| When does rounding twice change the answer? | [Half precision and BF16](odd.md), [single rounding](bfone.md), [measurements](bfone-results.md) |
| How do we compute elementary functions accurately? | [Vector exponential](vector-exp.md), [Cube root](cbrt.md), [preserving both roundings](staged-root.md), [direct reciprocal-root algorithms](direct-root.md), [reciprocal square root](rsqrt-cr.md), [math functions and algorithm discovery](math-core-cr.md), [independent rounding audit](math-audit.md), [tail bounds](math-tails.md), [exp2 and attention](exp2-rounding.md), [normal CDF certificates](gaussian-rounding.md) |
| Which instructions does the proof cover? | [x86 instruction model](x86-isa.md), [multiple architectures](multi-arch.md), [Apple Silicon](apple-silicon.md), [accelerators](accelerators.md) |

## Compiler optimizations

| Problem | Studies |
| --- | --- |
| Eliminate a byte mask or an accidental register dependency | [Byte lookup synthesis](byte-lookup.md), [VPINSRW and exception flags](inkling-dot.md#two-dead-inputs-that-slowed-the-loop) |
| Replace expensive comparisons | [Square roots](root.md), [chains of operations](chains.md), [exponentials and logarithms](explog.md), [activation functions](actgate.md) |
| Preserve a threshold decision | [Division](divide.md), [differences](difference.md), [quotient measurements](quotient-results.md), [audio levels](rms.md) |
| Filter geometric candidates | [Distance queries](hypot.md), [widening counterexamples](hypot-audit.md), [distance measurements](hypot-results.md), [object detection](nms.md), [detection measurements](nms-results.md) |
| Trace earlier work | [Image quantization](evidence.md) |

## Reproducible inference

| Question | Studies |
| --- | --- |
| How fast can expert projections preserve the library's rounding order? | [Inkling NVFP4 by Q8_0 dots](inkling-dot.md), [byte lookups and prefetch](byte-lookup.md) |
| Can the same edited cache cell be silent or change a decision? | [Inkling 2 Mini on Apple CPU and Metal](inkling.md) |
| Can moving the winning class change the loss? | [Logarithm of an ordered sum](ordered-loss.md) |
| When can a parallel sum or dot preserve a serial result? | [Signed reductions with a binary32 or binary64 check](ordered-sums.md) |
| Can a parallel RMSNorm preserve a serial result? | [Ordered CPU reduction](ordered-mean.md), [LLVM transformation and measurements](ordered-llvm.md), [Apple CPU and Metal rounding gaps](inkling-rms.md) |
| When can exact greedy decoding skip work? | [Residual bounds and the limits of rounded traces](exact-head.md) |
| Can a scaled integer dot use FMA without changing any score? | [Q4 column packing, guard and forward timings](q4-columns.md) |
| Can a cache move between CPU and CUDA? | [Qwen3 transfers, batching and exact decisions](qwen.md) |
| Why does batching change output? | [llama.cpp setup](llama.md), [arithmetic order](matrix.md), [matrix measurements](tiles-results.md), [final scores](readout.md), [verifying reduction order](projection-order.md) |
| What changes with parallel execution? | [Worker scheduling](team.md), [inputs](team-data.md), [results](team-results.md) |
| Can a rejected guess affect later tokens? | [Greedy decoding](greedy.md), [inputs](greedy-data.md), [results](greedy-results.md), [retained state](retained.md) |
| Which operations make up a transformer? | [Quantized dot products](quantdot.md), [online softmax](online-softmax.md), [RMSNorm](rmsnorm.md), [LayerNorm and GroupNorm](layernorm.md), [transformer block](transformer.md) |
| What carries over to a full model? | [SmolLM2 on CPUs and GPUs](smol-4silicon.md), [sampling](sampling.md), [seeds and string distributions](sampling-paths.md), [shared prefixes](paged-attention.md) |
| What else depends on arithmetic order? | [Low precision, routing and training](frontiers.md), [deterministic training and scientific linear algebra](sci-linalg.md) |
