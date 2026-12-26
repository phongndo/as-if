# Research guide

Start with [what information determines the answer](methodology.md).
An optimization changes how much a program computes or retains. The
contract says which changes the caller can detect.

| Question | Study | How to challenge the claim |
| --- | --- | --- |
| Can a few probes certify a hidden table? | [Payne–Hanek reduction](reduction-windows.md) | Change two bits that are individually invisible, then try an earlier exponent |
| How many inputs still need a correction? | [Counting widened norms](norm-cells.md) | Construct three inputs with the same sum and root, then count every ambiguous group |
| Can an approximate reference hide an error? | [Exact rounding boundaries](algebraic-midpoints.md) | Make two precision settings share an approximation. Then change an answer at a tie |
| Which source edits can tests distinguish? | [Minimum guard tests](guard-tests.md) and [the binary32 experiment](shift-guards.md) | Return one pass bit for the entire input and compare which edits become indistinguishable |
| What must a producer retain? | [BF16 side information](bfone-message.md) | Merge two messages and demand the right word for both inputs |
| What can the GPU word tell us? | [Exact NaN reconstruction](nan-messages.md) | Require the same encoder for sine and logarithm, then try positive infinity |
| What if only a few words are NaNs? | [One message for a packet](nan-packets.md) | Remove one of the two zero-payload tags and compare the host answers |
| What if public fields must be written early? | [Output deadlines](public-fields.md) | Keep the alphabet sizes and change when the first field is due |
| Can a cheap conversion tell us what to reread? | [Masked BF16 repair](bf16-masked.md) | Preserve the output and move the single ambiguous word to another group |
| Can a filter change its buffering? | [Observable read order](line-visibility.md) | Use two distinct views of one file with a one-row shift |
| When should we decide what to test? | [Adaptive boundary queries](line-queries.md) | Make the extra information available only after choosing the tests |
| Does a proved loop help its caller? | [Linked uniform filter](ndimage-linked.md) | Keep the helper bytes and change which calls reach them |
| What must a buffered filter retain and preserve? | [Filter storage and write order](line-storage.md) | Repeat one destination page across two rows and widen the vertical scatter strip by one word |
| When is a fallback necessary? | [Deciding a predicate on a serial mean](observed-mean.md) | Find an interval whose endpoints agree but whose interior disagrees |
| Which uses must agree? | [Choice sharing](choice-sharing.md) | Change one dynamic choice and try to produce a bit the original loop could never return |
| When does the peak suffice? | [Argmax after softmax](softmax-index.md) | Hold the maximum logit and its first position fixed, then change the first maximum of the probabilities |
| Which exact values must be read? | [Index search](index-search.md) | Change two scores together or force an extra probe |
| What if rows have different costs? | [Weighted index search](weighted-index.md) | Charge the most expensive price for a needless probe |
| What if the price is revealed after payment? | [Price feedback](price-feedback.md) | Insert another price between two menu entries and test the stopping rule |
| What if we know a distribution? | [Expected query cost](index-distributions.md) | Keep the intervals and correlate the replies |
| Which model assumptions survive on a device? | [Metal softmax](softmax-metal.md) | Move a boundary by one binary32 step and check every tied lane |
| Does the contract reach a real machine? | [BF16 conversion](bf16.md) | Test a subnormal and inspect which function ran |

The [worked reviews](research.md) connect the method to compiled
libraries, ordered sums and application measurements.
The proposed changes for [LLVM](upstream/ordered-reduction.md),
[SciPy](upstream/ndimage-lines.md) and [llama.cpp](upstream/gguf-iq.md)
include the remaining tests for each recipient.

## Using this directory

| Page | Contents |
|---|---|
| [Coverage by claim](claim-coverage.md) | What the proof covers, what ran, what was timed and how to challenge it |
| [Claim register](claim-register.md) | Statements, limits, replay commands, negative results and prior work |
| [Counterexamples](review.md) | Small inputs and weak tests that refuted earlier claims |
| [Verification scope](../VERIFICATION.md) | What a proof, a sweep and a hardware run each establish |
| [Run the checks](running.md) | Commands by topic |
| [Work on proofs with lean-beam](lean-beam.md) | Live goals and trial tactics from a warm Lean server, here or on another host |
| [Verification tiers](verification-tiers.md) | What a passing check proves, with reproduced false positives |
| [Optimization portfolio](optimization-portfolio.md) | Candidate optimizations ranked by likely reach |
| [Benchmark protocol](../benchmarks/README.md) | How timings are planned, recorded and replayed |
| [Repeated timings](retime.md) | Which x86 ratios held in a second session |
| [Roadmap](../ROADMAP.md) | Open problems and next steps |

## Rounding narrow formats

| Study | Question |
|---|---|
| [BF16 conversion](bf16.md) | How is binary32 rounded to BF16 when the hardware instruction flushes subnormals? |
| [Half and BF16 FMA](odd.md) | How does rounding to odd avoid a second rounding? |
| [One-FMA BF16](bfone.md) | When does one binary32 FMA need a correction, and how often? |
| [One-FMA measurements](bfone-results.md) | Is one FMA faster than two? |

## Comparisons without the operation

| Study | Question |
|---|---|
| [Square roots](root.md) | How to decide `√x < y` without the root |
| [Chains](chains.md) | How to pull a comparison through several rounded steps |
| [Quotients](divide.md), [measurements](quotient-results.md) | How to decide `x/y > c` without dividing |
| [Root and quotient folds on other CPUs](folds-hosts.md) | Whether both folds are still faster away from Zen 5 |
| [Differences](difference.md) | How to fuse a subtraction and a division in a comparison |
| [Audio levels](rms.md) | Root and division removed from a silence test |
| [Distances](hypot.md), [widening audit](hypot-audit.md), [midpoint census](norm-cells.md), [measurements](hypot-results.md) | Radius tests and rounded norms |
| [Object detection](nms.md), [measurements](nms-results.md) | Exact non-maximum suppression, and why the detector does not get faster |
| [Cube roots](cbrt.md) | Comparisons and values of `cbrt` |
| [Exponentials and logarithms](explog.md) | Preimages of monotone functions |
| [Activation gates](actgate.md) | Comparisons of sigmoid, tanh, erf and SiLU with a constant |
| [Undefined values](refinement.md) | When splitting a frozen operand preserves the result, and which errors a check for poison misses |
| [LLVM pass audit](compiler-audit.md) | Where the passes or LLVM's lowering went wrong |
| [LLVM `freeze` report](upstream/llvm-bf16-freeze.md) | Why LLVM changes a frozen BF16 value, as a draft issue |
| [LLVM `fnmadd` report](upstream/llvm-aarch64-fnmadd.md) | Why `-fma(a, b, c)` loses the sign of a zero on AArch64. LLVM has an issue for it |
| [LLVM `selp` report](upstream/llvm-nvptx-selp-param.md) | Why `c ? p : q` of two parameters reads PTX parameters through a `.local` address, as a draft issue |
| [Image quantization](evidence.md) | The earlier divisor-257 workload |

## Roots, reciprocals and elementary functions

| Study | Question |
|---|---|
| [Staged inverse root](staged-root.md) | How to keep both roundings in `1/√x` without a division |
| [Direct inverse root](direct-root.md) | How to round `1/√x` once |
| [Staged against direct](rsqrt-cr.md) | How often the two differ |
| [Raw scalar words](scalar-words.md) | Compare an oracle object, a diagnostic build and the loaded x86 image |
| [Math functions](math-core-cr.md) | The 100 binary32 functions and their devices |
| [Typed cube root](checked-cbrt.md) | Which source operations are valid even when the erased words agree |
| [When one test per site is optimal](guard-access.md) | Compare two lower bounds with every decision tree, even when extra questions are allowed |
| [Cost of a test limit](guard-mean.md) | Minimize the mean number of questions while promising a worst-case limit |
| [Six algebraic functions](algebraic-midpoints.md) | Decide candidate words by integer comparisons at both neighboring cuts |
| [Shift policies](shift-guards.md) | Choose a minimum set of input words to recover every signed-shift verdict |
| [Math proofs](math-core-lean.md) | What Lean proves about those functions, and how |
| [Beyond 2³² inputs](math64-lean.md) | Which functions of two arguments or of a binary64 argument are proved correctly rounded |
| [Math audit](math-audit.md) | Whether those functions are correctly rounded |
| [Tail bounds](math-tails.md) | Rounding seven special functions far from zero |
| [Two exp2 inputs](exp2-rounding.md) | How a binary64 reference hid two errors |
| [Normal CDF](gaussian-rounding.md) | Certificates from rational approximations |
| [Vector exponential](vector-exp.md) | Matching glibc's scalar `expf` in a vector |
| [Vector tanh, softplus, cbrt, erf, gelu](vmath.md) | Agreement with the scalar references in the tested vector lanes |
| [Small-angle sinπ](tiny-sinpi.md) | How far one multiplication is enough |

## Error-free pairs

| Study | Question |
|---|---|
| [Addition errors](addition-errors.md) | When TwoSum loses a finite error |
| [Product errors](product-errors.md) | When the error of a product underflows |
| [Scaled pairs](pair-scaling.md) | How to round a scaled pair once |

## Ordered sums and normalization

| Study | Question |
|---|---|
| [Ordered mean](ordered-mean.md) | When can a parallel RMSNorm sum replace a serial one? |
| [LLVM pass](ordered-llvm.md) | The same idea as a compiler transformation |
| [Sums of integers](exact-reduce.md) | When is a floating-point sum exact, so that its order is free? |
| [Linear recurrences](lin-rec.md) | When can a loop whose every step needs the last one run a block at a time? |
| [Rows side by side](row-nest.md) | How can a compiler speed up strict sums in a loop nest without changing a bit? |
| [Vector `fmod`](fmod.md) | When does one division give the exact remainder, so that no library call is needed? |
| [Running sums over rows](accumulate.md) | How can NumPy's `cumsum` along the first axis read memory in order and keep every bit, apart from which of two NaNs survives? |
| [Stable argsort in NumPy](stable-argsort.md) | A stable order is unique. So how fast can another algorithm find it, and what does that do for pandas, SciPy and scikit-learn? |
| [Exact `mean` and `stdev`](exact-moments.md) | How can Python's exact statistics add numbers without fractions? |
| [Correlation in pandas](pandas-corr.md) | Can `DataFrame.corr` share work between pairs of columns and return the same bits? |
| [Blocks of rows in LightGBM](lightgbm-predict.md) | Why sampled agreement missed a signed counter overflow and the patch failed confirmation |
| [Dates that are not ISO in pandas](pandas-dates.md) | Can `to_datetime(format=...)` read such strings without a regular expression and return the same results? |
| [Dates as text in pandas](pandas-strftime.md) | Can `dt.strftime` with names of months and days format each day once and return the same texts? |
| [Ranking metrics in scikit-learn](sklearn-ranking.md) | Can the ranking metrics work on blocks of rows and return the same bits? |
| [Windows in each group in pandas](pandas-windows.md) | Can `groupby(...).rolling` find the bounds of all groups at once and return the same results? |
| [Windows along one axis](rank-lines.md) | Can SciPy's median filter use its own 1-D filter for the rows and columns of an image? |
| [Lines side by side in SciPy](ndimage-lines.md) | Can the 1-D filters of `scipy.ndimage` take 16 lines at a time and return the same bits on x86-64, apart from which of two NaNs survives? |
| [Images packed into bits in SciPy](morphology-bits.md) | How much faster are the binary functions of `scipy.ndimage`, such as erosion and filling holes, on 64 elements at a time, with the same bytes as the result? |
| [Output pixels side by side in SciPy](ndimage-zoom.md) | Can `zoom`, `rotate` and `map_coordinates` of `scipy.ndimage` compute several output pixels at a time and return the same bits? |
| [Boolean distances in SciPy](boolean-distances.md) | Which value and error outcomes agree, and why small tables defeated the performance claim |
| [Distances in R](r-dist.md) | Can R's `dist` take many pairs at a time and return the same bits? |
| [Vector distances](array-tile.md) | Can strict sums run side by side, so that a vector search is faster with equal results? |
| [PyTorch's random fills](torch-rng.md) | Can a serial random stream be drawn in vectors, number for number? |
| [Signed sums](ordered-sums.md) | Bounds when terms cancel |
| [Ordered loss](ordered-loss.md) | How the position of the target class changes a loss |
| [RMSNorm](rmsnorm.md), [LayerNorm](layernorm.md) | Normalization with a fixed order |
| [CPU and Metal RMSNorm](inkling-rms.md) | Which single change could explain a mismatch |

## Quantized dots and byte operations

| Study | Question |
|---|---|
| [Q4 by Q8 dots](quantdot.md) | Integer block dots and their bounds |
| [Q4 columns](q4-columns.md) | When a scaled block update may use an FMA |
| [NVFP4 dots](inkling-dot.md) | Faster kernels that keep one library's order |
| [Byte lookup](byte-lookup.md) | When a shuffle needs no mask |
| [Low precision, routing and training sums](frontiers.md) | Order-independent rules on synthetic inputs |

## Reproducible inference

| Study | Question |
|---|---|
| [llama.cpp setup](llama.md) | The pinned build and models |
| [The same logits in every batch](llama-batch.md) | Can llama.cpp give the same words whatever else is in the batch, and what does that cost? |
| [The same quantized file, sooner](gguf-quant.md) | Can `llama-quantize` search the scales of several groups at once and write the same file? |
| [Batched arithmetic](matrix.md), [tile measurements](tiles-results.md) | Why a batch changes the next token |
| [Workers](team.md), [results](team-results.md), [inputs](team-data.md) | The same scores for one to eight workers |
| [Readout selection](readout.md) | How asking for more rows changes a token |
| [Retained state](retained.md) | How the cache changes a later token |
| [Greedy verification](greedy.md), [results](greedy-results.md), [inputs](greedy-data.md) | Checking drafts without changing the result |
| [Qwen3](qwen.md) | Batching, splits and cache transfer on larger models |
| [Exact head](exact-head.md) | Which vocabulary rows an exact decision can skip |
| [Reduction order](projection-order.md) | Which summation order explains GPU scores |
| [Inkling 2 Mini](inkling.md) | Which cached values carry a changed decision |
| [Sampling](sampling.md), [sampling paths](sampling-paths.md) | What sharing a seed does and does not fix |
| [Online softmax](online-softmax.md), [where it breaks](attention-boundary.md) | Rescaling by powers of two |
| [Paged attention](paged-attention.md) | Shared prefixes and page selection |
| [Transformer layer](transformer.md) | The composed layer and what Lean covers |
| [SmolLM2 on several backends](smol-4silicon.md) | One prompt, compared word for word |
| [Inference audit](inference-audit.md) | Failures found in the inference tests |

## Training and scientific kernels

| Study | Question |
|---|---|
| [Training audit](training-audit.md) | What the training digests measure |
| [Scientific kernels](sci-linalg.md) | FFT, Cholesky and matrix products with a fixed order |
| [JAX arithmetic](jax-audit.md) | Which operations survive XLA lowering |
| [Sorts on XLA's GPU backend](xla-sorts.md) | Which sorts can take the radix path and return the same words? |
| [Sorts in cuDF](cudf-sorts.md) | Can several keys, floats and nulls take the radix sort with one word for each key? The same for medians failed. |

## Machine code and hardware

| Study | Question |
|---|---|
| [x86 proofs](x86.md), [instruction model](x86-isa.md) | From assembled bytes to a rounding theorem |
| [Machine code of the math functions](machine-code.md) | Which compiled functions are proved from their bytes, and what is assumed? |
| Decoders for compiled scalar code: [x86-64](x86-micro.md), [A64](arm-micro.md) | Which instructions of a compiled library have a model, and how was it compared with CPUs? |
| [GPU shader](gpu.md) | The same for SPIR-V and one RADV binary |
| [Arm, RISC-V and others](multi-arch.md) | Which targets are modeled and run |
| [Cross-CPU audit](cross-audit.md) | Where equivalence between CPUs stops |
| [Vector lengths](vector-policy.md) | Which replies distinguish the configured rules and which tests a legal alternative can fool |
| [Apple Silicon](apple-silicon.md) | NEON and Metal drivers |
| [Accelerators](accelerators.md) | CUDA and TPU runs and their limits |
| [Math functions on NVIDIA GPUs](ptx.md) | What did a GPU compute from the tracked PTX, and on which inputs? |
| [StableHLO texts of the math functions](hlo.md) | What is lowered for a TPU, in which subset, and what ran there? |
| [Theorems about the StableHLO texts](tpu-text.md) | What do the texts compute, and what does a flag mean? |
