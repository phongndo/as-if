# Fusing a scaled integer dot without changing score words

On a single Ryzen 9950X core, a 41-token SmolLM2 prefill took about
14.4 ms with guarded columns and 19.3 ms with the existing packed
runtime. The change helped decode much less. Keeping the column layout
and **disabling** fusion gave a slightly better median on every decode
fixture. [Paired results](#complete-forward-passes) apply to one model
and three prompts.

## Arithmetic contract

For each block, let `d` be the exact dot of 32 signed integers in
[−8,7] and [−128,127]. The latter includes a byte the model's
[quantizer](../kernels/x86_64/llm_transformer.h) never emits. Write R
for nearest-even binary32 with gradual underflow. Starting at +0, the
canonical block update in [the scalar code](../kernels/x86_64/llm_quantdot.h)
is

```text
s = R(weight_scale × activation_scale)
acc = R(acc + R(s × d))
```

Keep block order and the first rounding. For each immutable packed
matrix, test once that every weight scale is representable in BF16
and has magnitude below 2. Check each supplied activation scale for
either zero sign or a positive power of two through 2¹¹², including
subnormal powers. When both tests pass, replace the second line with
`fma(s, float(d), acc)`. Otherwise use the separate multiply and add.

**Why this works.** Scaling the short significand by a power of two
and rounding to the subnormal grid leaves at most eight significant
bits. A carry can produce a power of two. Since |d| ≤ 32768, the
coefficient in the second product is at most 255 × 32768 < 2²³.
The product is a multiple of 2⁻¹⁴⁹ and its magnitude stays below 2¹²⁸.
It is already a binary32 number. Contracting this multiply and add
therefore preserves the rounded result even when cancellation is severe.

[QuantScale.guarded_fma and guarded_row](../AsIf/Optimizations/QuantScale.lean)
prove the word equality in the project's IEEE model, including zero
signs and a common chosen NaN result. The latter theorem folds the
zipped input lists. The executable additionally needs equal block counts,
a correct Q8 byte sum, valid disjoint storage, correct packing, thread
ownership of output slices and the specified floating-point environment.
Neither theorem decodes compiler output. [Four others](#the-tile-from-its-machine-code)
do, for the tile as a function of its own. The contract excludes flags,
traps and architecture-specific NaN payload selection. The model check
requires finite scores and cache words.

## How it fails

The **magnitude** test matters even at the negative endpoint.
Allowing a BF16 scale of −2 because it is less than +2 would break
CLM-047a. In the [block model](../AsIf/Optimizations/QuantScale.lean)
take activation scale 2¹¹², accumulator 2¹²⁷ and 32 products
`(−8) × (−128)`. The rounded scale is −2¹¹³ and the dot is 2¹⁵.
Rounding their product first gives −∞. Including the accumulator
before rounding gives −2¹²⁷. This challenges a weakened condition
on supplied bytes. The model quantizer does not emit −128.

[The regression](../tests/kernels/q4_limits.c) quantizes actual binary32
inputs, checks the byte sums, prefix and dot, and supplies binary16-exact
weight scales. A native control bypasses the guard to reproduce the
fault. The hexadecimal results are binary32 words.

| Prior accumulator | Weight scale | Activation scale | Dot | Separate | Forced FMA |
|---:|---:|---:|---:|---|---|
| −2 | 2047/1024 | 1 | 8196 | `467ff7fc` | `467ff7fc` |
| −2 | 2047/1024 | 1 | 8197 | `467ffffc` | `467ffffb` |
| −2 | 2047/1024 | 1 | 8198 | `468003fd` | `468003fd` |
| −32385 | 519/512 | 1 | 32385 | `43dd6200` | `43dd61c0` |
| −32512 × 2¹¹² | 130/128 | 2¹¹³ | 32512 | `7f800000` | `7f02f800` |

The first precision failure above is sharp for a binary16 significand
with adequate exponent range. 2047 × 8196 = 2²⁴ − 4. At 8197 the
odd product is a midpoint. Rounding it before adding the prefix changes
the final bit. The following even product is exact. Separately, with
weight scale 2⁻²⁴, activation scale 2⁻¹²⁶ and dot 2, the **first**
rounding returns zero. Moving the factor 2 ahead of it yields `00000001`.
The overflow row also explains why the guard needs an exponent check
even for weights with very short significands.

A sharper **arithmetic bound**, outside the current Lean theorem, follows
by writing nonzero |s| and |d| as odd coefficients times powers of two.
Their product is exact precisely when its magnitude is below 2¹²⁸ and
the product of the odd coefficients is below 2²⁴. The lower grid bound
holds because d is integral. Exactness is necessary for agreement for
*every* accumulator. For a finite rounded product, choose its negative
as the accumulator. Any nonzero discrepancy is at least one subnormal
unit. If the product rounds to infinity, adding the opposite infinity
separates the operations. These choices need not all be attainable as
prefixes in a specific model.

For arbitrary signed bytes the largest odd dot magnitude is
31 × 1024 + 7 × 127 = 32633. At least one term must be odd and this
bound is attained with 31 pairs (−8,−128) and one (−7,−127).
For the actual [−127,127] clamp the corresponding value is 32385.
Even dots have odd part at most 16384. With overflow excluded, the
largest universally safe odd coefficient for s is consequently 513
or 517 respectively. The current sufficient check is cheaper and
qualifies everywhere on the observed prompt.

## Data layout

In [the column kernel](../kernels/x86_64/q4_columns.h), a row lane
holds four consecutive packed bytes. Masking extracts the low and
high groups. A broadcast of four signed activation bytes updates 16
independent row dots with `vpdpbusd`. Eight dot instructions plus the
bias `−8 × sum_q` cover one 32-element block for all 16 rows. The
order of integer partial sums can change without overflow. The
floating-point accumulator follows increasing block index.

This removes a horizontal rearrangement of partial sums. It leaves
the 320-byte packed block payload unchanged. The new kernel handles
tiles of up to eight tokens and uses extra integer chains for one or
two tokens. The [old layout](../kernels/x86_64/llm_quantgemm.h) uses
tiles through 16. Changing layout also changes the loop schedule.
Neither the model timings nor the assembly counts isolate a pure
shuffle cost.

The optimization combines established techniques.
[Highly Optimized Kernels and Fine-Grained Codebooks for LLM Inference
on Arm CPUs](https://arxiv.org/pdf/2501.00032#page=13) studies Q4_0
interleaving across channels, including four-byte groups.
[Efficient LLM Inference on CPUs](https://arxiv.org/pdf/2311.00502#page=3)
describes groupwise quantization and VNNI kernels. The contribution
tested here is an integration for this ordered score recurrence,
including a sufficient contraction guard, a formal model and
complete word comparisons. Priority for the arithmetic specialization
is unresolved.

### The tile from its machine code

Four theorems start from the bytes of `asif_q4_columns_tile` for x86-64, for one and for eight tokens,
each with a fused and with a separate product and sum:
[`tile1_fused` and `tile1_separate`](../AsIf/X86/QuantColumns/Tile1.lean),
[`tile8_fused` and `tile8_separate`](../AsIf/X86/QuantColumns/Run8.lean). They hold for any number of
blocks. The function returns to its caller, writes the 16 output words of each token, and changes no
other memory. The tiles for eight tokens also use the 8 bytes below the stack pointer. Each output word
is `q4q8DotRow`, the recurrence above, of its row and its vector.

The bytes are the shipped C as [a function of its own](machine-code.md#quantized-weights). The timed
binary has other copies of the tile, inside of `asif_q4_columns_range`, and no theorem is about them.
There is no version for Arm. The machine is the [AVX-512 model](x86-isa.md), which rounds to nearest
and keeps subnormal numbers.

The caller has to meet these conditions, and the theorems state them:

- The panel begins at a multiple of 64. Panel, vectors and output lie in readable or writable memory
  and do not reach over the end of the address space.
- The output does not overlap the return address. For eight tokens the distance between two outputs
  is at least 16 words, and the panel, the vectors and the constant do not overlap the 8 bytes below the
  stack pointer.
- The constant that the code loads has 16 bytes `0x0f`.
- Each activation block stores the sum of its 32 numbers. `asif_e8m0_quantize_q8` makes this sum. That
  function is not proved, and neither is the packing of the weights. Both are only tested.
- For the fused tile, the scales pass the two checks above. [`weights_ok` and
  `scales_ok`](machine-code.md#quantized-weights) prove what these checks do, as functions of their own.
  The copies in the timed binary are not covered there either.

For the fused tile the output words are equal to the model's. For the separate tile a word can be
another NaN than the model's. That needs a scale that is a NaN or an infinity, or a product or a sum
that overflows.

## Complete forward passes

The [protocol](../benchmarks/columns-plan.md) fixes one CPU thread,
three 41-token inputs, 30 randomized paired blocks per input in each
of two link orders, and separate prefill and decode clocks. The inputs
are a fixed tokenized prompt, a synthetic token stream and a repeated
token. The decode clock covers eight successive steps from the same
41-position cache. The comparison includes attention, allocation of
scratch buffers, projections, the updated cache, every output score and
greedy decisions. Initial cache restoration, model loading and packing
are outside the clock. Each arm retains 84,049,920 raw and 84,049,920
packed projection bytes excluding metadata, activations and scratch.

Accepted records at `3e281acd690704e46a3a1a8c5c63aa9d09bd4ae9` use
Clang 23.1.5, CPU 14 on z, the same timed images as the two
[excluded sessions](../benchmarks/columns-plan.md#repetition-with-independent-sessions-per-link-order)
and separate processes per link order. Each ratio is baseline time
divided by candidate time. Ranges span six paired medians. Outer
limits are the smallest low and largest high of the six 95% block
bootstrap intervals. They are descriptive, with no pooling or
simultaneous coverage claim. Losses count individual pairs.

| Work | Baseline / candidate | Ratios | Outer limits | Losses / 180 |
|---|---|---:|---:|---:|
| Prefill | rows / guarded | 1.339–1.343 | 1.317–1.346 | 0 |
| Prefill | rows / separate | 1.294–1.305 | 1.289–1.308 | 0 |
| Prefill | separate / guarded | 1.024–1.036 | 1.023–1.039 | 0 |
| Decode | rows / guarded | 1.005–1.017 | 1.000–1.064 | 50 |
| Decode | rows / separate | 1.013–1.020 | 0.946–1.115 | 48 |
| Decode | separate / guarded | 0.992–0.998 | 0.984–1.010 | 113 |

Decode medians for the primary comparison were 1.586–1.595 ms/token
versus 1.567–1.580. This is a weak case for deployment on decode.
The stronger result is prefill, where each weight load serves more
tokens. The experiment compares implementations of the same model
runtime. It gives no relative ranking against llama.cpp, larger
models, GPUs or other quantizers.

## What was checked

* [Instrumented inference](../tests/inference/column_counts.h) counted
  all 14,598,144 vector updates on the pinned 41-token, 24-choice
  workload in both serial and single-batch prefill. In layout 2 every
  update took the fused path. Layout 1 used separate operations.
  Non-instrumented runs with three and four threads also matched the
  pinned 1,928,472 words. This workload is longer than the timed one.
* In the three compiled `asif_q4_packed_gemm_range` functions the
  disassembly contained 0, 0 and 16 packed `vfmadd*ps` sites. Static
  sites include several tile shapes. The two linked timers each call
  one forward function between two clock reads.
* The [reference reconstruction](../tests/inference/columns_reference.py)
  checks different chunking, strides and threads and replays the last
  choice as a teacher-forced prompt. It shares model arithmetic with
  the baseline. This tests equivalence to that driver and cannot
  establish model quality or correctness of a shared operation.
* The [offline reader](../benchmarks/columns_evidence.py) checks both
  [primary](../benchmarks/evidence/columns-main.tar.gz) and
  [reverse](../benchmarks/evidence/columns-reverse.tar.gz) records,
  schedule, fixture and source pins, raw comparisons, host limits and
  summary arithmetic. A historical record does not verify changed
  source or prove that a particular binary ran. Use the
  [run guide](running.md#q4-column-projections) for new tests.
