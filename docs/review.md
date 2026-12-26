# Reproduced counterexamples

[Claim register](claim-register.md) · [Research guide](README.md) · [What a passing check establishes](verification-tiers.md)

These examples test a natural shortcut or the detector used to justify
it. The original arithmetic review covered revision `75a79f76`. The
[review starting at `08753d34`](claim-register.md) added tests of the cube, cancellation,
indistinguishable norms and agreement between related references. The [coverage index](claim-coverage.md)
gives a separate challenge for each current claim. Words are hexadecimal
encodings.

## A caller can observe a failure

Run `python3 -BO tests/observations/sharing.py`. Its
[call tests](../tests/observations/sharing.py) compare every pair of
relations on one-bit inputs with one-bit source returns and an optional
target failure. A pooled check accepts negation in place of identity.
Discarding failures accepts a call that can abort instead of returning.
An empty set of executions satisfies inclusion vacuously. The
[method](methodology.md) gives the additional obligations and an
example where the machine contract allows aborts.

## What an all-pass report conceals

The [cube-root example](checked-cbrt.md) preserves every word of
a total model while violating a source guard. Even reporting guard
failures can hide distinctions. Take the [shift study](shift-guards.md)
with every signed check enabled. Waive just the normalization check
at site 101. On input `4c000000` the `j0f` verdict changes while the
conjunction of all verdicts stays false. In fact **no word** distinguishes
these two policies through that weaker interface.

There is a separate problem with a vector of zero-initialized failure
bits. Skipping a passing call leaves its bit unchanged. The
[live test](../tests/oracle/shift_cases.py) drops a `logf` call and
requires the [entry cursor](../tests/oracle/shift_cases.c) to reject it.

## What a correct winner can hide

| Tempting conclusion | How to disprove it | Check |
| --- | --- | --- |
| The two largest logits and the peak probability determine the winning index | Change only a third, losing logit. One rounded sum changes by one step, and division introduces a tie | [Three-class example](softmax-index.md) |
| A peak of exactly +1 makes it safe to omit normalization | Use its predecessor and a third value eight words below one. The spacing below −1 is different | [Peak boundaries](../tests/observations/softmax_guard.py) |
| Keeping a single candidate position suffices with a known subtotal | Continue a prefix with either of two common suffixes. One asks for the first wide hit and one the first narrow hit | [Prefix lower bound](../AsIf/Optimizations/SoftmaxLower.lean) |
| A matching winning token and cache validate a table of logits | Substitute a gate-only calculation for the all-batched calculation. The output IDs and caches agree but several reported score words change | [Readout records](../tests/inference/softmax_records.py) |
| A correct answer establishes that the assumed score intervals were valid | Fit intervals on unedited final scores and apply them to the edited rows. Check the whole vector for containment | [Archived score checks](../tests/inference/head_query_records.py) |

## Arithmetic

Run `python3 -BO tests/observations/counterexamples.py` from the repository
root. The [standalone replay](../tests/observations/counterexamples.py)
derives both columns from exact rationals and checks the printed inputs
and outputs. It rounds a square root by squaring the midpoint. The
arithmetic uses gradual underflow and nearest-even rounding except for
the [upward FMA in the reciprocal iteration](staged-root.md). This checks
each proposed shortcut independently of the C and Lean implementations.

| False statement | Input | Competing calculation | Reference |
|---|---|---|---|
| Rounding twice equals rounding once in a BF16 FMA ([study](odd.md)) | `3fc0 × 3f83 + 1780` | `3fc4` | `3fc5` |
| Two binary32 multiplies always give correctly rounded `powf(x, 3)` ([study](math64-lean.md)) | `x = 3f80049f` | `3f800ddd` | `3f800dde` |
| A binary64 multiply followed by an add always gives the result of `fma` ([study](math64-lean.md)) | (1 + 2⁻⁵²) × (1 − 2⁻⁵²) − 1 | `0000000000000000` | `b970000000000000` |
| `RN(√x) < y` equals `x < RN(y²)` ([study](root.md)) | `x = 40100001`, `y = 3fc00001` | true | false |
| `RN(1/RN(√x))` equals `RN(1/√x)` ([study](rsqrt-cr.md)) | `x = 3f800001` | `3f800000` | `3f7fffff` |
| Widening the squares to binary64 gives the rounded norm ([study](hypot-audit.md)) | `4b100bfd`, `454007fe` | `4b100bfe` | `4b100bfd` |
| The wider sum and root determine which neighbor wins ([three-way collision](norm-cells.md#three-inputs-with-the-same-intermediates)) | (`3f80010f`, `39b505b3`) and (`3f7fd774`, `3d13c842`) | Both cast to `3f800110` | `3f80010f` and `3f800110` |
| Comparing the same formula at two precisions reveals its error ([study](algebraic-midpoints.md)) | `softsignf 80008021` | zero | nonzero |
| A reciprocal seed error of exactly `4097u − 4098u²` is small enough ([study](staged-root.md)) | denominator `3fffffff`, seed `3f000801` | `3f000000` | `3f000001` |
| Two binary32 words hold every product error ([study](product-errors.md)) | `00000001 × 3f000000` | product 0, error 0 | 2⁻¹⁵⁰ |
| A Q4 block update may always use an FMA ([study](q4-columns.md)) | prefix −2, scale 2047/1024, dot 8197 | `467ffffb` | `467ffffc` |
| A rounded rescale distributes over a rounded sum ([study](online-softmax.md)) | `3f400000 × (3f800000 + 3f800001)` | `3fc00001` | `3fc00000` |
| The order of a widened sum of squares does not change the narrowed mean ([study](ordered-mean.md)) | `3f800000`, `3a5b6186`, `323504f4`, first term moved last | `3eaaaab2` | `3eaaaab3` |
| `E[x²] − E[x]²` is a safe variance ([study](layernorm.md)) | 4096 and 4097 | 0 | 1/4 |
| Two libraries that agree on every quantized byte agree on the dot ([study](inkling-dot.md)) | products 341376, 2⁻¹⁰ and −341376 in lanes 0, 16 and 32 | Arm order `00000000` | x86 order `3a800000` |
| Finite binary32 pixels keep the rolling mean in finite binary32 range ([study](ndimage-lines.md)) | size 5, reflect, 11q, 27q, M, M, M | `47efffffe0000002` | `47efffffe0000000` |

In the last row, q = 2⁷² and M is the largest finite binary32 number.
Reflection makes the last exact window five copies of M. The rolling
algorithm rounds the incoming-minus-outgoing difference and the update
separately in binary64. Its last quotient exceeds M by two binary64
steps. Both entries in that row are **before** conversion to binary32.
Preserving the rolling order and proving a bound on its result are
different obligations.

For `powf`, the exact cube lies above the midpoint between the two words.
Rounding the square first moves the final product below it. For `fma`,
the exact product is 1 − 2⁻¹⁰⁴. Rounding it to 1 before adding −1 gives
+0. Fusing the operations preserves the exact difference −2⁻¹⁰⁴.

In the root comparison the competing calculation squares the threshold.
The inverse-root row takes a single rounding of the real reciprocal root
as its reference. Code whose contract requires the staged result must
preserve the other column. In the quantized dot example the contract must
say whether to follow the Arm order or the x86 order.

The next two studies test an error bound and count how often a shortcut fails.

- An endpoint test for a parallel sum can accept a wrong answer when the
  radius is rounded first and the result overflows
  ([study](ordered-sums.md)). The binary64 values are the total
  `4b37400000000018`, the magnitude sum `4e28000000000018` and the factor
  `31 × 2⁻⁵²`.
- The recount of staged against direct inverse roots over all positive finite
  binary32 inputs found 556,013,448 differences, as the
  [study](rsqrt-cr.md) reports.

## Compilers and hardware

| False statement | Counterexample | Study |
|---|---|---|
| A clean regression and a clean generated sample rule out a coefficient error | Changing one `atanhf` coefficient leaves both reports clean. Four complete packets expose all four wrong words | [AVX-512 and NEON controls](math-audit.md#four-errors-missed-by-two-test-suites) |
| Matching bytes identify the intended entry point | AXPBY and top-two expert merge have identical bodies on two targets. Substituting the other theorem fails the symbol audit | [Object proofs](multi-arch.md#from-an-elf-symbol-to-an-execution-theorem) |
| Checking every reported lane proves the returned length | Report one after computing the masks. The old driver passes on all six modes | [Four missed changes](multi-arch.md#four-changes-the-old-driver-missed) |
| Two length requests identify any legal rule | At capacity 16 change just request 30 from 16 to 15. The shorter strategy sees the same answers | [Vector lengths](vector-policy.md) |
| The right theorem names and a successful kernel replay establish the intended result | Replace `S(x,y,z)` by `S(x,y,x)`. The equation at `z = x` is unchanged. The independent audit rejects the changed source | [Five altered statements](refinement.md#follow-one-ir-module-through-both-checks) |
| A second freeze that passes a poison check preserves the comparison | Split the input of `sqrt(x) ≤ −1` between the residual and the validity test. The result can be true | [Frozen comparisons](refinement.md#when-a-second-freeze-changes-the-result) |
| Every sign and order proves SIMD lane independence | Broadcast lane zero of a packet containing the same magnitudes. All answers agree. Rotate eight distinct answers to expose the error | [Mixed norm packets](norm-cells.md#what-the-binaries-returned) |
| Comparing every emitted row proves all search work ran | At precision ten omit the last interval. Its only candidate misses. The emitted rows stay identical and the count of checked lanes changes | [Two searches](norm-cells.md#two-enumerations) |
| A permutation check on the input counter proves the argument reached the call unchanged | Substitute `+0` for `−0` before all three `exp2f` calls. The output words, interval sums and input counters agree | [Argument check](scalar-words.md#a-correct-answer-to-the-wrong-question) |
| Independently invisible bit edits can all be applied at once | In the low end of the trig view flip bits 13 and 14, separately and together. Only the joint edit changes the reply at `7f5a7ba1` | [Reduction windows](reduction-windows.md#separate-edits-do-not-compose) |
| A proof about modular exponent arithmetic covers the scalar C expression | At `cbrtf(0.5f)` the old code shifts −1 left before converting to unsigned. The compiled result can still agree with the proof | [Shift detector](math-core-cr.md#the-cube-root-shift) |
| Equal result words satisfy the quiet-NaN contract | Flip bit zero of `eluf(+∞)` on the scalar path and read it back twice. Both copies of `7f800001` are signaling | [Scalar and vector controls](../tests/oracle/ports_run.py) |
| A word comparison plus a normalized checksum identifies the host's NaN sign | Flip the sign of every path's quiet result at one negative finite `logf` input. The independent predictions reject the shared fault | [Apple controls](nan-messages.md#m5-pro) |
| A zero-filled buffer always catches an omitted write | At `sinf(+0)` the unwritten input and result are both correct. Change the initial contents and omit the launch | [T4 controls](nan-messages.md#tesla-t4-and-its-x86-host) |
| Checking the largest class at the ends excludes a cheaper allocation inside | With five tags and two labels the class attaining the maximum changes. The interior costs less than either endpoint | [Interval witnesses](nan-packets.md#checking-an-optimum-without-trusting-the-search) |
| Counting all records settles the final message size | Three input values must fit behind two first labels, before the next input arrives | [Output deadlines](public-fields.md) |
| The cheapest message for `logf` still works if a caller can choose `sinf` | The T4 batch byte and device answer coincide at `7f800000` and `7fc00000`. The paired host returns opposite signs | [Raw words](nan-messages.md#cuda) |
| A function named `sechf` computes sech | An internal `sechf` that returns 2 changed the program's result | [Compiler audit](compiler-audit.md) |
| Valid IR for a BF16 comparison gives the right answer after lowering | `sqrt(x) > 2⁻⁶⁵` for `x = 0009` loaded from memory | [Compiler audit](compiler-audit.md) |
| A proved x86 leaf returns the proved word in any rounding mode | `3f800001` with MXCSR `5f80` | [x86 model](x86-isa.md) |
| A direct binary64 reference settles a binary32 rounding | `exp2f` at `3b429d37` and `bcf3a937` | [exp2](exp2-rounding.md) |
| A correctly rounded binary64 inverse settles it | `erfcinvf` at `34247c90` | [Math audit](math-audit.md) |
| Finite operands make compensated dots agree across CPUs | `7f7fffff × 40000000` gives NaNs of different sign | [Cross-CPU audit](cross-audit.md) |

## Can a failed launch report a perfect sweep?

It could. The original sweep drivers ignored the return values of
`pthread_create` and `pthread_join`. Their error counters started at zero.
With every launch forced to fail, the scalar driver at `75a79f76` reported
zero errors over 4,294,967,296 inputs for each function and exited with zero.
The LLVM native drivers, the vector sweeps and the Metal hosts used the same
pattern.

This removes the inference from exit status to coverage. It is not evidence
that any particular earlier run lost a worker.

The [shared helpers](../tests/sweep_threads.h) now stop on a failed launch, a
failed join or a cancelled worker. `make oracle-thread-errors` injects both
failures on Linux and requires a nonzero exit without a completed total.

### Successful status with no work

Checking return values is not enough. A [synthetic backend](../tests/llvm/adversarial/skip_workers.c)
that reports success for each launch and join, but never calls the worker,
passed all 31 LLVM native drivers at `393c50f5`. Each printed zero
differences, because the denominator was a literal.

The helper now has each worker write a completion mark after it returns, and
the joining thread checks it. With the same backend all 31 drivers exit with
1 at the first join. [Thread controls](../tests/oracle/thread_control.c)
cover mismatched, reused and forged marks.

A completed worker still says nothing about which inputs it visited, or about
the accuracy of the reference.

## A skipped block can look like a correct comparison

The earlier [second reference](math-audit.md#a-second-reference-for-the-other-64-functions)
credited a whole block after calling its comparison function. It printed
the requested number of samples. This made two independent counting
errors possible. The following checks use the C++ source and Python
reader at `e5ebfe5bd911237dba3db7bddd304fd896ada5d0`.

Build `make build/oracle-second`. Run `build/oracle-second sweep 1 sigmoidf 3f800000 1`.
This flips the low result bit at 1.0. The original comparison reports
`got=3f3b26a9 want=3f3b26a8` and exits with a failure. A mask of zero
in the last argument gives the clean control. In a scratch copy, change
just these two statements in `tests/oracle/second.cpp` and rebuild.

```diff
-    block({sweep.f, got, base, &n}, base, Bits);
+    if (!sweep.plant) block({sweep.f, got, base, &n}, base, Bits);
-    for (uint32_t i = id % 64; i < study.count; i += 64)
+    for (uint32_t i = study.count; i < study.count; i += 64)
```

The planted run now reports `inputs=65536 wrong=0` with no comparison.
`build/oracle-second check 20000 1` still prints 64 rows. The first
shows `samples=20000` and zero errors although the sample loop never
ran. The old reader also accepted a duplicate field `wrong=1 wrong=0`.
These are failures of the detector. The experiment does not show that
a block was omitted in an earlier archived run.

The [current driver](../tests/oracle/second.cpp) checks candidate
arguments, completed comparisons, block ownership and sampling
independently. Reproduce the two rejection paths with
`build/oracle-second fault omit` and `build/oracle-second fault sample`.
Each must exit with status 1 and the [specific diagnostic](../tests/oracle/second_run.py).
`make oracle-second` runs those controls with the genuine bad result
tests. The [reader tests](../tests/oracle/test_second_record.py)
include duplicate fields and impossible counts whose total still agrees.

## An incomplete worker pool

If one of seven worker launches failed, the model runtime returned a pool
that waited for seven completions from six workers. Dispatch then hung. The
constructor now joins the workers it started and returns null, which selects
the serial path. `make llm-pool` fails each launch position in turn and checks
the fallback. It does not test for data races.

## Checks that accepted the wrong trace

Three readers for the [Inkling traces](inkling.md) were too weak at
`86b42752`:

- Replacing an expert ID, or dropping every routing record, left the parsed
  result unchanged.
- A control for a cache edit accepted a pair that was not on the stated path.
- A copy routine consumed its iterator while validating it and then copied
  nothing.

The [portable controls](../tests/inference/inkling/test_observation.py)
reject all three. None of these changed a reported model result.
[Verification tiers](verification-tiers.md) and the
[inference audit](inference-audit.md) record more cases of this kind.
