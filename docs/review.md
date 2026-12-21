# Reproduced counterexamples

[Claim register](claim-register.md) · [Research guide](README.md) · [What a passing check establishes](verification-tiers.md)

Small inputs that refute a natural but false statement, and checks that once
passed without doing their work. The original failures were found by reviewing
revision `75a79f76`. Words are hexadecimal encodings.

## Arithmetic

All rows use nearest-even rounding with gradual underflow. Each was recomputed
on 2026-12-21 from the definition of rounding, with exact integers and none
of the repository's code.

| False statement | Input | It gives | Correct |
|---|---|---|---|
| Rounding twice equals rounding once in a BF16 FMA ([study](odd.md)) | `3fc0 × 3f83 + 1780` | `3fc4` | `3fc5` |
| `RN(√x) < y` equals `x < RN(y²)` ([study](root.md)) | `x = 40100001`, `y = 3fc00001` | true | false |
| `RN(1/RN(√x))` equals `RN(1/√x)` ([study](rsqrt-cr.md)) | `x = 3f800001` | `3f800000` | `3f7fffff` |
| Widening the squares to binary64 gives the rounded norm ([study](hypot-audit.md)) | `4b100bfd`, `454007fe` | `4b100bfe` | `4b100bfd` |
| A reciprocal seed error of exactly `4097u − 4098u²` is small enough ([study](staged-root.md)) | denominator `3fffffff`, seed `3f000801` | `3f000000` | `3f000001` |
| Two binary32 words hold every product error ([study](product-errors.md)) | `00000001 × 3f000000` | product 0, error 0 | 2⁻¹⁵⁰ |
| A Q4 block update may always use an FMA ([study](q4-columns.md)) | prefix −2, scale 2047/1024, dot 8197 | `467ffffb` | `467ffffc` |
| A rounded rescale distributes over a rounded sum ([study](online-softmax.md)) | `3f400000 × (3f800000 + 3f800001)` | `3fc00001` | `3fc00000` |
| The order of a widened sum of squares does not change the narrowed mean ([study](ordered-mean.md)) | `3f800000`, `3a5b6186`, `323504f4`, first term moved last | `3eaaaab2` | `3eaaaab3` |
| `E[x²] − E[x]²` is a safe variance ([study](layernorm.md)) | 4096 and 4097 | 0 | 1/4 |
| Two libraries that agree on every quantized byte agree on the dot ([study](inkling-dot.md)) | products 341376, 2⁻¹⁰ and −341376 in lanes 0, 16 and 32 | Arm order `00000000` | x86 order `3a800000` |

In the FMA, sum and variance rows, "correct" means the serial or exact result
that the program was asked to preserve. In the last row neither order is
privileged.

Two more failures need a larger setting:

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
