# Moving the winning class can change a loss

Take one row of logits. The target has logit +0 and weight 1.
All other logits have the same negative binary32 value `x` and
weight +0. Permute logits and weights together. In real arithmetic
the loss is log(1 + m exp(x)) for m other classes. With the CPU
[ggml loss operator](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/ops.cpp)
and its [log-softmax helper](https://github.com/ggml-org/llama.cpp/blob/1579b02/ggml/src/ggml-cpu/vec.cpp),
each exponential is a float. A left-to-right double accumulator
starts from +0, then narrows to float **before** `logf`. Assume
round to nearest with ties to even and gradual underflow throughout.

| m | x bits | expf bits | Target first | Target last | Real loss rounded once |
| ---: | --- | --- | --- | --- | --- |
| 70 | c1a7127d | 306a0ea2 | 80000000 | 33ffffff | 33800001 |
| 81 | c1a83d67 | 304a4586 | 33ffffff | 80000000 | 337ffffd |

The two middle results are the binary32 outputs of the installed
Zen 4 ggml CPU library on a Ryzen 9950X, one worker, including the
final sign. With a zero logarithm the dot product gives +0 and the
operator multiplies by −1, giving −0. Both directions reproduce with
correctly rounded `expf` and `logf`. The loss of the small terms
happens in the sum.

Measure increments in units of 2⁻⁵² near one. In the first example
the small term is 3834792.5 units. After adding one, each addition
rounds down to an even increment. The total increment is 268435440.
Adding one last instead gives 268435475, since summing the small
terms first is exact. These straddle 2²⁸, the narrowing midpoint.
With 81 terms of 3314017.5 units, ties round up after one. The
increments are 268435458 and 268435418. A rule based on real mass
alone can fail in either direction.

## Which value should a fast implementation preserve?

There are three different targets even for two classes.

| x bits | Real loss rounded once | Rounded operations with MPFR | Pinned CPU result |
| --- | --- | --- | --- |
| c0700000 | 3cbe6d46 | 3cbe6d3c | 3cbe6d3d |
| be3c5000 | 3f1afcbf | 3f1afcc0 | 3f1afcbf |
| c1880000 | 3331cf18 | 80000000 | 80000000 |

For −3.75 the first discrepancy from the rounded operations is
`logf(0x1.060542p+0)`. For −3013/16384 the host `expf` produces
`3f54ff41` in place of `3f54ff42`. The next sum narrows to `3fea7fa0`
in place of `3fea7fa1`. The final result happens to match the real
answer. Even equal zero logits can expose the host logarithm alone,
one ULP low at 1579 classes and one high at 3100. At −17 the positive
contribution vanishes on narrowing. These are value observations for
the specified sequence, without a requirement that libm provide
correct rounding, or any conclusion about training quality.

The [MPFR control](../tests/kernels/loss.c) brackets the real value
with directed operations. It independently emulates 24-bit and
53-bit steps at normal magnitudes. The [second reference](../benchmarks/rows_reference.py)
bounds each transcendental with both neighbours of the
[correctly rounded decimal result](https://docs.python.org/3/library/decimal.html#decimal.Decimal.exp)
and uses integer arithmetic for the binary steps. It handles ln(1)
exactly because the decimal neighbours round to opposite signed zeros.
At `1f042de2` this case exhausted refinement. The
[regression](../benchmarks/test_rows.py) retains the boundary.

The [control data](../tests/kernels/loss.words) include the
intermediate words, with [replay instructions](running.md#loss-rounding-controls).
The recorded libm is glibc 2.44-57, SHA-256
`d493e03fe52ce537a6a6524460ed599591a137df0e3153e71f3432059a963111`.
Output agreement across these rows gives no general license to
reorder `expf` sums. A fast path that omits them for a dominant
class needs a bound that covers both placements and every interior
position.
