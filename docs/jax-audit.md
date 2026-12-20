# What survives JAX lowering?

The [fixed scientific test](training-audit.md) exercises a limited
range of arguments. General IEEE behavior of its inherited primitives
is **refuted**. The [word test](../tests/cross/jax_words.py) at
`e0651ddd` exposes the same nested operations and includes the two new
exp2 corrections. Removing just those two entries from the exported
version recovers the baseline arithmetic. Tested with JAX and jaxlib
0.12.1, CPU on the Ryzen 9 9950X, 64-bit mode disabled. No other
backend is implied.

| Operation | Inputs, hex | Observed | Required | Mismatching rows / tested |
|---|---|---|---|---|
| Add | `00000000 00000001` | `00000000` | `00000001` | 667 / 57,816 |
| Multiply | `00000001 3f7fffff` | `00000000` | `00000001` | 3,061 / 57,816 |
| Fused multiply-add | `00800000 7f7fffff 3f800000` | NaN | `40a00000` | 11,530 / 57,816 |
| Division | `00000001 00000002` | `3f7ffffe` | `3f000000` | 13,206 / 57,816 |
| Reciprocal square root | `00000001` | `5f3504f2` | `64b504f3` | 21,591 / 57,816 |
| exp₂ | `4e800000` | `7f7d3e0c` | `7f800000` | 406 / 2,021 |
| sinπ | `4e800000` | `bf800000` | `00000000` | 667 / 1,692 |
| cosπ | `4e800000` | `00000000` | `3f800000` | 599 / 1,674 |

Eager and JIT failure counts agree. The two exp2 hard pairs alone
reduce 406 to 404. Rows deliberately include repeats, cancellation,
zeros, infinities, NaNs, and cases outside the normal-only range of
the helper formulas. These are counts on an adversarial corpus, with
no frequency interpretation. SHA-256 for the little-endian triples
is `9dd4074fe2b741b87e162abd84567c5e6d9a11ae8c46f279c1a105d014402606`,
and for the text corpus at this revision
`b75b613a4760f11a5f70e1cc9d3d6eaa7dfa692ee4ff06af298c66ce115233b1`.

[JAX documents backend-dependent subnormal behavior](https://docs.jax.dev/en/latest/notebooks/Common_Gotchas_in_JAX.html).
A barrier around the operations does not restore the values flushed
by the backend. The inherited formula also has separate limitations.

* Splitting the largest finite number multiplies it by 4097, producing
  infinity. Its split then contains NaN. The FMA example above has
  entirely normal inputs and result. Even exact multiplication followed
  by a non-fused addition could not generally implement FMA.
* Division and reciprocal square root insert a hidden bit into numbers
  whose exponent field is zero. They also lack required special cases.
* At 2³⁰ the quadrant computation casts twice the absolute input to
  signed int32. It no longer represents the intended index. Every
  binary32 value at that magnitude is already an even integer.
* Exponent clipping, generating subnormals and handling exceptional
  values are separate from approximating exp₂ on a reduced interval.

The [integer oracle](../tests/cross/binary32.py) uses exact coefficients
and compares root midpoints by squaring. It agrees with an independent
[MPFR test](../tests/cross/mpfr.c) on all seven operations for all
57,816 triples. Sums and products up to one FMA need fewer than 512
bits. Division and root results require both directed endpoints to
round identically. At signed zero the reciprocal root convention is
1 divided by the signed square root. Transcendentals use the separate
[adaptive interval reference](math-audit.md). NaNs compare by class,
both zero signs are observable and flags are excluded.
