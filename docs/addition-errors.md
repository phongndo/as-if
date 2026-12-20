# When TwoSum loses a finite error

The unconditional exact-error descriptions on the three inherited
assembly leaves are **refuted**. This is a known failure mechanism.
[Boldo, Graillat and Muller, §6, Theorem 6.2 and the example on page 4:13](https://www-pequan.lip6.fr/~graillat/papers/a4-boldo.pdf#page=13)
give the largest-operand restriction and the same first example.
Their Algorithm 4 subtracts its *second* operand from the sum. The
[local instruction order](../kernels/x86_64/eft_twosum.S) subtracts
the first. The roles of their inputs are therefore reversed here.

Use binary32 round-to-nearest ties-to-even, gradual underflow and
nontrapping arithmetic. Only the final words are observed. Write
s = RN(a+b), v = RN(s−a), p = RN(s−v), then
r = RN(RN(a−p)+RN(b−v)). Let Ω be the largest finite number and
δ = 2¹⁰⁴ its ulp. At a = −1.5δ, b = Ω we get s = Ω−δ, a finite
value. The next exact difference is Ω + δ/2, right at the overflow
threshold. Now v = +∞, p = −∞ and r adds opposite infinities.

| Device or emulator | a | b | s | r | r after swapping |
|---|---|---|---|---|---|
| Ryzen 9 9950X, AVX-512 | f3c00000 | 7f7fffff | 7f7ffffe | ffc00000 | f3000000 |
| M5 Pro, NEON | f3c00000 | 7f7fffff | 7f7ffffe | 7fc00000 | f3000000 |
| QEMU 11.1.2, RV64GCV | f3c00000 | 7f7fffff | 7f7ffffe | 7fc00000 | f3000000 |

This example disproves unconditional equality of output **bits** across
the physical CPUs even with only finite inputs and a finite high result.
A deterministic choice of NaN in a model can conceal the sign difference.

## A family of failures

For n = 2²³ take b = Ω = (2n−1)δ and a = −(4i+3)δ/2 for
0 ≤ i < n/2−1, or negate both. The coefficient 4i+3 fits exactly
in 24 bits. For the positive b orientation the exact sum is a
half step below (2n−2−2i)δ. This is an even-significand value strictly
above the start of the top binade. It is selected by nearest-even.
In every case s−a therefore hits the overflow threshold. At the next
index i = n/2−1 the exact sum is already representable in the previous
binade. That case is a negative control.

[The assembly test](../tests/cross/twosum.c) checked every member,
both signs, both operand orders and the controls at `75a79f76` assembly
semantics. All 8,388,606 forward orders gave a quiet NaN error. In
all swapped orders the signed error was exactly the required half
step. Both controls had exact sums and zero errors. The same tests
passed on the two CPUs and all six emulated configurations in the
[cross-CPU replay](running.md#cross-cpu-probes). No physical RISC-V
execution is inferred. This count describes the constructed family.
