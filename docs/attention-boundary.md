# When power-of-two attention changes an output

Two independent issues affect CLM-015 and the scaling helpers also used
in CLM-019 and CLM-023. These are [review](review.md) results for the
unmodified kernels at `75a79f76`, reproduced with Clang 23.1.5 on z.
Both tests use binary32, nearest-even and gradual underflow. Observable
results are the output words, excluding exception flags. Replay with
the two fixtures copied into the original tree.

```sh
for test in scale_down attention_boundary; do
    clang -std=c11 -O2 -mfma -fno-fast-math -ffp-contract=off -fno-lto \
      tests/kernels/$test.c -lm -o build/$test
    ./build/$test
done
```

## Exponent gap one

[This example](../tests/kernels/attention_boundary.c) uses 32 keys,
one value channel, and equal values `00800001` at **every** key.
All scores in chunk one are `bf317218` (approximately −log 2), all in
chunk two are +0. Multiplication by the stored log₂ e rounds to −1 and
0 respectively. Both polynomials return 1 at argument zero. The exponent
gap is one, the denominator is 24 and its reciprocal rounds to `3d2aaaab`.
The scalar global kernel returns `00800001`, the scalar online kernel
`00800002`. Both outputs are normal. Exact real attention would preserve
the common value.

Let n = 2²³ and use subnormal units 2⁻¹⁴⁹. Global weights 1/2 and 1
give first-chunk products (n+1)/2, rounded to n/2 by ties to even.
The first global sum is 8n. The online kernel first forms 16(n+1)
and then halves that normal number exactly to 8n+8. Both add 16(n+1).
The spacing here is 16, so the resulting numerators are 24n+16 and
24n+32. The final multiplications produce the words above.

This is **not a counterexample to the Lean theorem**. In
[OnlineSoftmax.lean](../AsIf/Optimizations/OnlineSoftmax.lean),
`twoPassRun` shifts already formed tile sums. It never rescales a
leaf before multiplying it by a value. The two online summaries for
the numerator and the two for the denominator satisfy `NormalSafe`
(with exponents rebased to 0 and 1), including the final result.
This does not imply that a different evaluation starting at the leaves
does the same thing. A bound on the score spread alone cannot supply
that missing hypothesis, even with normal value inputs and outputs.
Varying the outer tile size in multiples of 16 with a fixed traversal
still executes the very same sequence of chunks. Testing that property
does not test arbitrary regrouping.

[Boundary.gap_one](../AsIf/Optimizations/AttentionBoundary.lean) proves
both exact outputs and both safety predicates in the binary32 model.
It starts after polynomial evaluation with weights one and one-half,
uses four levels of rounded adds per constant chunk and rounds
the reciprocal and final products. The bitwise checks above connect
this mathematical example to the actual implementation empirically.

## Two failures in a single scale operation

[The scaling fixture](../tests/kernels/scale_down.c) exits nonzero on
the baseline. Reference values use `scalbnf` and can be checked by hand.

| x | Shift | Expected | llm_softmax.h | sci_linalg.h |
|---|---:|---|---|---|
| 7f7fffff | 254 | 00800000 | 00000000 | 00000000 |
| ff7fffff | 277 | 80000001 | 80000000 | 80000000 |
| 3e800005 | 127 | 00100001 | 00100001 | 00100000 |

The first two saturate prematurely. The largest magnitude after
shift 254 is exactly halfway between the largest subnormal and the
smallest normal. After 277 it is still almost one subnormal unit.
The third result needs one rounding of (2²³+5)/8. Dividing the
significand by four first gives 2²¹+1 after rounding. The remaining
halving creates a spurious tie. That path is also present in JAX
and generated CUDA code. These examples alone say nothing about
whether a particular model prompt reaches these cases.

## The NVPTX probe is a distinct implementation

On the same baseline, compile [the probe-path witness](../tests/kernels/ptx_scale.c)
with `clang -std=c11 -O2 -Wall -Wextra -Werror -ffp-contract=off tests/kernels/ptx_scale.c -lm -o build/ptx_scale`
and run `./build/ptx_scale`. This selects the Clang NVPTX source branch
on the host. It returns `3f000000` instead of `00400000` for 1 scaled by
2⁻¹²⁷. It also maps the least subnormal doubled to `00800001` instead
of `00000002`. It discards the exponent offset in the underflow path
and inserts the hidden bit on subnormal inputs. The nvcc device branch
uses ldexpf. This experiment neither runs PTX nor tests nvcc.

The same premature saturation at 254 also appears by inspection in
both hand-written Vulkan MHA shaders, Metal, and CUDA wrappers.

## A single rounded shift

[The shared CPU helper](../kernels/x86_64/scale_down.h) handles every
finite binary32 input, both signs and every nonnegative int shift.
It preserves the word on negative shifts or nonfinite inputs. It
does not emulate exception flags. With encoded exponent e, subtract
s from the exponent if s < e. Otherwise form the integer significand
m (with the hidden bit only if e > 0) and shift it right by
k = s − max(e−1, 0). Shift zero is handled first. For 1 ≤ k ≤ 24,
add 2^(k−1) − 1 plus bit k of m before shifting. This rounds ties to
even and lets a carry encode the smallest normal without a special case.
The sum fits in 25 bits. For larger k the correctly signed result is zero.

[ScaleRNE.down_eq_round and scalef_eq](../AsIf/Optimizations/ScaleRNE.lean)
prove this arithmetic on the exact grid, including agreement with the
modeled RNE instruction for finite x and an encoded negative integer
exponent or −0. The general grid theorem also permits any natural shift
without encoding it as a float. They do not verify the C bit operations
or compiler. In particular, one correctly rounded scale still cannot in
general be decomposed into two correctly rounded scales.

The default test covers exponent and sign combinations at selected
fraction words and boundary shifts. On z, `make scale-down-classes`
gave zero differences from scalbnf in 420,572,804 comparisons. Along
with the default cases, this covers each of the 2²⁴ significands for
each k from 1 to 25 using exponent 0 or 254 and a positive sign. k=25
represents the saturating branch. This is a reduction by arithmetic
case, not a Cartesian product of all inputs and shifts.

## Moving the final softmax scale

[Two inputs](../tests/kernels/softmax_range.c) disagree on AVX-512
at `75a79f76` and again after correcting the single shift at `4da1c905`.
Each row has 16 copies of x followed by 16 of y. Use
`clang -std=c11 -O3 -march=x86-64-v4 -fno-fast-math -ffp-contract=off tests/kernels/softmax_range.c kernels/x86_64/online_rescale.S -lm -o build/range`
and run `./build/range`. The comparison is against the specified scalar
order, without claiming real softmax is correctly rounded.

| x | y | gap | first factor p | reciprocal r | RN(RN(p/2^gap)·r) | RN(p·RN(r/2^gap)) |
|---|---|---:|---|---|---|---|
| c2a86f9e | 3ca3d70a | 122 | 3fb4e849 | 3d7aee4d | 00b1533e | 00b1533d |
| c2aec7ae | 00000000 | 126 | 3f72acd1 | 3d800000 | 00079566 | 00079567 |

The first case rounds the shifted reciprocal to `007d7726` even though
the scalar result and shifted weight are normal. The second rounds the
shifted weight to `00795668` and scales the reciprocal exactly. The
baseline moves the scale without testing either precondition. Each
example disagrees at all 16 low-score outputs.

[ScaleRNE.unsafe_transfer](../AsIf/Optimizations/ScaleRNE.lean) derives all
four words from the stated p, r and gap. In the same file
`move_to_reciprocal` proves a sufficient condition. Let l be the shift to
the local peak and d the remaining shift. If both p scaled down by l+d
and r scaled down by d stay normal, moving d from p to r leaves the exact
product and thus its rounded value unchanged, even for a subnormal result.
Some subnormal shifts are exact too. The guard conservatively rejects them.

The [AVX-512 softmax](../kernels/x86_64/llm_softmax.h) tracks the
minimum exponent and computes the full row spread S. In the documented
score range (rounded integer peaks between −10⁶ and 10⁶), the reduced
argument lies in [−0.5, 0.5]. Around 0.5 the addition can round a
neighbor onto the integer, and the subsequent subtraction rounds to
−0.5. For the fixed polynomial, bounding the absolute coefficients
and rounding each bound outward gives |p23| < .27, |p45| < .012,
|p67| < .00017, |p47| < .013, |p27| < .28 and the penultimate FMA
below .84 in magnitude. Thus p > .5. The normal shift test
S ≤ 125 and S < exponent_field(r) suffices for every lane. These
argument and polynomial estimates are manual. A row failing the guard
recomputes weights directly at the final peak, avoiding two successive
roundings. Both paths retain the online denominator. The checks target
the scalar **online** order.

On z, `make softmax-range` reproduced both scalar words in the table and
found zero differences from the scalar online kernels in 1,129,536 more
softmax and attention outputs from 4,096 generated rows. This includes
the heap allocation path beyond 512 chunks. The test is empirical.

## Accelerator scaling audit

**Refuted for the single-shift operation at `75a79f76`.** The
[fixture](../tests/cross/scale_vectors.h) covers all finite exponent
fields, 12 significands per field, both signs and shifts 0 through
279. It adds one row for a partial workgroup. For shift s ≥ 0 the
output is RN-even(x·2⁻ˢ), preserving the sign at zero. The reference
is host `scalbnf` with gradual underflow. Only result words count.
Some host tests also exercise the extremes of the signed exponent
type. A count includes repetitions and does not estimate model drift.

| Source and execution | Wrong / tested |
|---|---:|
| [CUDA math and SmolLM2](../tests/cross/scale_cuda.cpp), each compiled on z as C++17 host code | 7,152 / 1,725,843 |
| CUDA scientific, same host control | 7,438 / 1,725,843 |
| Clang NVPTX source branch on z, including multiplication by positive powers | 447,988 / 5,153,045 |
| [JAX](../tests/cross/scale_jax.py) down, each model, eager and JIT separately | 146,088 / 1,719,722 |
| JAX signed exponent, same four runs | 624,711 / 3,439,444 |
| [Metal](../tests/cross/scale_metal.m) on M5 Pro, each of the two sources | 146,088 / 1,713,601 |
| [Vulkan](../tests/cross/scale_spirv.py) on RADV Raphael/Mendocino, each MHA source | 146,088 / 1,713,601 |
| Vulkan on llvmpipe LLVM 21.1.8, each MHA source | 146,112 / 1,713,601 |

Clang 23.1.5 on z, JAX 0.12.1 CPU with x64 disabled, Mesa 26.3.1,
Apple Clang 21.0.0 and Metal safe math with precise functions.
The CUDA sources in this comparison use **no NVIDIA device**.
The scientific host test also gave the same result against the
original generated translation unit after unrelated table edits.
For JAX the two sources are `asif_tpu_v6e.py` and `asif_smol_tpu.py`.
The test extracts just their four local definitions. SHA-256 of the
little-endian signed-exponent stream is
`b453baacfbd9f2af37750628bdc9541a56253489aef3704bea6ca3001ceab536`.

* Shifting `73800001` down by 254 should give `00000001`. The CUDA
  wrappers saturate to zero. The scientific variant additionally
  rounds in stages. The Clang probe makes the larger errors above.
* Shifting `00000002` down by one should give `00000001`. Both
  physical GPUs and JAX CPU produced zero. On RADV the entire
  corpus matches a control that replaces the expected word with
  its sign bit whenever s > 0 and s ≥ the input exponent field.
  This also drops 508 cases that should round **up to a normal**.
  To replay this diagnostic, insert
  `if (i%280 && i%280 >= ((word>>23)&255)) return word & 0x80000000u;`
  before the return in `expected_word`.
* Under this diagnostic llvmpipe still drops both signs of all 12
  tested significands with exponent field 254 and shift 253. For
  example `7f000000` should give `00800000`. That exact result is
  normal. The two Vulkan entry points isolate the original SPIR-V
  helper with a new caller, including the original constants.
  The full shaders do not request denormal preservation. See the
  [Vulkan floating-point rules](https://docs.vulkan.org/spec/latest/appendices/spirvenv.html)
  and [GLSL extended instructions](https://registry.khronos.org/SPIR-V/specs/unified1/GLSL.std.450.html).
  This checks the project's numerical contract. It makes no finding
  about driver conformance.

These observations are local to the scaling helper. They cannot
establish that a trained model encounters a particular bad word.
See the [replay commands](running.md#accelerator-scaling).

### Repairs to the C-family and SPIR-V paths

The [source synchronizer](../tools/scale_source.py) copies the CPU
integer scale operation into the standalone Metal and CUDA sources.
The generated scientific program takes the same body. The signed
NVPTX probe also normalizes positive shifts of subnormals and bounds
the signed exponent before negation or addition. CUDA host controls
now pass every case above. Adding INT_MIN and INT_MAX to the repaired
probe gives 5,165,287 checks with zero mismatches. The PTX compilation
and opcode checks pass. No claim about nvcc execution follows.

The two [SPIR-V](../kernels/vulkan/llm_mha_causal.spvasm) sources
share a separately transcribed integer routine. For finite inputs
and s > 0 with s below the exponent field, subtract s from that
field. Otherwise let k = s − max(e−1,0). The discarded count can
be clamped to 25, since even (2²⁴−1)/2²⁵ is below one-half.
The tie bias is 2ᵏ⁻¹ − 1 plus the low bit of the retained quotient.
The helper never shifts by a negative count or by 32.

All 1,713,601 rows now agree on M5 Pro Metal, RADV and llvmpipe
for both respective sources, including signs of zero. The 63
canaries per Vulkan dispatch remained intact. The full Vulkan
transformer and 32-step autoregression tests on z retained their
expected digests. This is a differential test of the helper and
a smoke test of those complete kernels. Other arithmetic surrounding
the shift may still lose subnormals. The gap-one example is unchanged.

### JAX scaling repair

The two inference drivers now call [scale](../kernels/tpu/binary32_jax.py).
It normalizes even the smallest nonzero subnormal to a 24-bit integer,
adds the clamped int32 shift and rounds once using all discarded bits.
The normalized biased exponent runs from −22 to 254, so clamping shifts to
[−278,278] cannot change a finite answer. Zero has a separate sentinel
exponent of −600. The input sign survives underflow and nonfinite words
pass through unchanged, including signaling NaN bits. This is a word
contract without IEEE exceptions.

On JAX 0.12.1 CPU on z, both drivers in eager and JIT mode matched all
3,439,444 signed-shift and 1,719,722 downscale rows apiece, plus six
infinity and NaN words at five extreme or small shifts. Reference stream
SHA-256 `b453baacfbd9f2af37750628bdc9541a56253489aef3704bea6ca3001ceab536`.
Use `--source-dir` with [the probe](../tests/cross/scale_jax.py) to replay
the old helpers copied from `75a79f76`. No TPU execution is inferred.
