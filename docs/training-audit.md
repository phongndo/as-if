# What the training digests measure

**CLM-023a.** The [CPU training test](../tests/kernels/scilin_det_train.c)
checks a fixed sequence of rounded operations. Nine digests summarize
selected outputs. They can miss errors in other arrays. The
[independent MPFR replay](#independent-operation-level-replay) compares
52,352 binary32 words, including intermediates. Its target is the
specified operation order. Numerical error relative to the exact
transform is a separate question.

No archived timing exists for these experiments.

## Distinct experiments

| Source | Inputs and operation order | Scope of observation |
|---|---|---|
| [CPU](../tests/kernels/scilin_det_train.c), [Metal](../tests/kernels/metal_scilin_det.m) | LCG, 1,024 complex samples, sinπ and cosπ of dyadic fractions, rank-eight construction plus 8I of size 64, dense causal attention with T = D = 64, 64 × 64 compensated GEMM | Reproduced the nine printed hashes on Zen 5 and on the Apple M5 Pro CPU and GPU. Clang with contraction disabled on CPU and safe math with precise functions on Metal. One GPU thread per kernel. |
| [JAX](../kernels/tpu/asif_scilin_tpu.py) | Same fixed problems. Product splitting, explicit optimization barriers, custom division and elementary functions. | Reproduced the nine hashes on Zen 5 with JAX CPU. No physical TPU result for this experiment. |
| [Scientific kernels](../kernels/x86_64/sci_linalg.h), [CUDA](../kernels/cuda/asif_math_sci_cuda.cu) | Different generator, tree products, polynomial, 16-key chunks, stored normalizer and recomputation, integer slices for GEMM, size 4,096 FFT with rounded radian angles, size 128 Cholesky | A [different experiment](sci-linalg.md). The CUDA test uses indexed inputs such as 31i + 257 for Q. Running it does not reproduce the above digests. |

Untracked logs from a T4 with CUDA and from JAX on a GPU show the same nine
hashes. Their exact source is not known, so they are not evidence here. The
CPU results do not show what an XLA pass does on another backend.

## Is this FlashAttention-2?

No. Both C and Metal store full P and dS arrays of T² floats each,
4,096 per array on this input. JAX uses dense square arrays too.
Causality reduces work but leaves this storage
quadratic. The formula Dᵢ = dOᵢ · Oᵢ is
useful in the [FlashAttention backward algorithm](https://arxiv.org/pdf/2205.14135).
That identity does not confer the tiling, recomputation or work
partition of [FlashAttention-2](https://arxiv.org/pdf/2307.08691).

The compensation is a use of [Ogita, Rump and Oishi, Algorithm 5.3](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf).
Reproducibility here relies on preserving term order. Reordering
the terms is a different experiment. Finite operands alone do not
suffice for error-free products, as [the cross-CPU tests](cross-audit.md)
illustrate.

## A passing test with a corrupted gradient

An earlier version of the CPU test passed although one kernel's output was
wrong. At `75a79f76` this mutation replaces the first dK word just before
hashing.

```sh
mkdir -p build
sed -e 's|../../kernels/x86_64/||' -e '/^    \*h_dK/i\    dK[0][0] = 0.0f;' \
  tests/kernels/scilin_det_train.c > build/mutate.c
clang -Ikernels/x86_64 -std=c11 -O3 -fno-fast-math -ffp-contract=off \
  -mfma build/mutate.c -lm -o build/mutate
./build/mutate
```

The dK digest changes from `4d896d1feb443144` to `cf0a61b171eeca79`, but the
exit status stayed zero. Only the Parseval error, solve residual and GEMM
difference count affected success, and a NaN residual passed. The two GEMM
loops called the same dot product with the same arguments, so their agreement
showed nothing about batch shape.

## The JAX controls

The `--dry-run-stdlib` path checks five hashes and omits attention. It uses
binary64 library operations, including cos(πx) and 1/√x.

With the JAX CPU backend and the fixed input on Zen 5, native matrix products
showed no difference between batch sizes at default or highest precision. The
highest-precision product differed from the compensated one at 3,339
positions. This is one shape, device and version. The Metal and JAX
alternatives change several things at once, including elementary functions and
reduction order, so their differences do not isolate contraction.

The JAX exponential at `75a79f76` also failed at exact powers of two. To
reproduce it, insert this probe in `run_jax_tpu_scilin` just before the
definition of `sincos_reduced_jax`.

```python
x = jnp.array([-149.0, -127.0, -126.0, 127.0, 128.0, float("inf")], jnp.float32)
for method in (exp2f_cr_jax, jax.jit(exp2f_cr_jax)):
    print(" ".join(f"{k:08x}" for k in np.asarray(method(x)).view(np.uint32)))
return {}
```

| Input | Correct word | Eager and JIT |
|---|---|---|
| −149 | 00000001 | 00800000 |
| −127 | 00400000 | 00800000 |
| −126 | 00800000 | 00800000 |
| 127 | 7f000000 | 7f000000 |
| 128 | 7f800000 | 7f000000 |
| +∞ | 7f800000 | NaN, payload differs |

The function clipped its power-of-two multiplier to [−126,127], so it lost
gradual underflow and overflow. The probe does not show that the 64-row
workload reaches these arguments. The [revised paths](jax-audit.md#what-changed-and-what-was-tested)
are described separately.

## Independent operation-level replay

[The reference](../tests/training/reference.cpp) uses MPFR at precision
24 and exponent limits −148 and 128. Each operation passes its ternary
rounding direction to [mpfr_subnormalize](https://www.mpfr.org/mpfr-current/mpfr.html#index-mpfr_005fsubnormalize).
It uses direct sinπ, cosπ, reciprocal square root and base-two
exponential. No binary64 reference or correction tables intervene.
The dot product obtains the residual of a sum by one rounding of
the exact three-term sum x + y − RN(x+y). This tests the implementation's
TwoSum chain. The product error is a single rounded multiply-add.
The transform recursively decimates the input. The solve constructs
one row of L at a time and solves the first triangular system alongside it.

Binary32 result bits under nearest-even and gradual underflow are the
observables. The checked inputs and intermediates are finite. The
reference fails on nonfinite data. It does not check flags, errno,
NaN propagation, scheduling independence or a bound on the error
relative to the real transform. The pseudorandom samples, dimension,
mask, multiply order, stored score multiplier `3e38aa3b`, reciprocal
normalization and backward scale 1/8 are part of the specification.
The backward expression is the conventional softmax derivative
evaluated with rounded intermediates. It is not differentiation of
a discontinuous rounding function.

The reference stream is little-endian binary32 in row-major order.
It contains 1,024 words each of real FFT, imaginary FFT and power,
4,096 of L, 64 of x, 4,096 each of Q, K, V, dO, P, O, dS, dQ, dK
and dV, 64 of D, and 4,096 of the GEMM result. SHA-256 is
`389d8b5f7948b6cb9c8f042a8f5f151a1ec0599c3516bc5b2e1cd9256fad0ed7`.

The count is `3 × 1024 + 12 × 4096 + 2 × 64 = 52,352`. The [CPU
test](../tests/kernels/scilin_det_train.c) agreed with the stream on
the Ryzen 9 9950X (Clang 23.1.5). Earlier runs on the M5 Pro CPU
(Apple Clang 21.0.0, build 2100.5.3.3) and [Metal](../tests/kernels/metal_scilin_det.m)
reported the same match. Neither Apple run has a tracked log.
`make scientific-cpu scientific-reference` runs the local CPU and
[word comparison](../tests/training/compare.h). The reference also
gives the nine digests. The test uses flat
storage for strided arrays, checks every digest and rejects nonfinite
residuals. With the mutation above it fails both the digest and per-word
checks. It also passes with address and undefined-behavior sanitizers on Zen
5.
The original run left signed overflow unchecked. Nix's Clang passes `-fwrapv`,
which [hides it from UBSan](compiler-audit.md).
See the [run guide](running.md#scientific-reference-replay).

The [revised JAX paths](jax-audit.md#what-changed-and-what-was-tested)
passed this comparison in both arithmetic modes on CPU. The standard-library
checks still cover only five digests.
