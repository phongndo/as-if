# What the training digests measure

These CLM-023 results refer to the [baseline](review.md) and its fixed
seeds. The reproducibility question is whether a specified sequence of
binary32 operations gives the same words. The accuracy question is how
closely those words approximate the mathematical transform, solve,
attention or derivative. A digest comparison alone cannot answer either
question in full.

## Distinct experiments

| Source | Inputs and operation order | Scope of observation |
|---|---|---|
| [CPU](../tests/kernels/scilin_det_train.c), [Metal](../tests/kernels/metal_scilin_det.m) | LCG, 1,024 complex samples, sinπ and cosπ of dyadic fractions, rank-eight construction plus 8I of size 64, dense causal attention with T = D = 64, 64 × 64 compensated GEMM | Reproduced the nine printed hashes on z and on the Apple M5 Pro CPU and GPU. Clang with contraction disabled on CPU and safe math with precise functions on Metal. One GPU thread per kernel. |
| [JAX](../kernels/tpu/asif_scilin_tpu.py) | Same fixed problems. Product splitting, explicit optimization barriers, custom division and elementary functions. | Reproduced the nine hashes on z with JAX CPU. The inherited accelerator log identifies GPU. No physical TPU result for this experiment. |
| [Scientific kernels](../kernels/x86_64/sci_linalg.h), [CUDA](../kernels/cuda/asif_math_sci_cuda.cu) | Different generator, tree products, polynomial, 16-key chunks, stored normalizer and recomputation, integer slices for GEMM, size 4,096 FFT with rounded radian angles, size 128 Cholesky | A [different experiment](sci-linalg.md). The CUDA test uses indexed inputs such as 31i + 257 for Q. Running it does not reproduce the above digests. |

The local T4 CUDA log gives the nine familiar hashes and names a payload
`.local/t4_scilin_payload.py` absent from this checkout. Its SHA-256
(log, not payload) is `a4438f17565d3df203e6430132b6d96e01655a4f4d4b59e0a04882d827daff44`.
The JAX GPU log has SHA-256
`823b9a146a88f4cbd743331792c0299b228c4bff478c9249f4d06895b3d9e1cd`.
These are **partially supported** historical observations. The logs are
ignored, the GPU runs are **blocked by unavailable resources** here and
the corresponding CUDA source cannot be authenticated. CPU results do
not establish the effects of an XLA pass on another backend.

## Is this FlashAttention-2?

**Refuted** for the dense experiment. Both C and Metal store full P
and dS arrays of T² floats each. JAX expresses dense square arrays too.
The CPU reference also forms a separate score vector. Causality reduces
work but leaves this storage quadratic. The formula Dᵢ = dOᵢ · Oᵢ is
useful in the [FlashAttention backward algorithm](https://arxiv.org/pdf/2205.14135).
That identity does not confer the tiling, recomputation or work
partition of [FlashAttention-2](https://arxiv.org/pdf/2307.08691).
There is no evidence for FlashAttention-2 throughput from this experiment.

The compensation is a use of [Ogita, Rump and Oishi, Algorithm 5.3](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf).
Reproducibility here relies on preserving term order. Reordering
the terms is a different experiment. Finite operands alone do not
suffice for error-free products, as [the cross-CPU tests](cross-audit.md)
illustrate.

## A passing test with a corrupted gradient

**Refuted** for the inference that success of the inherited CPU test
checks all four kernels. On `75a79f76` run this mutation with Clang 23.1.5.
It replaces just the first dK word immediately before hashing.

```sh
mkdir -p build
sed -e 's|../../kernels/x86_64/||' -e '/^    \*h_dK/i\    dK[0][0] = 0.0f;' \
  tests/kernels/scilin_det_train.c > build/mutate.c
clang -Ikernels/x86_64 -std=c11 -O3 -fno-fast-math -ffp-contract=off \
  -mfma build/mutate.c -lm -o build/mutate
./build/mutate
```

The dK digest changes from `4d896d1feb443144` to `cf0a61b171eeca79`
and exit status stays zero. Only the Parseval error, solve residual and
GEMM difference count affect success. A NaN residual also passes an
ordered greater-than check. The two GEMM loops call the same strided
dot with the same arguments in the same order. Neither invokes a
shape-dependent dispatcher. Several strided column traversals and
hashes also step past the bounds of the first row subarray in C,
even though the enclosing array is contiguous.

## The JAX controls

The inherited `--dry-run-stdlib` path checks five hashes and omits
attention entirely. It uses binary64 library operations including
cos(πx) and 1/√x. Its five assertions disappear with Python `-O`.
With the actual JAX CPU backend and the fixed input on z, default and
highest precision native matrix products both gave zero batch
differences. The latter differed from compensated GEMM at 3,339
positions. The prior GPU log reports 2,964 batch differences. These
are specific shape, device and version observations. The Metal
alternative changes both elementary functions and arithmetic, and the
JAX native alternative changes the reduction and softmax algorithms.
Their differences do not isolate the cost or effect of contraction.
The GPU slowdown ratios in the historical report lack a matched,
paired timing control here.

The inherited JAX exponential also fails exact powers of two. In
`run_jax_tpu_scilin`, just before the definition of
`sincos_reduced_jax`, insert the following probe and run the script.
The same failures persisted after updating its hard pairs.

```python
    x = jnp.array([-149., -127., -126., 127., 128., float("inf")], jnp.float32)
    for method in (exp2f_cr_jax, jax.jit(exp2f_cr_jax)):
        print(" ".join(f"{k:08x}" for k in np.asarray(method(x)).view(np.uint32)))
    return {}
```

| Input | Correct word | Eager and JIT on z |
|---|---|---|
| −149 | 00000001 | 00800000 |
| −127 | 00400000 | 00800000 |
| −126 | 00800000 | 00800000 |
| 127 | 7f000000 | 7f000000 |
| 128 | 7f800000 | 7f000000 |
| +∞ | 7f800000 | NaN, payload differs |

The function clips its power-of-two multiplier to [−126,127].
No guard reconstructs gradual underflow or positive overflow. Even
the perfectly representable, normal input 128 fails. This probe
does not imply that the random scores of the 64-row workload reach
these arguments.
