# Reproducible sampling on two CPUs

[Sampling.lean](../AsIf/Optimizations/Sampling.lean) proves properties of
the mathematical model. The native test compares sampled token IDs
between Zen 5 and Apple M5 Pro runs under specific batch and thread
settings. The proof does not establish equivalence of the entire native
sampler or arbitrary concurrent implementations.

## Formal Theorems (`AsIf.Sampling`)

- **Strict Canonical Ordering**: `candBetter_irrefl`, `candBetter_asymm`, `candBetter_trans`, `candBetter_total_of_ne_idx` — total order `(prob desc, token_id asc)` eliminates tie-breaking drift across backends.
- **Concrete IEEE-754 `binary32` 1-ULP `Top-P` Flip Counterexample (`topP_1ulp_drift_flip_counterexample`)**:
  At nucleus threshold `P = 0x3f666667` (`≈ 0.9f`) with `p0 = 0x3ec00000` (`0.375f`):
  - Exact `p1 = 0x3f066667` gives `RN(p0 + p1) = 0x3f666667 ≥ P` → nucleus keeps **2 tokens `{0, 1}`**.
  - A **1-ULP downward softmax drift** `p1' = 0x3f066666` drops `RN(p0 + p1') = 0x3f666666 < P` → nucleus **flips to 3 tokens `{0, 1, 2}`**, admitting token 2 into the sampling support!
- **`Top-P` & `Min-P` Invariants**: `topPPrefix_nonempty`, `topPPrefix_mono`, `minPFilter_keeps_head`.
- **Counter-Based Philox-4x32-10 PRNG**:
  - `philox4x32_10_zero_vector`: proves the official Salmon et al. (SC'11) Random123 test vector `(0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8)` by kernel `rfl`.
  - `philox_uniform24_exact_f32`: proves `(w0 >>> 8) * 2^-24` lies on the exact `binary32` grid (**0 rounding error** across all hardware).
  - `sampleCDF_lt_length` & `sampleBatch_independent`: proves CDF inversion always stays inside the nucleus support and mapping the model sampler over a batch gives the same result at each index as applying it to that request separately.

## Real-Silicon Validation (`make llm-sampling`)

| Benchmark | Canonical Hash | AMD Zen 5 (`z`) | Apple M5 Pro (`a`) | Diffs |
|---|---|---|---|---:|
| Philox-4x32-10 `(0,0,0,0; 0,0)` | `6627e8d5,e169c58d,bc57ac4c,9b00dbd8` | PASS | PASS | **0** |
| 1-ULP `Top-P` flip (`3f666667` vs `3f666666`) | `kept=2` vs `kept=3` | PASS | PASS | **0** |
| Dense-tie `V=49,152` `TopK=40/MinP=0.05/TopP=0.90` (`B=1` vs rev `B=16`) | `5b6eb8503a54050c` | PASS | PASS | **0 / 128** |
| Real 30L SmolLM2-135M non-greedy 24-tok (`T=0.7, K=40, MinP=0.05, TopP=0.90`) | `89fb68957522bb4c` | PASS (`1T B=1 == 8T B=41`) | PASS (`1T B=1 == 8T B=41`) | **0 / 24 tok** |
| Real 30L SmolLM2-135M CoW Paged + Philox (`R=4, T=0.8`, `B=16` & `B=7` split, `make llm-smol-serve`) | `tok=47aab58bf2f86dab` `logits=209029ab8bb755ce` | PASS (`1.83×`) | PASS (`4.13×`) | **0 / 196,608 logits, 0 / 64 tok** |

Sampled English completion (bit-identical across both CPUs and batch/thread modes):
> `" composite number.\n\nIn a set of prime numbers, the largest prime number is 2, the smallest prime number"`
