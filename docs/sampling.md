# Formally Verified Deterministic Non-Greedy Sampling (`Top-K`, `Top-P`, `Min-P`, Temperature + Philox-4x32-10)

## Summary

We extended bit-exact LLM inference beyond greedy decoding (`argmax`) to full **non-greedy stochastic decoding** (`Temperature` → Power-of-Two Online Softmax → Canonical `Top-K` → `Min-P` → `Top-P` Nucleus → Counter-Based `Philox-4x32-10` CDF Inversion), formally proved in Lean 4 ([AsIf/Optimizations/Sampling.lean](../AsIf/Optimizations/Sampling.lean), audited under `{propext, Classical.choice, Quot.sound}` and replayed with `leanchecker --fresh`) and cross-silicon validated with **0 bit/token differences** across **AMD Zen 5 AVX-512** (`z`) and **Apple M5 Pro ARM64** (`a`).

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
  - `sampleCDF_lt_length` & `sampleBatch_independent`: proves CDF inversion always stays inside the nucleus support and serving a request inside an arbitrary concurrent batch produces the exact same token ID as solo `B = 1` serving.

## Real-Silicon Validation (`make llm-sampling`)

| Benchmark | Canonical Hash | AMD Zen 5 (`z`) | Apple M5 Pro (`a`) | Diffs |
|---|---|---|---|---:|
| Philox-4x32-10 `(0,0,0,0; 0,0)` | `6627e8d5,e169c58d,bc57ac4c,9b00dbd8` | PASS | PASS | **0** |
| 1-ULP `Top-P` flip (`3f666667` vs `3f666666`) | `kept=2` vs `kept=3` | PASS | PASS | **0** |
| Dense-tie `V=49,152` `TopK=40/MinP=0.05/TopP=0.90` (`B=1` vs rev `B=16`) | `5b6eb8503a54050c` | PASS | PASS | **0 / 128** |
| Real 30L SmolLM2-135M non-greedy 24-tok (`T=0.7, K=40, MinP=0.05, TopP=0.90`) | `89fb68957522bb4c` | PASS (`1T B=1 == 8T B=41`) | PASS (`1T B=1 == 8T B=41`) | **0 / 24 tok** |

Sampled English completion (bit-identical across both CPUs and batch/thread modes):
> `" composite number.\n\nIn a set of prime numbers, the largest prime number is 2, the smallest prime number"`
