# Formally Verified Frontiers: MXFP4/FP8, MoE Top-K, and Deterministic Training

## Summary

We extended the `as-if` formal verification stack beyond inference into three frontier areas of modern AI systems, proving ISA-independent theorems in Lean 4 (all audited with strict `{propext, Classical.choice, Quot.sound}` and replayed with `leanchecker --fresh`) and validating bit-for-bit identity across **AMD Zen 5 AVX-512 VNNI** (`z`) and **Apple M5 Pro ARM64 `SDOT`** (`a`):

### Frontier 2: Exact Tile-Invariant OCP `MXFP4` (`E2M1`+`E8M0`) & `FP8` (`E4M3`)
- **Lean 4 (`AsIf/Optimizations/FP8MXFP4.lean`)**:
  - `mxfp4_int2_bound`, `mxfp4_unsigned_range`: every `E2M1` value scaled by `2` lies in `[-12, 12]` (and `+12` in `[0, 24]` for `uint8` VNNI!).
  - `mxfp4_vnni_bias_identity`: `∑(2w_i + 12)(2x_i) - 12∑(2x_i) = ∑(2w_i)(2x_i)` (exact in INT32, enabling 1-cycle `VPDPBUSD`!).
  - `mxfp4_block32_bound`: every 32-element MXFP4 block dot product satisfies `|sum| ≤ 4,608` (exact in INT16/INT32/binary32).
  - `e4m3_int512_bound`, `e4m3_block32_bound`: every finite `E4M3` scaled by `2^9` lies in `[-229376, 229376]`, so any 32-element `E4M3` dot product satisfies `|sum| ≤ 1,683,627,180,032 < 2^41` (exact in INT64, 100% associative & tile-invariant!).
- **Real-Silicon Results**:
  - `MXFP4` 1024×1024 GEMV: hash `ce3d2d8ef3081efc` (**0/1024 diffs** across Zen 5 & Apple M5 Pro): **15.7 GMAC/s (4.60×)** on Zen 5 AVX-512 VNNI and **16.9 GMAC/s (8.94×)** on Apple M5 Pro ARM64 `SDOT`.
  - `FP8 E4M3` 4096-element dot product: `fwd = rev = 0x488d1106` (**0 diffs** under reversal), whereas naive FP32 drifts (`0x488d1106` vs `0x488d110c`).

### Frontier 3: Deterministic MoE Top-K Routing (`AsIf/Optimizations/MoETopK.lean`)
- **Lean 4**: Proves `moeInsert_comm`, `moeInsert_take`, `moeInsert_full_drop`, `moeTopK_swap_pair`, and `moe_tie_order_flip_counterexample` (proving naive strict-`>` top-1 flips routed experts on ties when scan order changes, while canonical lowest-index tie-breaking is order- and shard-merge-invariant).
- **Real-Silicon Results**: Top-8/256 with dense adversarial score ties produces identical routed experts `[9,27,34,45,51,56,67,75]` (`hash=640378212d2f2641`) between sequential scan and reverse-order 4-shard parallel merge on both Zen 5 and Apple M5 Pro.

### Frontier 4: Deterministic Training & Backward-Pass Primitives (`AsIf/Optimizations/DetTraining.lean`)
- **Lean 4**: Proves `gradVecAdd_comm`, `gradVecAdd_assoc`, `gradAllReduce_append` (exact worker-group & tree-AllReduce invariance), `trainSteps_add` (checkpoint/resume invariance), `trainSteps_congr`, `adamW_shard_independent` (FSDP shard invariance), and `flashBwdScoreGrad_congr` (power-of-two FlashAttention backward invariance).
- **Real-Silicon Results**:
  - 8-worker DDP AllReduce (`P=1024`): fixed-point lattice accumulation has **`0 / 1,024` order diffs** vs **`619 / 1,024` (60.4%) drifted gradients** in standard FP32 reduction!
  - 16-step `AdamW`: `hash=ae5ca3912830072f` (**0 bit diffs** across Zen 5, Apple M5 Pro, and 8+8 checkpoint/resume!).
