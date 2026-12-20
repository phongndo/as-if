# Formally Verified PagedAttention & Copy-on-Write Prefix Caching

Production LLM serving engines (vLLM, SGLang, TensorRT-LLM) store KV caches in
non-contiguous fixed-size physical pages (`blockSize` tokens per page) and share
common system/few-shot prompt prefixes across concurrent requests via
Copy-on-Write (CoW) page tables. Without canonical tile-ordered reductions,
page-boundary splits and parallel Split-KV / FlashDecoding merges introduce
floating-point drift that breaks request-level determinism across batch sizes
and cache hit/miss states.

## Formal Lean 4 Proofs ([AsIf/Optimizations/PagedAttention.lean](../AsIf/Optimizations/PagedAttention.lean))

- **Physical-Frame Isolation (`writeBlockSlot_ne_phys`, `pagedRead_write_disjoint`,
  `represents_cow_append`)**: Appending a new token into a private or CoW-split
  physical KV page never alters any logical position visible to sibling requests
  sharing physical prefix blocks, and preserves `RepresentsContiguous` inductively.
- **Arbitrary Page-Size Tile Equivalence (`gatherTile_paged_eq_contiguous`)**:
  For **any** page size `blockSize > 0` (`4, 8, 16, 32, …`) and **any** valid
  non-monotonic / fragmented physical page table `pt`, every gathered 16-token
  logical KV tile is bit-for-bit identical to contiguous storage.
- **Bit-Exact Paged Power-of-Two Online FlashAttention (`pagedPow2Attn_eq_contiguous`)**:
  Executing canonical 16-token tiled Power-of-Two Online FlashAttention over paged
  KV storage produces the **exact same IEEE-754 output bit vector** as unpaged
  contiguous causal attention for arbitrary sequence length `curLen`.
- **Prefix-Cached CoW Invariance & Memory Conservation (`prefixShare_eq_unshared`,
  `prefixShare_after_cow_append`, `prefixCache_block_savings`)**: `R` concurrent
  requests sharing `P` prefix pages and diverging for `D` private decode pages
  consume `P + R · D` physical blocks instead of `R · (P + D)` — saving
  `(R − 1) · P` blocks with **0 bit differences**, even under interleaved CoW
  mutations.
- **Concurrent Batch & Schedule Invariance (`pagedBatch_independent`,
  `pagedBatch_reverse_eq`)**: Every request in a concurrent paged batch matches
  isolated `B = 1` contiguous evaluation regardless of batch size or request order.
- **Negative Result — Split-KV / FlashDecoding Drift Counterexample
  (`splitKV_order_drift_counterexample`)**: Concrete IEEE-754 `binary32` witness
  showing that reducing equal-exponent KV pages `[2²⁴, 1.0f, 1.0f]` in parallel
  Split-KV tree order (`0x4b800001`) diverges from canonical logical-tile order
  (`0x4b800000`), proving why logical-tile ordering is mandatory for bit-exactness.

## Cross-Silicon Hardware Validation & Real 30-Layer SmolLM2-135M Serving

Executed via `direnv exec . make llm-paged-attn` on AMD Ryzen 9 9950X (`z`,
AVX-512) and natively on Apple M5 Pro (`a`, ARM64 `SDOT` + NEON), using a
Fisher-Yates scrambled physical page pool and reversed/interleaved request
scheduling:

| Workload | Canonical FNV-1a Hash | AMD Zen 5 (`z`) | Apple M5 Pro (`a`) | KV RAM Saved |
| :--- | :--- | :---: | :---: | ---: |
| Split-KV Order Witness (`[2²⁴, 1, 1]`) | `0x4b800000` vs `0x4b800001` | PASS | PASS | — |
| Synthetic PagedAttention (`B ∈ {4,8,16,32}`, 7 lens) | `28ebe15d53a80025` | `0 / 16,128` diffs | `0 / 16,128` diffs | — |
| Synthetic CoW Prefix-Cache (`R=8, P=4 blks, B=16`) | `c51842fcf90d6c3d` | `0 / 4,608` diffs | `0 / 4,608` diffs | `58.3%` (`20 vs 48`) |
| **Real 30-Layer SmolLM2-135M `Q4_0` (`R=8, P=41, B=8`)** | **`b493a82063dae7af`** | **`0 / 393,216` logit diffs** | **`0 / 393,216` logit diffs** | **`62.5%` (`21 vs 56`)** |

### Real 30-Layer SmolLM2-135M Multi-Request Serving Speedup (`R=8`, `P=41` shared prefix + `4`-tok divergent suffix + `8`-tok greedy decode, `8T`)

| Silicon | Unshared Contiguous (`8` full runs) | Paged + CoW Prefix-Cached (`1` prefix + `8` forked) | Speedup | Logit / Token Diffs |
| :--- | ---: | ---: | ---: | :---: |
| **AMD Ryzen 9 9950X (Zen 5, 8T)** | `341.2 ms` | **`153.7 ms`** | **2.22×** | **`0 / 393,216`** (`0 / 64`) |
| **Apple M5 Pro (ARM64 `SDOT`, 8T)** | `335.5 ms` | **`125.5 ms`** | **2.67×** | **`0 / 393,216`** (`0 / 64`) |

## Evidence Scope & Reproduction

- **Source-proved + cross-silicon hardware-validated**: All PagedAttention, CoW
  prefix-sharing, memory conservation, batch-invariance, and Split-KV drift
  theorems are proved in Lean 4 and validated bit-for-bit on real 30-layer
  SmolLM2-135M weights across AMD Zen 5 and Apple M5 Pro.

```sh
direnv exec . make llm-paged-attn replay
```
