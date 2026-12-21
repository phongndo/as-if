# Readout Selection Equivalence and Exact Two-Row Counterexamples

Changing only which token positions request output logits (`mask 2` = last token
only vs `mask 3` = both tokens) on the pinned SmolLM2-135M BF16 CPU runtime
changes the greedy next-token choice on two three-character prompts while
leaving every layer before the final FFN and the entire serialized KV cache
byte-for-byte identical.

## 1. Two-Row Witnesses

| Prompt | Token IDs | KV Cache SHA-256 (identical across masks) | Stock `mask=2` (last only) | Stock `mask=3` (both) | Verified `team` (`S/2/R/V/U`, 1–8 workers) |
|---|---:|---|---:|---:|---:|
| `[xd` | `(75, 15393)` | `8a78985eb339ffa6…` | **28** (`0x41f63e22` vs `0x41f63c0d`) | **77** (`0x41f638dc` vs `0x41f62ec7`) | **Bit-exact across `mask=2` & `mask=3` and 1–8 workers** |
| `."l` | `(1270, 92)` | `d0b798a423518345…` | **1764** (`0x41ef17c5` vs `0x41ef16fd`) | **23** (`0x41ef19a5` vs `0x41ef1975`) | **Bit-exact across `mask=2` & `mask=3` and 1–8 workers** |

Why this happens: when only the last row is requested (`mask=2`), stock
`llama.cpp` executes the final four BF16 matrix products (`blk.29.ffn_up`,
`blk.29.ffn_gate`, `blk.29.ffn_down`, `token_embd`) with `n = 1` column
(`ggml_vec_dot_bf16`, two-chain reduction widened to binary64), whereas
requesting both rows (`mask=3`) executes them with `n = 2` columns
(`llamafile_sgemm`, single-chain binary32 reduction).

## 2. Exact Causal Interventions

Interposing the final four products, both surrounding RMSNorm stages, and
SwiGLU ([benchmarks/readout.c](../benchmarks/readout.c), verified identical to
the unhooked `readout-plain` stream and `readout-sanitize` under ASan/UBSan):

- **`[xd`**:
  - Gate coordinate `1326` shifts by **1 ULP** (`0xc0af1db5` → `0xc0af1db6`),
    pushing SwiGLU across a BF16 rounding midpoint (`0xbd958001` → `0xbd957ffd`,
    BF16 `0xbd96` → `0xbd95`). Swapping this single coordinate flips the greedy
    token in **both directions** (`28 ↔ 77`).
  - At the final head input (`output_norm` → BF16), exactly 5 coordinates differ
    `(109, 192, 241, 289, 507)`. Testing all 32 subsets in both directions shows
    that **subsets 16–31** (every subset containing coordinate `507`) flip the
    greedy choice, and subsets `0–15` never do.
- **`."l`**:
  - Gate/hidden coordinates `(205, 948)` flip the winner under `mode=0`
    (subsets `[2, 3]`, i.e., coordinate `948`), while under `mode=15` they are
    subsumed by final coordinate `377`.
  - Final coordinate `377` is an **exact BF16 halfway tie** (`0xbfbe8000` vs
    one-step `0xbfbe8001`, BF16 `0xbfbe` vs `0xbfbf`), which alone flips the
    greedy choice in **both directions** (`1764 ↔ 23`).

## 3. Formal Verification & Binding Chain

| Layer | Proof / Check | Command |
|---|---|---|
| Readout selection equivalence | [AsIf/X86/Readout.lean](../AsIf/X86/Readout.lean), [ReadoutLayout.lean](../AsIf/X86/ReadoutLayout.lean), [CheckReadout.lean](../tests/isa/CheckReadout.lean) | `make readout-isa` |
| Finite SwiGLU & RMSNorm integer models | [AsIf/X86/Activation.lean](../AsIf/X86/Activation.lean), [AsIf/X86/Mean.lean](../AsIf/X86/Mean.lean) | `make proof replay` |
| All 74 distinct 49,152-word score rows (3,637,248 logit words) | Generated `build/CheckReadoutRows.lean` (`Packed.correct`, audited & freshly replayed by `leanchecker --fresh`) | `make readout-certs` |
| 12 competing gate/down/final BF16 dot pairs (24 reductions) | Generated `build/CheckReadoutDots.lean` (`Direct.row_eq` / `Direct.single_eq`, freshly replayed by `leanchecker --fresh`) | `make readout-certs` |
| ELF SwiGLU constants and GGUF tensor offsets | [Pinned reader](../tools/check_readout_bindings.py) checks the 494-byte function image and its 13 register-specific prologue broadcasts against reflected Lean operand equations. It checks six GGUF readout offsets and shapes under a file digest. [Mutation coverage](verification-tiers.md) | `make readout-bindings` |
| Lossless offline archive replay & mutation tests | [benchmarks/readout_evidence.py](../benchmarks/readout_evidence.py) (`readout.xz` + `readout-edits.xz`, 107,130,104 + 3,708,240 B, `TRACE_HASH` `04e569be…`, `PLAIN_HASH` `2fa085a8…`) + [test_readout_evidence.py](../benchmarks/test_readout_evidence.py) | `make evidence bench-test` |
| Multi-worker / dual-layout / sanitizer controls | `build/team`, `build/team-alt` (1, 2, 4, 8 workers), `build/team-sanitize` (1, 4 workers): stock reproduces `28 ↔ 77` & `1764 ↔ 23`; verified row-order modes (`S/2/R/V/U`) match bit-for-bit across `mask=2`, `mask=3`, and all worker counts | `make readout-team` |

The operand equations concern the activation model. The ELF tests
pin a particular body and check its data references. Neither proves
control flow, the instruction sequence, runtime relocation, the
exceptional branch, the scalar tail or the selection of this function
by the model runtime. A new library layout requires review.
