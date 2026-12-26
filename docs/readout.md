# Asking for one more score row can change the next token

**CLM-013.** On the [pinned SmolLM2-135M BF16 CPU build](llama.md),
requesting both rows (`mask 3`) instead of only the last (`mask 2`)
changes the greedy choice on two selected prompts. The serialized KV
cache is identical across masks. The [instrumented run](../benchmarks/readout.c)
also checks the inputs and outputs of the first 207 BF16 matrix
products, before the final feed-forward network. It does not record
every intermediate tensor. These prompts came from a search and give
no estimate of how often a choice changes.

## 1. Two-Row Witnesses

| Prompt | Token IDs | KV cache SHA-256 prefix | Stock `mask=2` (last only) | Stock `mask=3` (both) | Row-order modes `S/2/R/V/U` |
|---|---:|---|---:|---:|---:|
| `[xd` | `(75, 15393)` | `8a78985eb339ffa6…` | **28** (`0x41f63e22` vs `0x41f63c0d`) | **77** (`0x41f638df` vs `0x41f62ec6`) | Final logits and KV agree across masks |
| `."l` | `(1270, 92)` | `d0b798a423518345…` | **1764** (`0x41ef17c5` vs `0x41ef16fd`) | **23** (`0x41ef19a5` vs `0x41ef1976`) | Final logits and KV agree across masks |

The stock rows above use (mask, mode, edit) equal to `(2,0,0)` and
`(3,15,0)`. The [plain and traced streams](../benchmarks/evidence/readout.xz)
use the same [score table](../benchmarks/evidence/readout-edits.xz).
[Reconstruct both](../benchmarks/readout_evidence.py) before selecting the
last row. A previous version of this table gave two-column scores
that match mode 2. Switching only the gate to the batched order leaves both
winning IDs and cache hashes unchanged, yet changes three of the four
reported words. The [regression check](../tests/inference/softmax_records.py)
tries that substitution explicitly.

The [worker controls](../benchmarks/readout.py) use 1, 2, 4 and 8 workers
in both link layouts and 1 and 4 under ASan/UBSan. The separate
[team study](team.md) covers all worker counts from one through eight
on other requests.

Requesting one column sends the last four products (up, gate, down
and token embedding) through `ggml_vec_dot_bf16`. Its two binary32
chains are reduced separately and combined in binary64. Requesting two
columns uses `llamafile_sgemm` and a single binary32 chain. The
[matrix study](matrix.md#where-the-calculations-differ) describes both
orders.

## 2. Exact Causal Interventions

The driver interposes the last four products, both surrounding RMSNorm
stages and SwiGLU. It compares the unedited stock scores and KV with
`readout-plain`. A separate sanitizer run must reproduce the instrumented
stream. Holding the two-column shape fixed, the driver can select the
order independently for each product. Bits 0 through 3 of `mode` select
the batched order for up, gate, down and output respectively. At modes
0 and 15 it also swaps subsets of coordinates from the opposite run
into the second row.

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
  - Test coordinates `(205, 948)` at the gate and, separately, at the
    rounded hidden input. At `mode=0`, either subset containing `948`
    flips the winner. At `mode=15`, none of these swaps does.
  - Final coordinate `377` is an **exact BF16 halfway tie** (`0xbfbe8000` vs
    one-step `0xbfbe8001`, BF16 `0xbfbe` vs `0xbfbf`), which alone flips the
    greedy choice in **both directions** (`1764 ↔ 23`).

## 3. What the checks establish

The [selection theorem](../AsIf/X86/Readout.lean) assumes the same
per-position functions between four modeled products, correct input
bytes and a valid execution of each row or fixed tile. It allows a
different valid plan after gathering positions. Stock batched arithmetic
can violate the row-result premise.

The [archive reader](../benchmarks/readout_evidence.py) reconstructs
both streams, checks their lengths and hashes, and requires every
distinct score row to be referenced. The [certificate generator](../tools/certify_readout.py)
uses that same decoder. Its former extraction path could accept a
different finite table with 74 distinct rows. In the
[negative control](../benchmarks/test_readout_evidence.py), changing the
first score of row 64 to 2⁶⁰ moves the winner from 198 to 0. The
decoder now rejects that change and a corruption outside the table.

`make evidence-records` checks the retained observations offline.
It [passes no weights](../benchmarks/readout_evidence.py) to the
[arithmetic checks](../benchmarks/readout.py), so it skips recomputing
the two RMSNorm stages.
`python3 -B tools/certify_readout.py --rows` certifies finiteness, the
winning index and its score word for each retained row. It does not
derive the scores from weights. The selected dot certificates need
the GGUF file. Use `make readout-check readout-sanitize` with the pinned
runtime and model to exercise the live drivers.

| Layer | Proof / Check | Command |
|---|---|---|
| Readout selection equivalence | [AsIf/X86/Readout.lean](../AsIf/X86/Readout.lean), [ReadoutLayout.lean](../AsIf/X86/ReadoutLayout.lean), [CheckReadout.lean](../tests/isa/CheckReadout.lean) | `make readout-isa` |
| Finite SwiGLU & RMSNorm integer models | [AsIf/X86/Activation.lean](../AsIf/X86/Activation.lean), [AsIf/X86/Mean.lean](../AsIf/X86/Mean.lean) | `make proof replay` |
| All 74 distinct 49,152-word score rows (3,637,248 logit words) | Generated `build/CheckReadoutRows.lean` (`Packed.correct`, audited & freshly replayed by `leanchecker --fresh`) | `make readout-certs` |
| 12 competing gate/down/final BF16 dot pairs (24 reductions) | Generated `build/CheckReadoutDots.lean` (`Direct.row_eq` / `Direct.single_eq`, freshly replayed by `leanchecker --fresh`) | `make readout-certs` |
| ELF SwiGLU constants and GGUF tensor offsets | [Pinned reader](../tools/check_readout_bindings.py) checks the 494-byte function image and its 13 register-specific prologue broadcasts against reflected Lean operand equations. It checks six GGUF readout offsets and shapes under a file digest. [Mutation coverage](verification-tiers.md) | `make readout-bindings` |
| Lossless offline archive replay & mutation tests | [benchmarks/readout_evidence.py](../benchmarks/readout_evidence.py) (`readout.xz` + `readout-edits.xz`, 107,130,104 + 3,708,240 B, `TRACE_HASH` `04e569be…`, `PLAIN_HASH` `2fa085a8…`) + [test_readout_evidence.py](../benchmarks/test_readout_evidence.py) | `make evidence bench-test` |
| Worker, layout and sanitizer controls | Compare each stock result with its recorded mask and the row-order modes with the serial result at the worker counts above. | `make readout-team` |

The operand equations concern the activation model. The ELF tests
pin a particular body and check its data references. Neither proves
control flow, the instruction sequence, runtime relocation, the
exceptional branch, the scalar tail or the selection of this function
by the model runtime. A new library layout requires review.
