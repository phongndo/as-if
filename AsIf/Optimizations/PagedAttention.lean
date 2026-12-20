import AsIf.Float.IEEE754
import AsIf.Optimizations.OnlineSoftmax
import AsIf.Optimizations.LayerNorm

/-!
Formally verified **PagedAttention & Prefix-Cached KV-Block Sharing** (`AsIf.PagedAttention`).

In production LLM serving engines (vLLM, SGLang, TensorRT-LLM), KV-cache memory is
allocated in fixed-size physical pages (`blockSize` tokens per page) mapped via
per-sequence logical-to-physical page tables (`PageTable`), enabling:
- Zero-fragmentation dynamic memory allocation under non-monotonic physical page IDs,
- Copy-on-Write (CoW) **Prefix Caching** where `R` concurrent requests sharing a
  common system/few-shot prompt of `P` blocks point to the same physical pages,
- Concurrent continuous batching across arbitrary prompt lengths and arrival orders.

We prove:
1. **Physical-frame isolation (`writeBlockSlot_ne_phys`, `pagedRead_write_disjoint`)**:
   Appending a KV token to request `r₂`'s private physical page never alters any
   logical KV entry visible to another request `r₁`, even when `r₁` and `r₂` share
   arbitrary physical prefix blocks.
2. **Exact tile equivalence under arbitrary fragmentation (`gatherTile_eq_contiguous`)**:
   For any `blockSize > 0` (including sub-tile `B = 4, 8`, tile-aligned `B = 16`, or
   super-tile `B = 32, 64`) and any non-monotonic/shuffled page table, every gathered
   16-token KV tile is bit-for-bit identical to contiguous storage.
3. **Bit-exact Paged Power-of-Two Online FlashAttention (`pagedPow2Attn_eq_contiguous`)**:
   Executing our canonical 16-token tiled Power-of-Two Online FlashAttention over
   paged KV storage produces the **exact same IEEE-754 bit pattern** as contiguous
   unpaged causal attention for arbitrary sequence length `curLen`.
4. **Prefix-Cached CoW invariance (`prefixShare_eq_unshared`,
   `prefixShare_after_cow_append`) & Memory Conservation (`prefixCache_block_savings`)**:
   Sharing `P` prefix pages across `R` requests saves `(R - 1) * P` physical blocks
   with **zero bit differences**, even as concurrent requests append divergent decode
   tokens into private pages.
5. **Concurrent batch invariance (`pagedBatch_independent`)**:
   Batching arbitrary paged requests in any order yields bit-identical outputs per
   request to isolated `B = 1` contiguous execution.
6. **Split-KV / FlashDecoding non-determinism counterexample
   (`splitKV_order_drift_counterexample`)**:
   Concrete IEEE-754 `binary32` witness showing that reducing physical KV pages in
   non-canonical worker order flips bits (`0x4b800000 ≠ 0x4b800001`), justifying
   canonical logical-tile ordering.
-/

namespace AsIf.PagedAttention

open AsIf.Grid AsIf.Format AsIf.Fused AsIf.IEEE754 AsIf.OnlineSoftmax

/-- Binary32 quiet NaN canonical bit pattern. -/
abbrev qnan32 : Nat := 0x7fc00000

/-- A single logical KV token entry (key vector + value vector as `binary32` bit words). -/
structure KVEntry where
  k : List Nat
  v : List Nat
  deriving DecidableEq, Repr

/-- Physical KV block pool: `(physBlockId, intraBlockOffset) ↦ KVEntry`. -/
abbrev KVPool := Nat → Nat → KVEntry

/-- Per-sequence logical-to-physical page table: `logicalBlockId ↦ physBlockId`. -/
abbrev PageTable := Nat → Nat

/-- Logical KV lookup through a page table for arbitrary `blockSize > 0`. -/
def pagedRead (pool : KVPool) (pt : PageTable) (blockSize pos : Nat) : KVEntry :=
  pool (pt (pos / blockSize)) (pos % blockSize)

/-- Functional update of one token slot `(phys, off)` in the physical KV pool. -/
def writeBlockSlot (pool : KVPool) (phys off : Nat) (entry : KVEntry) : KVPool :=
  fun p o => if p = phys ∧ o = off then entry else pool p o

theorem writeBlockSlot_self (pool : KVPool) (phys off : Nat) (entry : KVEntry) :
    writeBlockSlot pool phys off entry phys off = entry := by
  simp [writeBlockSlot]

theorem writeBlockSlot_ne_phys (pool : KVPool) {phys p : Nat} (off o : Nat)
    (entry : KVEntry) (hne : p ≠ phys) :
    writeBlockSlot pool phys off entry p o = pool p o := by
  simp [writeBlockSlot, hne]

/-- **Physical-Frame Isolation**: Writing to physical block `phys` leaves every
logical position `pos < len` of sequence `pt` completely untouched whenever `phys`
is not referenced by `pt` in `[0, len)`. -/
theorem pagedRead_write_disjoint (pool : KVPool) (pt : PageTable)
    (blockSize len phys off : Nat) (entry : KVEntry)
    (hdisj : ∀ pos < len, pt (pos / blockSize) ≠ phys) :
    ∀ pos < len,
      pagedRead (writeBlockSlot pool phys off entry) pt blockSize pos =
      pagedRead pool pt blockSize pos := by
  intro pos hpos
  unfold pagedRead
  exact writeBlockSlot_ne_phys pool off (pos % blockSize) entry (hdisj pos hpos)

/-- Predicate stating that paged storage `(pool, pt, blockSize)` represents the exact
same KV sequence as contiguous array `contig : Nat → KVEntry` on `[0, len)`. -/
def RepresentsContiguous (pool : KVPool) (pt : PageTable) (blockSize len : Nat)
    (contig : Nat → KVEntry) : Prop :=
  ∀ pos < len, pagedRead pool pt blockSize pos = contig pos

/-- **Copy-on-Write Append Preservation**: Appending a new token `entry` at position
`len` into a freshly allocated physical slot `(pt (len / B), len % B)` — where that
physical block is not aliased to any earlier logical block `pos / B < len / B` —
preserves all earlier tokens `[0, len)` and extends `RepresentsContiguous` to `len + 1`. -/
theorem represents_cow_append {pool : KVPool} {pt : PageTable}
    {blockSize len : Nat} {contig : Nat → KVEntry}
    (hrep : RepresentsContiguous pool pt blockSize len contig)
    (hno_alias : ∀ pos < len,
      pt (pos / blockSize) = pt (len / blockSize) → pos / blockSize = len / blockSize)
    (entry : KVEntry) :
    let phys := pt (len / blockSize)
    let off := len % blockSize
    let pool' := writeBlockSlot pool phys off entry
    let contig' := fun p => if p = len then entry else contig p
    RepresentsContiguous pool' pt blockSize (len + 1) contig' := by
  intro phys off pool' contig' pos hpos
  by_cases heq : pos = len
  · subst heq
    simp only [pagedRead, pool', contig', phys, off, ↓reduceIte, writeBlockSlot_self]
  · have hlt : pos < len := by omega
    simp only [contig', heq, ↓reduceIte]
    unfold pagedRead pool' writeBlockSlot
    have hnot : ¬ (pt (pos / blockSize) = phys ∧ pos % blockSize = off) := by
      intro ⟨hp, ho⟩
      have hdiv : pos / blockSize = len / blockSize := hno_alias pos hlt hp
      have hpos_eq : pos = blockSize * (pos / blockSize) + pos % blockSize :=
        (Nat.div_add_mod pos blockSize).symm
      have hlen_eq : len = blockSize * (len / blockSize) + len % blockSize :=
        (Nat.div_add_mod len blockSize).symm
      have : pos = len := by rw [hpos_eq, hlen_eq, hdiv, ho]
      exact heq this
    simp only [hnot, ↓reduceIte]
    exact hrep pos hlt

/-! ### 2. Canonical 16-Token Tile Gathering & Power-of-Two Online Attention -/

/-- Gather a fixed-size `tileWidth`-token logical tile starting at `tileStart`
from any KV accessor `readKV : Nat → KVEntry`, padding out-of-range positions
`pos ≥ curLen` with `none` (exact causal mask). -/
def gatherTile (readKV : Nat → KVEntry) (curLen tileStart tileWidth : Nat) :
    List (Option KVEntry) :=
  (List.range tileWidth).map fun k =>
    if tileStart + k < curLen then some (readKV (tileStart + k)) else none

theorem gatherTile_eq_of_eq {r₁ r₂ : Nat → KVEntry} {curLen tileStart tileWidth : Nat}
    (h : ∀ pos < curLen, r₁ pos = r₂ pos) :
    gatherTile r₁ curLen tileStart tileWidth =
    gatherTile r₂ curLen tileStart tileWidth := by
  unfold gatherTile
  apply List.map_congr_left
  intro k _
  by_cases hlt : tileStart + k < curLen
  · simp [hlt, h (tileStart + k) hlt]
  · simp [hlt]

/-- **Fragmented Paged Tile Equivalence**: For ANY `blockSize > 0` and ANY valid page
table `pt`, gathering a 16-token KV tile through `pagedRead` yields the exact same
list of bit-level `KVEntry` records as contiguous storage. -/
theorem gatherTile_paged_eq_contiguous {pool : KVPool} {pt : PageTable}
    {blockSize curLen tileStart tileWidth : Nat} {contig : Nat → KVEntry}
    (hrep : RepresentsContiguous pool pt blockSize curLen contig) :
    gatherTile (pagedRead pool pt blockSize) curLen tileStart tileWidth =
    gatherTile contig curLen tileStart tileWidth :=
  gatherTile_eq_of_eq hrep

/-- Canonical tile-level state for Power-of-Two Online FlashAttention over a query `q`:
- `runExp`: running integer base-2 maximum exponent (`k = ⌊max(score · log₂ e)⌋`)
- `denom`: scaled softmax denominator (`binary32` bits)
- `acc`: scaled output vector across head dimension `hd` (`List Nat` of `binary32` bits)
-/
structure OnlineAttnState where
  initialized : Bool
  runExp : Int
  denom : Nat
  acc : List Nat
  deriving DecidableEq, Repr

/-- Parameterized single-tile transition of canonical Power-of-Two Online FlashAttention.
Abstracts the exact intra-tile score/exp2/tree16/V-accumulation step `tileEval q tile`
while keeping the inter-tile integer-exponent power-of-two rescaling exact. -/
def onlineTileMerge (scalePow2 : Nat → Nat → Nat) (fadd32 : Nat → Nat → Nat)
    (st : OnlineAttnState) (tileExp : Int) (tileDenom : Nat) (tileOut : List Nat) :
    OnlineAttnState :=
  if !st.initialized then
    { initialized := true, runExp := tileExp, denom := tileDenom, acc := tileOut }
  else if st.runExp < tileExp then
    let sh := (tileExp - st.runExp).toNat
    { initialized := true,
      runExp := tileExp,
      denom := fadd32 (scalePow2 st.denom sh) tileDenom,
      acc := (st.acc.zip tileOut).map fun p => fadd32 (scalePow2 p.1 sh) p.2 }
  else
    let sh := (st.runExp - tileExp).toNat
    { initialized := true,
      runExp := st.runExp,
      denom := fadd32 st.denom (scalePow2 tileDenom sh),
      acc := (st.acc.zip tileOut).map fun p => fadd32 p.1 (scalePow2 p.2 sh) }

/-- Canonical tile fold computing the final `(runExp, denom, acc)` state. -/
def canonicalCausalAttnState
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 : Nat → Nat → Nat)
    (q : List Nat) (readKV : Nat → KVEntry)
    (curLen tileWidth : Nat) : OnlineAttnState :=
  let numTiles := (curLen + tileWidth - 1) / tileWidth
  let init : OnlineAttnState := { initialized := false, runExp := 0, denom := 0, acc := [] }
  (List.range numTiles).foldl (fun st tIdx =>
    let tile := gatherTile readKV curLen (tIdx * tileWidth) tileWidth
    let (ce, csum, tout) := tileEval q tile
    onlineTileMerge scalePow2 fadd32 st ce csum tout) init

/-- Canonical causal attention over `numTiles` tiles of width `tileWidth` (e.g. `16`),
reading KV entries through `readKV`. -/
def canonicalCausalAttn
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 fmul32 fdiv32 : Nat → Nat → Nat)
    (q : List Nat) (readKV : Nat → KVEntry)
    (curLen tileWidth : Nat) : List Nat :=
  let finalSt := canonicalCausalAttnState tileEval scalePow2 fadd32 q readKV curLen tileWidth
  let invDenom := fdiv32 0x3f800000 finalSt.denom
  finalSt.acc.map fun a => fmul32 a invDenom

/-- **PagedAttention == Contiguous Attention (Bit-for-Bit)**:
For arbitrary sequence length `curLen`, arbitrary KV page size `blockSize`, arbitrary
attention tile width `tileWidth` (e.g. 16), and ANY valid page table `pt` (even
completely shuffled / reverse-ordered / fragmented across physical memory),
PagedAttention produces the **exact same IEEE-754 output bit vector** as contiguous
unpaged causal attention! -/
theorem pagedPow2Attn_eq_contiguous
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 fmul32 fdiv32 : Nat → Nat → Nat)
    (q : List Nat) {pool : KVPool} {pt : PageTable}
    {blockSize curLen tileWidth : Nat} {contig : Nat → KVEntry}
    (hrep : RepresentsContiguous pool pt blockSize curLen contig) :
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      q (pagedRead pool pt blockSize) curLen tileWidth =
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      q contig curLen tileWidth := by
  have hst :
      canonicalCausalAttnState tileEval scalePow2 fadd32 q (pagedRead pool pt blockSize) curLen tileWidth =
      canonicalCausalAttnState tileEval scalePow2 fadd32 q contig curLen tileWidth := by
    unfold canonicalCausalAttnState
    have hfold : ∀ (ts : List Nat) (st : OnlineAttnState),
        ts.foldl (fun st tIdx =>
          let tile := gatherTile (pagedRead pool pt blockSize) curLen (tIdx * tileWidth) tileWidth
          let (ce, csum, tout) := tileEval q tile
          onlineTileMerge scalePow2 fadd32 st ce csum tout) st =
        ts.foldl (fun st tIdx =>
          let tile := gatherTile contig curLen (tIdx * tileWidth) tileWidth
          let (ce, csum, tout) := tileEval q tile
          onlineTileMerge scalePow2 fadd32 st ce csum tout) st := by
      intro ts
      induction ts with
      | nil => intro st; rfl
      | cons tIdx rest ih =>
        intro st
        simp only [List.foldl_cons]
        rw [gatherTile_paged_eq_contiguous hrep]
        exact ih _
    exact hfold _ _
  unfold canonicalCausalAttn
  rw [hst]

/-! ### 3. Prefix-Cached KV-Block Sharing & Copy-on-Write Safety -/

/-- Two sequences `pt₁` and `pt₂` share a cached prompt prefix of `prefixBlocks`
physical blocks, with all suffix blocks disjoint from each other's prefix/suffix. -/
def SharesPrefix (pt₁ pt₂ : PageTable) (prefixBlocks : Nat) : Prop :=
  ∀ b < prefixBlocks, pt₁ b = pt₂ b

/-- **Prefix-Sharing Equivalence (`prefixShare_eq_unshared`)**:
If request `r₁` shares its first `prefixBlocks` physical KV blocks with other requests
while mapping its own contiguous prompt+decode sequence `contig₁`, its PagedAttention
output is bit-identical to unshared private contiguous attention. -/
theorem prefixShare_eq_unshared
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 fmul32 fdiv32 : Nat → Nat → Nat)
    (q : List Nat) {pool : KVPool} {pt₁ pt₂ : PageTable}
    {blockSize prefixBlocks curLen tileWidth : Nat}
    {contig₁ : Nat → KVEntry}
    (_hshare : SharesPrefix pt₁ pt₂ prefixBlocks)
    (hrep₁ : RepresentsContiguous pool pt₁ blockSize curLen contig₁) :
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      q (pagedRead pool pt₁ blockSize) curLen tileWidth =
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      q contig₁ curLen tileWidth :=
  pagedPow2Attn_eq_contiguous tileEval scalePow2 fadd32 fmul32 fdiv32 q hrep₁

/-- **Copy-on-Write Concurrent Mutation Safety (`prefixShare_after_cow_append`)**:
When request `r₂` (which shares `P` prefix physical blocks with `r₁`) appends a new
divergent token into a private physical page `phys₂` disjoint from all physical pages
referenced by `r₁`, `r₁`'s PagedAttention output is **bit-for-bit unchanged**! -/
theorem prefixShare_after_cow_append
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 fmul32 fdiv32 : Nat → Nat → Nat)
    (q : List Nat) {pool : KVPool} {pt₁ : PageTable}
    {blockSize curLen tileWidth phys₂ off₂ : Nat}
    (entry₂ : KVEntry)
    (hdisj : ∀ pos < curLen, pt₁ (pos / blockSize) ≠ phys₂) :
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      q (pagedRead (writeBlockSlot pool phys₂ off₂ entry₂) pt₁ blockSize) curLen tileWidth =
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      q (pagedRead pool pt₁ blockSize) curLen tileWidth := by
  have hrep : RepresentsContiguous (writeBlockSlot pool phys₂ off₂ entry₂) pt₁ blockSize curLen
      (pagedRead pool pt₁ blockSize) :=
    pagedRead_write_disjoint pool pt₁ blockSize curLen phys₂ off₂ entry₂ hdisj
  exact pagedPow2Attn_eq_contiguous tileEval scalePow2 fadd32 fmul32 fdiv32 q hrep

/-- **Exact Physical KV-Block Memory Conservation (`prefixCache_block_savings`)**:
`R` concurrent requests sharing a cached prompt prefix of `P` blocks and diverging
for `D` private decode blocks require `P + R * D` physical blocks instead of
`R * (P + D)` — saving exactly `(R - 1) * P` blocks (strictly fewer whenever
`R ≥ 2` and `P ≥ 1`) with **zero bit differences**. -/
theorem prefixCache_block_savings (R P D : Nat) (hR : 2 ≤ R) (hP : 1 ≤ P) :
    (P + R * D) + (R - 1) * P = R * (P + D) ∧ P + R * D < R * (P + D) := by
  have h1 : (P + R * D) + (R - 1) * P = R * (P + D) := by
    have hRP : P + (R - 1) * P = R * P := by
      calc P + (R - 1) * P = 1 * P + (R - 1) * P := by rw [Nat.one_mul]
        _ = (1 + (R - 1)) * P := by rw [← Nat.add_mul]
        _ = R * P := by rw [show 1 + (R - 1) = R by omega]
    calc (P + R * D) + (R - 1) * P = (P + (R - 1) * P) + R * D := by ac_rfl
      _ = R * P + R * D := by rw [hRP]
      _ = R * (P + D) := by rw [← Nat.mul_add]
  have hpos : 0 < (R - 1) * P := Nat.mul_pos (by omega) (by omega)
  exact ⟨h1, by omega⟩

/-! ### 4. Concurrent Paged Batch Invariance -/

/-- A single inference request in a continuous-batching scheduler. -/
structure PagedRequest where
  q : List Nat
  pt : PageTable
  curLen : Nat

/-- Batch evaluation of concurrent paged requests sharing a single physical KV pool. -/
def evalPagedBatch
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 fmul32 fdiv32 : Nat → Nat → Nat)
    (pool : KVPool) (blockSize tileWidth : Nat) (reqs : List PagedRequest) :
    List (List Nat) :=
  reqs.map fun r =>
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      r.q (pagedRead pool r.pt blockSize) r.curLen tileWidth

/-- **Batch & Schedule Invariance (`pagedBatch_independent`)**:
Every request `i` in a concurrent paged batch produces the exact same bit vector as
isolated `B = 1` execution, independent of batch size, sibling prompts, or prefix
sharing among other requests. -/
theorem pagedBatch_independent
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 fmul32 fdiv32 : Nat → Nat → Nat)
    (pool : KVPool) (blockSize tileWidth : Nat) (reqs : List PagedRequest)
    (i : Nat) (hi : i < reqs.length) :
    (evalPagedBatch tileEval scalePow2 fadd32 fmul32 fdiv32 pool blockSize tileWidth reqs)[i]'(by
      simp [evalPagedBatch, hi]) =
    canonicalCausalAttn tileEval scalePow2 fadd32 fmul32 fdiv32
      (reqs[i]'hi).q (pagedRead pool (reqs[i]'hi).pt blockSize) (reqs[i]'hi).curLen tileWidth := by
  simp [evalPagedBatch]

theorem pagedBatch_reverse_eq
    (tileEval : List Nat → List (Option KVEntry) → Int × Nat × List Nat)
    (scalePow2 : Nat → Nat → Nat) (fadd32 fmul32 fdiv32 : Nat → Nat → Nat)
    (pool : KVPool) (blockSize tileWidth : Nat) (reqs : List PagedRequest) :
    evalPagedBatch tileEval scalePow2 fadd32 fmul32 fdiv32 pool blockSize tileWidth reqs.reverse =
    (evalPagedBatch tileEval scalePow2 fadd32 fmul32 fdiv32 pool blockSize tileWidth reqs).reverse := by
  simp [evalPagedBatch, List.map_reverse]

/-! ### 5. Negative Result: Non-Canonical Split-KV / FlashDecoding Drift Counterexample -/

/-- **Split-KV / FlashDecoding Non-Canonical Merge Drift Counterexample**:
When three equal-exponent KV pages contribute partial weighted outputs
`[2^24, 1.0f, 1.0f]` (`[0x4b800000, 0x3f800000, 0x3f800000]`):
- Canonical logical-tile order `((p₀ + p₁) + p₂)` yields `0x4b800000` (`2^24`),
- Worker-parallel Split-KV tree order `(p₀ + (p₁ + p₂))` yields `0x4b800001` (`2^24 + 2`).
Thus, bit-exact PagedAttention MUST reduce physical KV pages in canonical logical tile order
rather than arbitrary worker completion order! -/
theorem splitKV_order_drift_counterexample :
    let p0 := 0x4b800000 -- 2^24
    let p1 := 0x3f800000 -- 1.0f
    let p2 := 0x3f800000 -- 1.0f
    let canonical := IEEE754.fadd .binary32 .rn qnan32 (IEEE754.fadd .binary32 .rn qnan32 p0 p1) p2
    let splitKV   := IEEE754.fadd .binary32 .rn qnan32 p0 (IEEE754.fadd .binary32 .rn qnan32 p1 p2)
    canonical = 0x4b800000 ∧ splitKV = 0x4b800001 ∧ canonical ≠ splitKV :=
  AsIf.LayerNorm.var_order_drift_counterexample

end AsIf.PagedAttention
