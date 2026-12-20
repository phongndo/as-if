import AsIf.Float.IEEE754

/-!
Formally verified **SIMD Masked Fast-Path, Register-Resident LUT, and Bloom-Filter
Guard Semantics** (`AsIf.SimdBloomGuard`), backing the 16-wide AVX-512 pure-FP32
0-ULP math library (`kernels/x86_64/math_core_avx512.h`):

1. **`simdPatch_lane_eq`**: Proves that computing a 16-lane SIMD fast path and
   selectively patching ONLY the lanes flagged by `slowMask` (edges, subnormals,
   huge angles, or Bloom filter hits) with the exact scalar `spec` produces bit-for-bit
   identical results to `spec` on EVERY lane (`i < 16`).
2. **`bloom2_no_false_negatives`**: Proves that a 2-probe bitset Bloom filter
   constructed over any finite set of CEGIS hard points `H` has **zero false
   negatives** (`x ∈ H → bloomHit H x = true`), guaranteeing every hard point
   is routed to exact table lookup.
3. **`lut64_split32_eq`**: Proves that our 3-instruction 4-ZMM register-resident
   64-entry LUT lookup (`VPERMT2PS` low 32 + `VPERMT2PS` high 32 + `bit 5` blend)
   equals `tbl[j]` for ALL `j < 64`.
4. **`bloom256_word_bit_eq`**: Proves that our single-cycle `VPERMD` + `VPSRLVD`
   256-bit Bloom probe (`word = p / 32`, `bit = p % 32`) tests the exact bit `p`
   for ALL `p < 256`.
-/

namespace AsIf.SimdBloomGuard

/-! ### 1. Masked SIMD Fast-Path + Scalar Patch Equivalence -/

/-- Models 16-lane AVX-512 execution: compute `fast` on all lanes, then patch
any lane where `slowMask lane = true` using the exact scalar oracle `spec`. -/
def simdMaskedEval (fast spec : Nat → Nat) (slowMask : Nat → Bool)
    (lanes : List Nat) : List Nat :=
  lanes.map fun x => if slowMask x then spec x else fast x

/-- **Lane-Wise Exactness Theorem (`simdPatch_lane_eq`)**:
If `fast x = spec x` whenever `slowMask x = false`, then `simdMaskedEval` equals
`lanes.map spec` bit-for-bit across ALL lanes! -/
theorem simdPatch_lane_eq (fast spec : Nat → Nat) (slowMask : Nat → Bool)
    (hfast : ∀ x, slowMask x = false → fast x = spec x)
    (lanes : List Nat) :
    simdMaskedEval fast spec slowMask lanes = lanes.map spec := by
  unfold simdMaskedEval
  induction lanes with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ih]
    congr 1
    cases hm : slowMask x with
    | true => rfl
    | false => exact hfast x hm

/-! ### 2. Two-Probe Bloom Filter Zero-False-Negative Soundness -/

/-- Exact bitset construction for a hash function `h : Nat → Nat` over hard points `H`. -/
def bloomBits (h : Nat → Nat) (H : List Nat) : Nat :=
  H.foldl (fun acc x => acc ||| (1 <<< h x)) 0

private theorem testBit_foldl_or_true (h : Nat → Nat) (H : List Nat) (acc b : Nat)
    (hacc : acc.testBit b = true) :
    (H.foldl (fun a x => a ||| (1 <<< h x)) acc).testBit b = true := by
  induction H generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Nat.testBit_or, hacc, Bool.true_or]

private theorem testBit_bloomBits_gen (h : Nat → Nat) (x : Nat) :
    ∀ (H : List Nat) (acc : Nat), x ∈ H →
      (H.foldl (fun a y => a ||| (1 <<< h y)) acc).testBit (h x) = true
  | [], _, hm => by cases hm
  | y :: ys, acc, hm => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htail
    · apply testBit_foldl_or_true
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp
    · exact testBit_bloomBits_gen h x ys _ htail

private theorem testBit_bloomBits_of_mem (h : Nat → Nat) (H : List Nat) (x : Nat)
    (hmem : x ∈ H) :
    (bloomBits h H).testBit (h x) = true :=
  testBit_bloomBits_gen h x H 0 hmem

/-- Two-probe Bloom filter query `bloom2Hit`. -/
def bloom2Hit (h1 h2 : Nat → Nat) (H : List Nat) (x : Nat) : Bool :=
  (bloomBits h1 H).testBit (h1 x) && (bloomBits h2 H).testBit (h2 x)

/-- **Zero False Negatives (`bloom2_no_false_negatives`)**:
Every CEGIS hard point `x ∈ H` triggers `bloom2Hit = true`, guaranteeing that no
hard point can ever slip past the AVX-512 Bloom guard. -/
theorem bloom2_no_false_negatives (h1 h2 : Nat → Nat) (H : List Nat) (x : Nat)
    (hmem : x ∈ H) :
    bloom2Hit h1 h2 H x = true := by
  unfold bloom2Hit
  rw [testBit_bloomBits_of_mem h1 H x hmem, testBit_bloomBits_of_mem h2 H x hmem]
  rfl

/-! ### 3. 3-Instruction Register-Resident 64-Entry LUT (`VPERMT2PS` + `VBLENDMPS`) -/

/-- Models `asif_vlut64_ps`: low 32-entry permute on `j % 32`, high 32-entry permute
on `j % 32`, blended by testing bit 5 (`(j &&& 32) != 0`). -/
def vlut64 (tbl : Nat → Nat) (j : Nat) : Nat :=
  let lo := tbl (j % 32)
  let hi := tbl (32 + (j % 32))
  if (j &&& 32) != 0 then hi else lo

private theorem bit5_eq_ge32 : ∀ j : Fin 64, ((j.val &&& 32) != 0) = decide (32 ≤ j.val) := by
  decide

/-- **64-Entry Register-LUT Exactness (`lut64_split32_eq`)**:
For ALL `0 ≤ j < 64`, `vlut64 tbl j = tbl j`. -/
theorem lut64_split32_eq (tbl : Nat → Nat) (j : Nat) (hj : j < 64) :
    vlut64 tbl j = tbl j := by
  unfold vlut64
  rw [bit5_eq_ge32 ⟨j, hj⟩]
  by_cases h32 : 32 ≤ j
  · simp only [h32, decide_true, ↓reduceIte]
    congr 1; omega
  · simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1; omega

/-! ### 4. Single-Cycle `VPERMD` + `VPSRLVD` 256-Bit Bloom Indexing -/

/-- **256-Bit Bloom Word/Bit Decomposition (`bloom256_word_bit_eq`)**:
Testing bit `p % 32` of word `p / 32` (`(mask / 2^(32 * (p / 32))) % 2^32`)
equals `mask.testBit p` for ALL `mask` and ALL `p`. -/
theorem bloom256_word_bit_eq (mask p : Nat) :
    ((mask >>> (32 * (p / 32))) % 2 ^ 32).testBit (p % 32) = mask.testBit p := by
  have hlt : p % 32 < 32 := Nat.mod_lt p (by decide)
  simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and, Nat.testBit_shiftRight]
  congr 1
  omega

end AsIf.SimdBloomGuard
