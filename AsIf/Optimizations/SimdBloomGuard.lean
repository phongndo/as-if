import AsIf.Float.IEEE754

/-!
Models of three steps in `kernels/x86_64/math_core_avx512.h`: patching lanes, a
two-hash filter and a table lookup split across registers. They are statements
about natural numbers and lists, not about the intrinsics.
-/

namespace AsIf.SimdBloomGuard

/-! ### Patched lanes -/

/-- Use `spec` in the lanes that `slowMask` selects and `fast` in the others. -/
def simdMaskedEval (fast spec : Nat → Nat) (slowMask : Nat → Bool)
    (lanes : List Nat) : List Nat :=
  lanes.map fun x => if slowMask x then spec x else fast x

/-- The patched result is `spec` in every lane, provided `fast` equals `spec` on
every input the mask does not select. That hypothesis is not proved here. -/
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

/-! ### Two-hash filter -/

/-- Set the bit `h x` for every `x` in `H`. -/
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

/-- Both hash bits of `x` are set. -/
def bloom2Hit (h1 h2 : Nat → Nat) (H : List Nat) (x : Nat) : Bool :=
  (bloomBits h1 H).testBit (h1 x) && (bloomBits h2 H).testBit (h2 x)

/-- Every member of `H` hits, for any two hash functions. -/
theorem bloom2_no_false_negatives (h1 h2 : Nat → Nat) (H : List Nat) (x : Nat)
    (hmem : x ∈ H) :
    bloom2Hit h1 h2 H x = true := by
  unfold bloom2Hit
  rw [testBit_bloomBits_of_mem h1 H x hmem, testBit_bloomBits_of_mem h2 H x hmem]
  rfl

/-! ### Split table -/

/-- Pick entry `j % 32` of the low or the high half by bit 5 of `j`. -/
def vlut64 (tbl : Nat → Nat) (j : Nat) : Nat :=
  let lo := tbl (j % 32)
  let hi := tbl (32 + (j % 32))
  if (j &&& 32) != 0 then hi else lo

private theorem bit5_eq_ge32 : ∀ j : Fin 64, ((j.val &&& 32) != 0) = decide (32 ≤ j.val) := by
  decide

/-- The split lookup returns entry `j` for `j < 64`. -/
theorem lut64_split32_eq (tbl : Nat → Nat) (j : Nat) (hj : j < 64) :
    vlut64 tbl j = tbl j := by
  unfold vlut64
  rw [bit5_eq_ge32 ⟨j, hj⟩]
  by_cases h32 : 32 ≤ j
  · simp only [h32, decide_true, ↓reduceIte]
    congr 1; omega
  · simp only [h32, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1; omega

/-! ### Bit index -/

/-- Bit `p % 32` of word `p / 32` is bit `p` of the whole mask. -/
theorem bloom256_word_bit_eq (mask p : Nat) :
    ((mask >>> (32 * (p / 32))) % 2 ^ 32).testBit (p % 32) = mask.testBit p := by
  have hlt : p % 32 < 32 := Nat.mod_lt p (by decide)
  simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and, Nat.testBit_shiftRight]
  congr 1
  omega

end AsIf.SimdBloomGuard
