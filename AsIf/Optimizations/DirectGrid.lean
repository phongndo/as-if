import AsIf.Optimizations.RootReduction
import AsIf.Optimizations.RootError

/-!
Interface between the reduced reciprocal-root arithmetic and the word
oracle. A reduced input x = A·2⁻²³ lies in [1,4). Its binary32 spacing
doubles at 2. Seed G and result Z have units of 2⁻²⁵. The endpoints
1/2 and 1 are included. Comparing the cuts strictly inside this range
suffices because the full oracle independently proves its range.
-/

namespace AsIf.DirectGrid

open Format RootReduction
open RootError (U)

local notation "N" => (0x800000 : Nat)
local notation "V" => Grid.value N
local notation "offset" => (0x3e800000 : Nat)

/-- Admissible input coefficients in units of 2⁻²³. -/
def Valid (A : Nat) : Prop :=
  2^23 ≤ A ∧ A < 2^25 ∧ (2^24 ≤ A → 2 ∣ A)

/-- Integer form of the squared relative seed bound with radius B·2⁻²⁴.
The input numerator in units of 2⁻²⁵ is 4A. -/
def Seed (A G B : Nat) : Prop :=
  (2^24-B)^2 * 4 * 2^25 ≤ G*G*(4*A) ∧ G*G*(4*A) ≤ (2^24+B)^2 * 4 * 2^25

theorem seed_iff (A G B : Nat) (hB : B ≤ 2^24) :
    let x := (A : Rat)/2^23
    let g := (G : Rat)/2^25
    Seed A G B ↔ (1-(B : Rat)*U)^2 ≤ x*g*g ∧ x*g*g ≤ (1+(B : Rat)*U)^2 := by
  have h := RootError.seed_iff (4*A) G B hB
  dsimp only at h ⊢
  rw [Seed, ← h]
  rw [show ((4*A : Nat) : Rat)/2^25 = (A : Rat)/2^23 by
    simp only [Rat.natCast_mul, Rat.natCast_ofNat]
    grind]

theorem Seed.pos {A G B : Nat} (h : Seed A G B) (hB : B < 2^24) : 0 < G := by
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (n := 2)
    (show 0 < 2^24-B by omega)) (by decide : 0 < 4)) (by decide : 0 < 2^25)
  have := Nat.lt_of_lt_of_le pos h.1
  by_cases z : G = 0
  · simp [z] at this
  · omega

/-- The result belongs to the grid and passes every inward midpoint cut.
The full binary32 grid has no reciprocal-root ties on positive finite inputs. -/
def Correct (A : Nat) (Z : Int) : Prop :=
  ∃ k : Nat, 2^23 ≤ k ∧ k ≤ 2^24 ∧ Z = ↑(2*k) ∧
    ∀ j : Nat, 2^23 ≤ j → j < 2^24 →
      (j < k ↔ A*(2*j+1)*(2*j+1) < 2^73)

theorem Correct.range {A : Nat} {Z : Int} (h : Correct A Z) :
    1/2 ≤ (Z : Rat)/2^25 ∧ (Z : Rat)/2^25 ≤ 1 := by
  obtain ⟨k, lo, hi, rfl, _⟩ := h
  have l := Rat.natCast_le_natCast.mpr lo
  have u := Rat.natCast_le_natCast.mpr hi
  simp only [Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at l u ⊢
  grind

theorem Correct.cut {A : Nat} {Z : Int} (h : Correct A Z) {j : Nat}
    (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    let m := ((2*j+1 : Nat) : Rat)/2^25
    (j : Rat)*U < (Z : Rat)/2^25 ↔ (A : Rat)/2^23*m*m < 1 := by
  obtain ⟨k, _, _, rfl, cuts⟩ := h
  have cmp := cuts j hj hj'
  rw [← Rat.natCast_lt_natCast, ← Rat.natCast_lt_natCast] at cmp
  simp only [Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, U] at cmp ⊢
  grind

/-- Decode a reduced positive binary32 word into the A coordinate. -/
def coefficient (a : Nat) : Nat :=
  if a < 0x40000000 then a - 0x3f000000 else 2*(a - 0x3f800000)

/-- Encode the result coordinate. The endpoint 1 has the same formula
as the previous binade. -/
def word (Z : Int) : Nat := offset + Z.toNat / 2

theorem coefficient_valid {a : Nat} (lo : 0x3f800000 ≤ a) (hi : a < 0x40800000) :
    Valid (coefficient a) := by
  unfold Valid coefficient
  split <;> omega

theorem coefficient_value {a : Nat} (lo : 0x3f800000 ≤ a) (hi : a < 0x40800000) :
    V a = coefficient a * 2^126 := by
  unfold Grid.value Grid.spacing coefficient
  rw [ite_eq_right (show a / N ≠ 0 by omega)]
  split
  · rw [show a / N - 1 = 126 by omega]
    omega
  · rw [show a / N - 1 = 127 by omega]
    omega

theorem word_value {k : Nat} (lo : 2^23 ≤ k) (hi : k ≤ 2^24) :
    V (offset+k) = k * 2^125 := by
  rcases Nat.lt_or_eq_of_le hi with lt | eq
  · unfold Grid.value Grid.spacing
    rw [show (offset+k)/N = 126 by omega, ite_eq_right (by decide : 126 ≠ 0)]
    omega
  · subst k
    decide +kernel

set_option exponentiation.threshold 512 in
private theorem side_iff {a j : Nat}
    (lo : 0x3f800000 ≤ a) (hi : a < 0x40800000) (hj : 2^23 ≤ j) (hj' : j < 2^24) :
    side a (offset+j) < target ↔ coefficient a*(2*j+1)*(2*j+1) < 2^73 := by
  have mid : V (offset+j) + V (offset+j+1) = (2*j+1) * 2^125 := by
    rw [Nat.add_assoc, word_value hj (Nat.le_of_lt hj'), word_value (by omega) hj']
    omega
  unfold side Grid.midpoint4
  rw [coefficient_value lo hi, mid, Nat.mul_pow, Nat.mul_mul_mul_comm,
    ← Nat.pow_mul, ← Nat.pow_add, Nat.pow_two, ← Nat.mul_assoc]
  change _ * 2^376 < 2^73 * 2^376 ↔ _
  exact Nat.mul_lt_mul_right (Nat.pow_pos (by decide))

/-- Equality to the independent bisection reference on the full grid. -/
theorem Correct.word_eq {a : Nat} {Z : Int} (h : Correct (coefficient a) Z)
    (lo : 0x3f800000 ≤ a) (hi : a < 0x40800000) : word Z = direct a := by
  obtain ⟨k, kl, kh, rfl, cuts⟩ := h
  have ref := direct_correct (Nat.lt_of_lt_of_le (by decide) lo)
    (Nat.lt_trans hi (by decide))
  have ⟨rl, rh⟩ := reduced_range lo hi ref.2.2.1 ref.2.2.2
  have agree (j : Nat) (hj : 2^23 ≤ j) (hj' : j < 2^24) :
      offset+j < direct a ↔ j < k :=
    ((ref.cut _).trans (side_iff lo hi hj hj')).trans (cuts j hj hj').symm
  unfold word
  by_cases small : offset+k < direct a
  · have := (agree k kl (by omega)).mp small
    omega
  by_cases large : direct a < offset+k
  · have := (agree (direct a-offset) (by omega) (by omega)).mpr (by omega)
    omega
  omega

/-- Apply the normalization and scalar exponent restoration theorems.
This includes positive subnormals. -/
theorem Correct.restore_eq {x : Nat} {Z : Int} (h : Correct (coefficient (reduce x)) Z)
    (pos : 0 < x) (fin : x < binary32.inf) : restore x (word Z) = direct x := by
  rw [h.word_eq (reduce_bounds x).1 (reduce_bounds x).2, direct_reduce pos fin]

/-- The normal-lane high-byte reduction and arithmetic-shift restoration. -/
theorem Correct.fast_eq {u : BitVec 32} {Z : Int}
    (h : Correct (coefficient (fastReduce u).toNat) Z)
    (normal : 0x800000 ≤ u.toNat) (fin : u.toNat < binary32.inf) :
    (fastRestore u (BitVec.ofNat 32 (word Z))).toNat = direct u.toNat := by
  have b := reduce_bounds u.toNat
  rw [← fast_reduce normal fin] at b
  have pos : 0 < (fastReduce u).toNat := by omega
  have hf : (fastReduce u).toNat < binary32.inf := Nat.lt_trans b.2 (by decide)
  have ok := direct_correct pos hf
  apply fast_transport normal fin
  rw [valid_iff pos hf, BitVec.toNat_ofNat, h.word_eq b.1 b.2]
  exact Nat.mod_eq_of_lt (Nat.lt_trans ok.2.1 (by decide))

end AsIf.DirectGrid
