import AsIf.Float.IEEE754

/-!
The two final binary32 operations of the compensated reciprocal root.
First round an exact correction on the product grid (units of 2⁻²⁹⁸),
then evaluate the final FMA in nearest-even mode. With a positive
finite seed the result is monotone in that correction. The ordering
identifies the two zeros and includes both infinities.
-/

namespace AsIf.RootAffine

open IEEE754
open Fused (Exact negative read)
open Ordered (word signed integer top rounded)

abbrev F := Format.binary32
def nan : Nat := 0x7fc00000

/-- The sign argument of the first rounding matters only at exact zero. -/
def finish (g : Nat) (m : RMode) (v : Int) (z : Bool) : Nat :=
  fma F .rn nan g (writeMode F m nan (.finite v z)) g

private theorem mag_mono (m : RMode) (s : Bool) {x y : Nat} (h : x ≤ y) :
    roundMag F m s (2^149) x ≤ roundMag F m s (2^149) y := by
  have dn : downD F (2^149) x ≤ downD F (2^149) y := by
    obtain ⟨hi, a⟩ := downD_correct F (2^149) x
    have b := (downD_correct F (2^149) y).2
    apply Nat.le_of_not_gt
    intro lt
    have lim := Nat.lt_of_lt_of_le lt hi
    exact Nat.lt_irrefl _ ((b _ lim).mpr (Nat.le_trans ((a _ lim).mp lt) h))
  have up : upD F (2^149) x ≤ upD F (2^149) y := by
    obtain ⟨hi, a⟩ := upD_correct F (by decide : 0 < 2^149) x
    have b := (upD_correct F (by decide : 0 < 2^149) y).2
    apply Nat.le_of_not_gt
    intro lt
    have lim := Nat.lt_of_lt_of_le lt hi
    exact Nat.lt_irrefl _ ((b _ lim).mpr (Nat.lt_of_lt_of_le ((a _ lim).mp lt) h))
  cases m
  · exact Grid.round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ h)
  · cases s <;> assumption
  · cases s <;> assumption
  · exact dn

private theorem write_mono (m : RMode) {x y : Int} (zx zy : Bool) (h : x ≤ y) :
    word F (writeMode F m nan (.finite x zx)) ≤ word F (writeMode F m nan (.finite y zy)) := by
  rw [writeMode, writeMode, Ordered.word_pack F _ (roundMag_bound F _ _ (by decide) _),
    Ordered.word_pack F _ (roundMag_bound F _ _ (by decide) _)]
  have zero (s : Bool) : roundMag F m s (2^149) 0 = 0 := by
    cases m <;> cases s <;> decide +kernel
  unfold signed
  cases sx : negative x zx <;> cases sy : negative y zy <;>
    simp only [negative, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at sx sy
  · have := mag_mono m false (show x.natAbs ≤ y.natAbs by omega)
    exact Nat.add_le_add_left this _
  · have x0 : x = 0 := by omega
    have y0 : y = 0 := by omega
    rw [x0, y0]
    change Ordered.zero F + roundMag F m false (2^149) 0 ≤
      Ordered.zero F - roundMag F m true (2^149) 0
    rw [zero, zero]
    exact Nat.le_refl _
  · exact Nat.le_trans (Nat.sub_le ..) (Nat.le_add_right ..)
  · exact Nat.sub_le_sub_left (mag_mono m true (show y.natAbs ≤ x.natAbs by omega)) _

private def finalKey (G : Int) (k : Nat) : Nat :=
  if k = 1 then 1 else if k = top F then top F
  else rounded F (2^149) (G * integer F k + G * 2^149)

private theorem final_mono {G : Int} (hp : 0 < G) {i j : Nat}
    (lo : 1 ≤ i) (hi : j ≤ top F) (h : i ≤ j) :
    finalKey G i ≤ finalKey G j := by
  have step := Int.mul_le_mul_of_nonneg_left (Ordered.integer_mono F h) (Int.le_of_lt hp)
  have le := Ordered.rounded_mono F (by decide : 0 < 2^149) (Int.add_le_add_right step (G*2^149))
  have range (k : Nat) := Ordered.rounded_range F (by decide : 0 < 2^149)
    (G * integer F k + G * 2^149)
  have := range i
  have := range j
  unfold finalKey
  split <;> split <;> repeat' first | omega | split

private theorem final_word {g u : Nat} {G : Int} (hg : read F g = .finite G false)
    (hp : 0 < G) (hu : u < 2*F.sign) (pos : 1 ≤ word F u) :
    word F (fma F .rn nan g u g) = finalKey G (word F u) := by
  have sign : negative G false = false := by simp [negative, Int.not_lt.mpr (Int.le_of_lt hp)]
  rw [fma]
  simp only [Bool.false_eq_true, ↓reduceIte, hg, Ordered.read_eq hu, Nat.ne_of_gt pos]
  unfold finalKey
  split
  · simp only [Exact.mul, Int.ne_of_gt hp, ↓reduceIte, sign, Exact.scale, addExact, writeMode]
    decide +kernel
  · split
    · simp only [Exact.mul, Int.ne_of_gt hp, ↓reduceIte, sign, Exact.scale, addExact, writeMode]
      decide +kernel
    · simp only [Exact.mul, Exact.scale, addExact]
      exact Ordered.word_write (f := F) (nan := nan) (by decide) (.finite _ _)

private theorem write_range (m : RMode) (v : Int) (z : Bool) :
    let u := writeMode F m nan (.finite v z)
    u < 2*F.sign ∧ 1 ≤ word F u ∧ word F u ≤ top F := by
  intro u
  have h := roundMag_bound F m (negative v z) (by decide : 0 < 2^F.q) v.natAbs
  refine ⟨?_, ?_, Ordered.word_bound ..⟩
  · have := F.room
    rw [show u = F.pack _ _ from rfl, Format.pack]
    split <;> omega
  · rw [show u = F.pack _ _ from rfl, Ordered.word_pack _ _ h]
    unfold signed Ordered.zero
    split <;> omega

theorem finish_mono {g : Nat} {G : Int} (hg : read F g = .finite G false)
    (hp : 0 < G) (m : RMode) {x y : Int} (zx zy : Bool) (h : x ≤ y) :
    word F (finish g m x zx) ≤ word F (finish g m y zy) := by
  obtain ⟨bx, lo, _⟩ := write_range m x zx
  obtain ⟨by', pos, hi⟩ := write_range m y zy
  rw [finish, finish, final_word hg hp bx lo, final_word hg hp by' pos]
  exact final_mono hp lo hi (write_mono m zx zy h)

end AsIf.RootAffine
