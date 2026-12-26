import AsIfReal.AlignedWord
import AsIfReal.WindowDigits
import AsIfReal.ReductionSlice

/-!
# Replacing the table in both word programs

The product observation model allows any replacement, including changes
to the two limbs that straddle a load. This proof runs the load and splice
loops with a variable array. Only its length and the mapping between
integers and ten big-endian limbs are fixed.
-/

namespace AsIfReal.ReductionBounds

open AsIf AsIf.MathCore
open AsIfReal.WindowProbes (slice)

set_option exponentiation.threshold 600

def table (t : ℕ) : List W :=
  (List.range 10).map fun k => BitVec.ofNat 32 (t / 2^(288-32*k))

theorem literal : table BesselJ.Run.TT = ASIF_TWO_OVER_PI_WORDS := by decide +kernel

private theorem digit (t k : ℕ) (hk : k < 10) :
    (table t).getD k 0 = BitVec.ofNat 32 (t / 2^(288-32*k)) := by
  rw [table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem word_at {n E k : ℕ} (t : ℕ) (h : Entry n E) (hk : k < n) :
    (pieces splice n (index E) (table t)).getD k 0 =
      BitVec.ofNat 32 (t / 2^(408-E-32*k)) := by
  rw [limb _ h hk]
  unfold Entry at h
  let j := (E-120)/32+k
  have small : j+1 < 10 := by unfold j; omega
  have off := offset_value E
  have hs : (offset E).toNat < 32 := by omega
  have same : 288 - 32*j = 288 - 32*(j+1) + 32 := by omega
  rw [digit t j (by omega), digit t _ small, same, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      aligned_word _ _ hs, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have eq : 288-32*(j+1)+(32-(offset E).toNat) = 408-E-32*k := by unfold j; omega
  rw [eq]

private theorem narrow (t shift width k : ℕ) (fit : k + 32 ≤ width) :
    BitVec.ofNat 32 (slice t shift width / 2^k) =
      BitVec.ofNat 32 (t / 2^(shift+k)) := by
  have fac : 2^width = (2^k : ℕ) * 2^(width-k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, slice, fac, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 32 ≤ width-k by omega)),
      Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem words_eq {n E : ℕ} (t : ℕ) (h : Entry n E)
    (xs : List W) (len : xs.length = n)
    (words : ∀ k < n, xs.getD k 0 =
      BitVec.ofNat 32 (slice t (440-32*n-E) (32*n) / 2^(32*(n-1-k)))) :
    pieces splice n (index E) (table t) = xs := by
  refine List.ext_getElem ((array_lengths n _ _).2.trans len.symm) ?_
  intro k l r
  have hk : k < n := r.trans_eq len
  have eq1 := word_at t h hk
  have eq2 := words k hk
  unfold Entry at h
  rw [narrow _ _ _ _ (by omega),
      show 440-32*n-E+32*(n-1-k) = 408-E-32*k by omega] at eq2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l] at eq1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r] at eq2
  exact eq1.trans eq2.symm

theorem trig_load (t : ℕ) {E : ℕ} (h : Entry 4 E) :
    pieces splice 4 (index E) (table t) = Trig.Reduce.words4 (slice t (312-E) 128) := by
  apply words_eq t h _ rfl
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · simp [Trig.Reduce.words4]

theorem bessel_load (t : ℕ) {E : ℕ} (h : Entry 5 E) :
    pieces splice 5 (index E) (table t) = BesselJ.Run.words5 (slice t (280-E) 160) := by
  apply words_eq t h _ rfl
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [BesselJ.Run.words5]

end AsIfReal.ReductionBounds
