import AsIf.Optimizations.SoftmaxSpacing
import AsIf.Optimizations.SoftmaxPrefix

/-!
A strictly smaller finite filler of weight zero can move indices without
changing a serial sum. This lifts the two- and three-word witnesses to
arbitrary lengths and arbitrary feasible pairs of positions.
-/

namespace AsIf.SoftmaxArgmax.PeakTest

open Grid MathCore EFT.Lane

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {p z d : W} {n i k a : Nat} {xs : List W}

/-- A row with first logit maximum k and first probability maximum i. -/
def Example (p d : W) (n k i : Nat) : Prop :=
  ∃ xs : List W, xs.length = n ∧ Peak xs p ∧ first xs = k ∧
    serial xs p = d ∧ winner xs p = i

/-- −128 contributes zero for every peak in (-1,1]. -/
theorem filler (law : AntitoneExp) (hp : finite p) (low : -(2^149 : Int) < val p) :
    Realizes p 0xc3000000 0 := by
  let z : W := 0xc3000000
  have hz : finite z := by unfold finite z; decide
  have vz : val z = -(2^156 : Int) := by decide +kernel
  have lt : val z < val p := by omega
  refine ⟨hz, lt, ?_⟩
  have gap_bound : 0x42d00000 ≤ gap z p := by
    rw [gap_exact hz hp]
    have lower : 104 * 2^149 ≤ (val z - val p).natAbs := by omega
    exact Nat.le_trans (by decide +kernel : 0x42d00000 ≤ round F 1 (104 * 2^149))
      (round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ lower))
  have hn := nonpositive_sub hz hp (Int.le_of_lt lt)
  unfold gap at gap_bound
  rw [F_sign] at gap_bound
  have small : (fsub z p).toNat % 2^31 ≤ 0x7f800000 := by unfold Nonpositive at hn; omega
  have eq : shifted ((fsub z p).toNat % 2^31) = fsub z p := by
    apply BitVec.eq_of_toNat_eq
    rw [shifted, BitVec.toNat_ofNat]
    unfold Nonpositive at hn
    omega
  have le := law gap_bound small
  rw [eq, show as_if_expf_cr (shifted 0x42d00000) = 0 by decide +kernel] at le
  exact BitVec.eq_of_toNat_eq (Nat.le_antisymm le (Nat.zero_le _))

def move (a i : Nat) := if i < a then i else i+1

private theorem miss {test : W → Bool} (hz : test z = false) (left right : List W) :
    (left ++ z :: right).findIdx test = move left.length ((left ++ right).findIdx test) := by
  rw [List.findIdx_append, List.findIdx_append, List.findIdx_cons, hz]
  unfold move
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rw [ite_eq_right (by omega)]
    omega

theorem insert (law : AntitoneExp) (hz : Realizes p z 0) (e : Example p d n k i)
    (ha : a ≤ n) : Example p d (n+1) (move a k) (move a i) := by
  obtain ⟨xs, len, peak, first_eq, sum, win⟩ := e
  let left := xs.take a
  let right := xs.drop a
  have size : left.length = a := by simp [left, len, Nat.min_eq_left ha]
  have same : left ++ right = xs := List.take_append_drop a xs
  have valid : Peak (left ++ z :: right) p := by
    have old := peak
    rw [← same] at old
    constructor
    · have mem := old.1
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      exact mem.imp_right Or.inr
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with l | rfl | r
      · exact old.2 x (List.mem_append_left _ l)
      · exact ⟨hz.1, Int.le_of_lt hz.2.1⟩
      · exact old.2 x (List.mem_append_right _ r)
  have add : serial (left ++ z :: right) p = d := by
    have bound : (serial left p).toNat ≤ cap := by
      refine (accumulated (ws := left.map (weight p)) ?_ (by decide : (0 : W).toNat ≤ cap)).2.1
      intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact weights_le law valid (List.mem_append_left _ hx)
    rw [← same, serial_append] at sum
    rw [serial_append, List.map_cons, List.foldl_cons, hz.2.2, (Prefix.add_zero bound).2]
    exact sum
  refine ⟨_, ?_, valid, ?_, add, ?_⟩
  · rw [← same, List.length_append] at len
    simp only [List.length_append, List.length_cons]
    omega
  · rw [peak_first peak] at first_eq
    rw [peak_first valid, peakPosition,
      miss (decide_eq_false (Int.ne_of_lt hz.2.1)), size, same]
    exact congrArg (move a) first_eq
  · have hd : Denominator d := sum ▸ (serial_bounds law peak).1
    have no : ¬ gap z p ≤ cutoff (tag d) := by
      intro low
      have h := ((exp_cuts law (nonpositive_sub hz.1 peak.finite_peak
        (Int.le_of_lt hz.2.1))).2 _ (tag_bound d)).mpr low
      change one.toNat - tag d ≤ (weight p z).toNat at h
      rw [hz.2.2] at h
      have h8 := tag_bound d
      have one_code : one.toNat = 0x3f800000 := rfl
      change one.toNat - tag d ≤ 0 at h
      omega
    rw [winner, sum, first_eq_search law peak hd] at win
    rw [winner, add, first_eq_search law valid hd, search, miss (decide_eq_false no), size, same]
    exact congrArg (move a) win

/-- Grow a complete family by one. Insert after the peak when possible,
otherwise before both positions or between winner zero and the peak. -/
theorem stretch (law : AntitoneExp) (hz : Realizes p z 0) {start : Nat} (two : 2 ≤ start)
    (base : ∀ k i, 0 < k → k < start → i ≤ k → Example p d start k i)
    (bound : start ≤ n) (positive : 0 < k) (pos : k < n) (le : i ≤ k) : Example p d n k i := by
  induction bound generalizing k i with
  | refl => exact base k i positive pos le
  | @step n hn ih =>
    by_cases last : k < n
    · have e := insert law hz (ih positive last le) (Nat.le_refl n)
      rwa [move, ite_eq_left last, move, ite_eq_left (Nat.lt_of_le_of_lt le last)] at e
    have big : 2 ≤ k := Nat.le_trans (Nat.le_trans two hn) (Nat.le_of_not_gt last)
    by_cases first : i = 0
    · subst i
      have e := insert law hz (ih (k := k-1) (i := 0) (by omega) (by omega) (by omega))
        (show 1 ≤ n by omega)
      rwa [show move 1 (k-1) = k by unfold move; split <;> omega,
        show move 1 0 = 0 by rfl] at e
    · have e := insert law hz (ih (k := k-1) (i := i-1) (by omega) (by omega) (by omega))
        (Nat.zero_le n)
      rwa [show move 0 (k-1) = k by unfold move; split <;> omega,
        show move 0 (i-1) = i by unfold move; split <;> omega] at e

end AsIf.SoftmaxArgmax.PeakTest
