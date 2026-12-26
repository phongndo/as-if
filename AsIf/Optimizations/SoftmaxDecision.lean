import AsIf.Optimizations.SoftmaxSearch

/-!
Two logits admit a stronger lowering. If the smaller exponential is the
predecessor of one, adding the peak rounds the denominator to exactly two.
Division then separates the numerators. No denominator bit is needed.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane Grid

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {a x y : W}

theorem two_words (ha : a.toNat ≤ one.toNat) :
    (flt (fdiv a (fadd a one)) (fdiv one (fadd a one)) = true ↔ a ≠ one) ∧
    flt (fdiv one (fadd one a)) (fdiv a (fadd one a)) = false := by
  have hn : one.toNat ≤ cap := by decide
  have lt : cap < F.inf := by decide
  obtain ⟨_, low, high⟩ := add_bounds (Nat.le_trans ha hn) (Nat.le_refl one.toNat)
  have hd : Denominator (fadd a one) := ⟨low, Nat.lt_of_le_of_lt high lt⟩
  obtain ⟨le, eq⟩ := normalize hd ha
  obtain ⟨start, _, bound⟩ := add_bounds hn ha
  have hr : Denominator (fadd one a) := ⟨start, Nat.lt_of_le_of_lt bound lt⟩
  have rev := (normalize hr ha).1
  constructor
  · have small := peak_le_one hd
    rw [raw_lt (Nat.le_trans le small) small]
    constructor
    · rintro h rfl
      exact Nat.lt_irrefl _ h
    intro ne
    apply Nat.lt_of_le_of_ne le
    intro same
    have near := eq.mp (BitVec.eq_of_toNat_eq same)
    have tag_le := (tag_spec (fadd a one)).1
    rw [limit, ite_eq_left (Nat.le_trans high (by decide : cap ≤ 0x7e800000))] at tag_le
    have diff : a.toNat ≠ one.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    have pred : a = prevOne := by
      apply BitVec.eq_of_toNat_eq
      change a.toNat = 0x3f7fffff
      have : one.toNat = 0x3f800000 := rfl
      omega
    rw [pred, show tag (fadd prevOne one) = 0 by decide +kernel] at near
    exact (by decide : ¬one.toNat - 0 ≤ prevOne.toNat) near
  · have small := peak_le_one hr
    exact Bool.eq_false_iff.mpr
      (mt (raw_lt small (Nat.le_trans rev small)).mp (Nat.not_lt_of_le rev))

theorem peaks_tie (law : AntitoneExp) (hx : finite x) (hy : finite y) (le : val x ≤ val y) :
    weight y x = one ↔ gap x y ≤ 0x33000000 := by
  obtain ⟨bound, cuts⟩ := exp_cuts law (nonpositive_sub hx hy le)
  have eq : weight y x = one ↔ one.toNat ≤ (weight y x).toNat :=
    ⟨fun h => by rw [h]; exact Nat.le_refl _,
      fun h => BitVec.eq_of_toNat_eq (Nat.le_antisymm bound h)⟩
  exact eq.trans (cuts 0 (by decide))

/-- Compare the exact difference, expressed in units of 2^-149, with
the midpoint between the boundary word and its successor. -/
theorem above_cut (hx : finite x) (hy : finite y) :
    0x33000000 < gap x y ↔ (2^124 + 2^100 : Int) < (val x - val y).natAbs := by
  rw [gap_exact hx hy,
    (round_correct F (by decide) _).2 0x33000000 (by decide), Above,
    show value F.n 0x33000000 = 2^124 by decide +kernel,
    show value F.n (0x33000000+1) = 2^124 + 2^101 by decide +kernel]
  omega

/-- One rounded subtraction and one ordered comparison. The inputs are
finite. Their difference can overflow to infinity. -/
def direct (x y : W) := flt 0x33000000 (fsub y x)

theorem direct_iff (hx : finite x) (hy : finite y) :
    direct x y = true ↔ (2^124 + 2^100 : Int) < val y - val x := by
  have bound := (round_correct F (by decide : 0 < 1) (val y - val x).natAbs).1
  have cut := above_cut hy hx
  rw [gap_exact hy hx] at cut
  obtain ⟨s, eq⟩ := subtract hy hx
  unfold direct flt Ordered.ordLt
  have code : Ordered.word F (0x33000000 : W).toNat = Ordered.zero F + 0x33000000 := by
    decide +kernel
  rw [eq, code, Ordered.word_pack F _ bound, decide_eq_true_eq]
  unfold Ordered.signed Ordered.zero
  by_cases neg : val y - val x < 0
  · rw [ite_eq_left (by simp [Fused.negative, neg])]
    omega
  by_cases zero : val y - val x = 0
  · rw [zero, show round F 1 (0 : Int).natAbs = 0 by decide +kernel]
    split <;> omega
  · rw [ite_eq_right (by simp [Fused.negative, neg, zero])]
    omega

theorem pair_correct (law : AntitoneExp) (hx : finite x) (hy : finite y) :
    direct x y = second (probabilities (x, y)) := by
  apply Bool.eq_iff_iff.mpr
  rw [direct_iff hx hy]
  by_cases wins : flt x y = true
  · have lt := (flt_iff hx hy).mp wins
    have hz := nonpositive_sub hx hy (Int.le_of_lt lt)
    have tie := peaks_tie law hx hy (Int.le_of_lt lt)
    have norm := (two_words (exp_cuts law hz).1).1
    change flt (fdiv (weight y x) (fadd (weight y x) one))
      (fdiv one (fadd (weight y x) one)) = true ↔ weight y x ≠ one at norm
    simp only [second, probabilities, wins, ite_true,
      show fsub y y = 0 by exact sub_self hy, exp_zero]
    unfold weight at norm tie
    rw [norm, Ne, tie, Nat.not_le, above_cut hx hy]
    omega
  · have le : val y ≤ val x := Int.le_of_not_gt (mt (flt_iff hx hy).mpr wins)
    have norm := (two_words (exp_cuts law (nonpositive_sub hy hx le)).1).2
    simp only [second, probabilities, wins, Bool.false_eq_true, ite_false,
      show fsub x x = 0 by exact sub_self hx, exp_zero]
    rw [norm, Bool.false_eq_true, iff_false]
    omega

end AsIf.SoftmaxArgmax
