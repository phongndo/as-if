import AsIf.MathCore.Cut

/-! Comparisons and other facts about words that the branches of the C functions need. -/

namespace AsIf.MathCore
open Grid Fused EFT EFT.Lane Ordered

theorem val_signed (w : W) : val w = if 2^31 ≤ w.toNat then -(value F.n (w.toNat % 2^31) : Int)
    else value F.n (w.toNat % 2^31) := by
  have := val_code w
  split <;> omega

/-- `<=` on finite words compares their values. -/
theorem fle_iff {a b : W} (ha : finite a) (hb : finite b) : fle a b = true ↔ val a ≤ val b := by
  have la := a.isLt
  have lb := b.isLt
  have fa : a.toNat % 2^31 < 0x7f800000 := by
    have := ha; unfold finite at this; rwa [F_sign, F_inf] at this
  have fb : b.toNat % 2^31 < 0x7f800000 := by
    have := hb; unfold finite at this; rwa [F_sign, F_inf] at this
  have wa := word_of_nonnan F (d := a.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  have wb := word_of_nonnan F (d := b.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  unfold fle ordLe
  rw [decide_eq_true_eq, wa, wb, val_signed, val_signed]
  unfold signed zero
  rw [F_sign, F_inf]
  generalize a.toNat % 2^31 = m at *
  generalize b.toNat % 2^31 = n at *
  have mn := value_le (i := m) (j := n)
  have nm := value_le (i := n) (j := m)
  have m0 := value_le (i := m) (j := 0)
  have n0 := value_le (i := n) (j := 0)
  rw [show value F.n 0 = 0 by decide +kernel] at m0 n0
  by_cases ga : 2^31 ≤ a.toNat <;> by_cases gb : 2^31 ≤ b.toNat <;>
    simp only [ga, gb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem fle_false {a b : W} (ha : finite a) (hb : finite b) (h : val b < val a) :
    fle a b = false := by
  rw [Bool.eq_false_iff]
  intro t
  have := (fle_iff ha hb).mp t
  omega

/-- Two finite words with the same nonzero value are the same. -/
theorem word_eq {a b : W} (ha : finite a) (hb : finite b) (h : val a = val b) (ne : val a ≠ 0) :
    a = b := by
  rw [← word_of_store ha (z := false) (fun z => absurd z ne),
    ← word_of_store hb (z := false) (fun z => absurd z (h ▸ ne)), h]

/-- A search that finds nothing. -/
theorem search_none {ρ : Type} {f : Nat → Option ρ} {n : Nat} (h : ∀ i < n, f i = none) :
    search f n = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [search, ih fun i hi => h i (by omega)]; exact h n (by omega)

/-- Every power of two in range is a word. -/
theorem value_pow {e : Nat} (h : e ≤ 276) : ∃ c < 0x7f800000, value F.n c = 2^e := by
  by_cases l : e < 24
  · have := Nat.pow_lt_pow_right (show 1 < 2 by decide) l
    exact ⟨2^e, by omega, value_low this⟩
  · refine ⟨(e-22)*2^23, by omega, ?_⟩
    rw [value_fields (by omega), Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), Nat.add_zero,
      ← Nat.pow_add]
    congr 1; omega

end AsIf.MathCore
