import AsIf.Optimizations.SoftmaxReciprocal
import AsIf.Optimizations.SoftmaxCertificate

/-!
For reciprocal multiplication the same peak-word test as for two
directly divided logits applies to every row length. The adversarial
rows all have subtotal two and therefore multiplier one half.
-/

namespace AsIf.SoftmaxArgmax.Reciprocal

open MathCore EFT.Lane Grid Observation

set_option exponentiation.threshold 1024

variable {xs : List W} {n k : Nat} {p : W}

/-- Use the half-unit spacing test at every length. The constant two
selects a threshold, independent of the actual number of logits. -/
def guard (k : Nat) (p : W) := PeakTest.guard 2 k p

theorem refuses : guard k p = none ↔ 0 < k ∧ PeakTest.Inner p := by
  have one : PeakTest.guard 2 1 p = none ↔ PeakTest.Inner p := by
    simp [PeakTest.refuses (by decide : 1 < 2), PeakTest.Ambiguous]
  by_cases zero : k = 0
  · simp [guard, PeakTest.guard, zero]
  · simpa [guard, PeakTest.guard, zero, Nat.pos_of_ne_zero zero] using one

theorem index_bound (h : Peak xs p) : search xs p 0 ≤ first xs := by
  rw [peak_first h]
  apply List.findIdx_le_findIdx
  intro a ha eq
  change decide (val a = val p) = true at eq
  apply decide_eq_true
  rw [gap_exact (h.2 a ha).1 h.finite_peak, of_decide_eq_true eq, Int.sub_self,
    show round F 1 (0 : Int).natAbs = 0 by decide +kernel]
  exact Nat.zero_le _

private theorem accepted {i : Nat} (hit : guard k p = some i) (h : PeakTest.Rows n k p xs) :
    search xs p 0 = i := by
  have safe := mt refuses.mpr (show guard k p ≠ none by rw [hit]; simp)
  have same : k = i := by
    unfold guard PeakTest.guard at hit
    split at hit
    · exact ‹k = 0›.trans (Option.some.inj hit)
    · simp only [↓reduceIte] at hit
      split at hit
      · exact Option.some.inj hit
      · contradiction
  rw [← same]
  by_cases zero : k = 0
  · have le := Nat.le_trans (index_bound h.2.1) (Nat.le_of_eq h.2.2)
    omega
  have outside : ¬ PeakTest.Inner p := fun inner => safe ⟨Nat.pos_of_ne_zero zero, inner⟩
  rw [← h.2.2]
  apply search_peak (r := 0x3f000000) h.2.1
  · unfold PeakTest.Inner at outside
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel]
    omega
  · decide +kernel

/-- All positions up to k occur, even after fixing the denominator
and the peak probability. At D = 2 direct division uses the same cut. -/
theorem all_answers (law : AntitoneExp) (hp : finite p) (valid : k < n)
    (reject : guard k p = none) :
    0 < k ∧ ∀ i ≤ k, ∃ ys, PeakTest.Rows n k p ys ∧ serial ys p = 0x40000000 ∧
      serialWinner ys p = i := by
  obtain ⟨pos, inner⟩ := refuses.mp reject
  refine ⟨pos, ?_⟩
  intro i le
  obtain ⟨ys, len, peak, idx, den, win⟩ :=
    PeakTest.inner_family law hp inner (by omega) pos valid le
  refine ⟨ys, ⟨len, peak, idx⟩, den, ?_⟩
  rw [winner, den, first_eq_search law peak (by unfold Denominator; decide),
    show tag 0x40000000 = 0 by decide +kernel] at win
  exact (serial_index law peak).trans win

/-- The same guard works for any policy implementing the narrow search,
including any eligible permutation and parenthesization of the weights. -/
theorem exact_guard_of (law : AntitoneExp) (actual : PeakTest.Rows n k p xs)
    {observe : List W → Nat} (agrees : ∀ ys, PeakTest.Rows n k p ys → observe ys = search ys p 0) :
    Exact (PeakTest.Rows n k p) observe (guard k p) := by
  intro i
  refine ⟨fun hit ys h => (agrees ys h).trans (accepted hit h), ?_⟩
  intro forced
  cases g : guard k p with
  | some j =>
    rw [← accepted g actual, ← agrees xs actual, forced xs actual]
  | none =>
    have valid := (PeakTest.bounds law actual.2.1).2
    rw [actual.1, actual.2.2] at valid
    obtain ⟨pos, witness⟩ := all_answers law actual.2.1.finite_peak valid g
    have same (j : Nat) (le : j ≤ k) : j = i := by
      obtain ⟨ys, h, _, eq⟩ := witness j le
      rw [← eq, serial_index law h.2.1, ← agrees ys h, forced ys h]
    have eq := (same 0 (Nat.zero_le _)).trans (same k (Nat.le_refl _)).symm
    exact False.elim (Nat.ne_of_lt pos eq)

theorem exact_guard (law : AntitoneExp) (actual : PeakTest.Rows n k p xs) :
    Exact (PeakTest.Rows n k p) (fun ys => serialWinner ys p) (guard k p) :=
  exact_guard_of law actual (fun _ h => serial_index law h.2.1)

/-- Given the peak fields, inspect gaps only after a refusal. -/
def decideRow (xs : List W) (p : W) (k : Nat) :=
  finish (guard k p) (fun _ => search xs p 0)

theorem decideRow_correct (law : AntitoneExp) (actual : PeakTest.Rows n k p xs) :
    decideRow xs p k = serialWinner xs p := by
  rw [decideRow, ← serial_index law actual.2.1]
  exact (exact_guard law actual).finish_eq actual

end AsIf.SoftmaxArgmax.Reciprocal
