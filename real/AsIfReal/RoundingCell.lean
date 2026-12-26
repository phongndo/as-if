import AsIfReal.Math64.RoundTest
import AsIf.Semantics.Verification

/-!
Verify a finite candidate using exact comparisons of a real magnitude
with binary midpoints. Each comparison returns less, equal or greater.
The sign of the result and the code that computes each comparison are
separate obligations. The lower bound allows any cut index and arbitrary
nonnegative reals, including values beyond the largest finite point.
-/

namespace AsIfReal.RoundingCell

open AsIf (Format)
open AsIf.Observation

/-- Sign of the magnitude minus the boundary, encoded as an ordering. -/
noncomputable def probe (f : Format) (v : ℝ) (i : ℕ) : Ordering :=
  compare v (Math64.cut f i)

/-- At zero the lower comparison is a constant and costs no probe. -/
noncomputable def view (f : Format) (m : ℕ) (v : ℝ) : Ordering × Ordering :=
  (if m = 0 then .gt else probe f v (m-1), probe f v m)

/-- Magnitude part of `second::bounds::decide`. The even candidate owns both ties. -/
def accept (m : ℕ) (s : Ordering × Ordering) : Bool :=
  decide ((s.1 = .gt ∨ (s.1 = .eq ∧ m % 2 = 0)) ∧
          (s.2 = .lt ∨ (s.2 = .eq ∧ m % 2 = 0)))

variable {f : Format} {m : ℕ}

private theorem upper (f : Format) (v : ℝ) (m : ℕ) :
    (probe f v m = .lt ∨ (probe f v m = .eq ∧ m % 2 = 0)) ↔
      ¬ (Math64.cut f m < v ∨ (Math64.cut f m = v ∧ m % 2 = 1)) := by
  rw [probe, compare_lt_iff_lt, compare_eq_iff_eq, not_or, not_lt]
  constructor
  · rintro (lt | ⟨eq, even⟩)
    · exact ⟨lt.le, fun h => lt.ne' h.1⟩
    · exact ⟨eq.le, fun h => by have := h.2; omega⟩
  · rintro ⟨le, no⟩
    rcases le.lt_or_eq with lt | eq
    · exact .inl lt
    · have notOdd : m % 2 ≠ 1 := fun h => no ⟨eq.symm, h⟩
      exact .inr ⟨eq, by omega⟩

private theorem zero (f : Format) (v : ℝ) :
    Math64.Nearest f v 0 ↔ v ≤ Math64.cut f 0 := by
  constructor
  · intro near
    exact le_of_not_gt fun lt => Nat.lt_irrefl _ ((near.2 0 f.pos).mpr (.inl lt))
  · intro le
    refine ⟨Nat.zero_le _, fun i _ => iff_of_false (Nat.not_lt_zero _) ?_⟩
    rintro (lt | ⟨eq, odd⟩)
    · exact (le.trans (Math64.cut_le (Nat.zero_le i))).not_gt lt
    · have pos : 0 < i := by omega
      exact (le.trans_lt (Math64.cut_lt pos)).ne' eq

/-- The neighboring comparisons recover the full quantifier over cuts.
The largest finite code uses the midpoint with the virtual next power of two. -/
theorem accept_iff (fin : m < f.inf) (v : ℝ) :
    accept m (view f m v) = true ↔ Math64.Nearest f v m := by
  rw [accept, decide_eq_true_eq]
  dsimp only [view]
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [upper, zero]
    simp
  · rw [upper, ite_eq_right pos.ne', Math64.RoundTest.nearest_iff pos fin,
      probe, compare_gt_iff_gt, compare_eq_iff_eq,
      show v = Math64.cut f (m-1) ↔ Math64.cut f (m-1) = v from eq_comm,
      show m % 2 = 0 ↔ (m-1) % 2 = 1 by omega]

theorem sufficient (fin : m < f.inf) :
    Sufficient (view f m) (fun v => Math64.Nearest f v m) :=
  sufficient_of_decoder (fun s => accept m s = true) fun v => propext (accept_iff fin v)

/-- The binary32 predicate used by the single-precision reference proofs,
including subnormal candidates and zero. -/
theorem binary32_iff {y : BitVec 32} (fin : y.toNat < 0x7f800000) (v : ℝ) :
    Nearest v y ↔ accept y.toNat
      (if y.toNat = 0 then .gt else compare v (cut (y.toNat-1)), compare v (cut y.toNat)) = true :=
  (Math64.nearest32_iff (v := v) (y := y)).symm.trans (accept_iff (f := .binary32) fin v).symm

/-! ### Exact cost for deterministic adaptive cut queries -/

def positions : ℕ → List ℕ
  | 0 => [0]
  | j+1 => [j, j+1]

def verifier : ℕ → Verification.Test ℕ Ordering
  | 0 => .ask () 0 fun hi => .done (accept 0 (.gt, hi))
  | j+1 => .ask () j fun lo => .ask () (j+1) fun hi => .done (accept (j+1) (lo, hi))

def Correct (f : Format) (m : ℕ) (t : Verification.Test ℕ Ordering) : Prop :=
  ∀ v, 0 ≤ v → (Verification.answer (probe f) t v = true ↔ Math64.Nearest f v m)

theorem verifier_correct (fin : m < f.inf) : Correct f m (verifier m) := by
  intro v _
  rw [← accept_iff fin]
  cases m <;> rfl

theorem verifier_path (f : Format) (m : ℕ) (v : ℝ) :
    Verification.path (probe f) (verifier m) v = positions m := by
  cases m <;> rfl

private theorem probe_point (f : Format) (n j : ℕ) :
    probe f (Math64.point f n) j = if j < n then .gt else .lt := by
  unfold probe
  split
  · exact compare_gt_iff_gt.mpr (Math64.cut_lt_point (f := f) ‹j < n›)
  · exact compare_lt_iff_lt.mpr
      ((Math64.point_le (f := f) (not_lt.mp ‹¬ j < n›)).trans_lt (Math64.point_lt_cut j))

/-- On the exact point of the candidate, every correct verifier asks
each indicated question. Moving to the neighboring point across a
missing cut preserves every reply on that path and changes the answer. -/
theorem required {t : Verification.Test ℕ Ordering} (fin : m < f.inf) (ok : Correct f m t) :
    positions m ⊆ Verification.path (probe f) t (Math64.point f m) := by
  intro i mem
  have edge : i = m ∨ i + 1 = m := by
    cases m <;> simp [positions] at mem <;> omega
  let n := if i = m then m + 1 else i
  have valid : n ≤ f.inf := by unfold n; split <;> omega
  have diff : n ≠ m := by unfold n; split <;> omega
  by_contra missing
  have agree : Verification.agrees (probe f)
      (Verification.path (probe f) t (Math64.point f m))
      (Math64.point f n) (Math64.point f m) := by
    intro j hj
    have away : j ≠ i := fun e => missing (e ▸ hj)
    have same : j < n ↔ j < m := by unfold n; split <;> omega
    simp only [probe_point, same]
  have eq := Verification.follow (probe f) t _ _ agree
  have yes := (ok _ (Math64.point_nonneg (f := f) m)).mpr (Math64.nearest_point fin.le)
  have bad := (ok _ (Math64.point_nonneg (f := f) n)).mp (eq.trans yes)
  exact diff ((Math64.nearest_point valid).unique bad)

/-- Sharp worst-case query budget. The objective is a yes/no verdict
on one fixed candidate. Restricted families of magnitudes may need less. -/
theorem minimum (fin : m < f.inf) (budget : ℕ) :
    (∃ t, Correct f m t ∧ ∀ v, 0 ≤ v →
      (Verification.path (probe f) t v).length ≤ budget) ↔
      (if m = 0 then 1 else 2) ≤ budget := by
  have count : (positions m).length = if m = 0 then 1 else 2 := by cases m <;> rfl
  rw [← count]
  constructor
  · rintro ⟨t, ok, cost⟩
    have unique : (positions m).Nodup := by cases m <;> simp [positions]
    exact (unique.length_le_of_subset (required fin ok)).trans
      (cost _ (Math64.point_nonneg (f := f) m))
  · intro enough
    exact ⟨verifier m, verifier_correct fin, fun v _ => by rw [verifier_path]; exact enough⟩

end AsIfReal.RoundingCell
