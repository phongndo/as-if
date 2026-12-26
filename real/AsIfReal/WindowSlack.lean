import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
Which fixed-point constants give the same quotient window throughout a
range of positive significands? All operations are on integers with
Euclidean division. Adding a whole period to the constant is invisible.
The remaining freedom is exactly the interval that avoids a carry or borrow
at every input.
-/

namespace AsIfReal.WindowSlack

def window (Q R C m : ℤ) : ℤ := (m*C / Q) % R

variable {A B Q R C C' d t m : ℤ}

theorem quotient_iff (hQ : 0 < Q) :
    m*C / Q = m*(C+d) / Q ↔ 0 ≤ m*C % Q + m*d ∧ m*C % Q + m*d < Q := by
  rw [eq_comm, Int.ediv_eq_iff_of_pos hQ]
  constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;>
    linarith only [Int.emod_add_mul_ediv (m*C) Q, lo, hi]

/-- Sufficiency at a single input requires no size condition on the window. -/
theorem window_of_slack (hQ : 0 < Q)
    (h : 0 ≤ m*C % Q + m*d ∧ m*C % Q + m*d < Q) :
    window Q R C m = window Q R (C + d + t*(Q*R)) m := by
  have shift : m * (C + d + t*(Q*R)) = m*(C+d) + m*t*R*Q := by
    rw [mul_add]
    ac_rfl
  unfold window
  rw [shift, Int.add_mul_ediv_right _ _ hQ.ne', Int.add_mul_emod_self_right,
    (quotient_iff hQ).mpr h]

private theorem split_window (h : window Q R C m = window Q R C' m) :
    ∃ k : ℤ, m*(C'-C) = (m*C' % Q - m*C % Q) + k*(Q*R) := by
  have e : Q * ((m*C / Q) % R) = Q * ((m*C' / Q) % R) :=
    congrArg (fun z => Q*z) h
  rw [Int.emod_def, Int.emod_def] at e
  refine ⟨(m*C' / Q) / R - (m*C / Q) / R, ?_⟩
  linarith only [e, Int.emod_add_mul_ediv (m*C) Q, Int.emod_add_mul_ediv (m*C') Q]

/-- Two consecutive inputs recover an adjustment modulo the period.
The width condition makes its effect on every discarded remainder unambiguous. -/
theorem window_iff (hA : 1 ≤ A) (hB : A + 1 ≤ B) (hQ : 0 < Q) (hR : 2*B + 1 < R) :
    (∀ m : ℤ, A ≤ m → m ≤ B → window Q R C m = window Q R C' m) ↔
      ∃ d t : ℤ, C' = C + d + t*(Q*R) ∧
        ∀ m : ℤ, A ≤ m → m ≤ B → 0 ≤ m*C % Q + m*d ∧ m*C % Q + m*d < Q := by
  constructor
  · intro same
    let δ (m : ℤ) := m*C' % Q - m*C % Q
    have bound (m : ℤ) : -Q < δ m ∧ δ m < Q := by
      dsimp only [δ]
      constructor <;> linarith only [Int.emod_nonneg (m*C) hQ.ne',
        Int.emod_nonneg (m*C') hQ.ne', Int.emod_lt_of_pos (m*C) hQ,
        Int.emod_lt_of_pos (m*C') hQ]
    obtain ⟨p, hp⟩ := split_window (same A le_rfl (by omega))
    obtain ⟨q, hq⟩ := split_window (same (A+1) (by omega) hB)
    let d := δ (A+1) - δ A
    let t := q - p
    have rep : C' = C + d + t*(Q*R) := by
      dsimp only [d, δ, t]
      linarith only [hp, hq]
    refine ⟨d, t, rep, ?_⟩
    intro m left right
    obtain ⟨k, hk⟩ := split_window (same m left right)
    have multiple : Q*R ∣ m*d - δ m := by
      refine ⟨k - m*t, ?_⟩
      have e : m*C' = m*(C + d + t*(Q*R)) := congrArg (m * ·) rep
      change m*(C'-C) = δ m + k*(Q*R) at hk
      linarith only [hk, e]
    -- A nonzero multiple would have magnitude at least Q*R.
    have small : |m*d - δ m| < Q*R := by
      have pos : 0 < m := by omega
      have hd : -(2*Q) < d ∧ d < 2*Q := by
        dsimp only [d]
        exact ⟨by linarith only [(bound (A+1)).1, (bound A).2],
          by linarith only [(bound (A+1)).2, (bound A).1]⟩
      have room := mul_lt_mul_of_pos_right (show 2*m + 1 < R by omega) hQ
      exact abs_lt.mpr ⟨by linarith only [room, mul_lt_mul_of_pos_left hd.1 pos, (bound m).2],
        by linarith only [room, mul_lt_mul_of_pos_left hd.2 pos, (bound m).1]⟩
    rw [sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd multiple small)]
    dsimp only [δ]
    rw [add_comm, sub_add_cancel]
    exact ⟨Int.emod_nonneg _ hQ.ne', Int.emod_lt_of_pos _ hQ⟩
  · rintro ⟨d, t, rfl, h⟩ m left right
    exact window_of_slack hQ (h m left right)

/-- For constants in the same canonical period, equality of the retained
windows already forces equality of all the untruncated quotients. -/
theorem canonical_iff (hA : 1 ≤ A) (hB : A + 1 ≤ B) (hQ : 0 < Q) (hR : 2*B + 1 < R)
    (c : 0 ≤ C ∧ C < Q*R) (c' : 0 ≤ C' ∧ C' < Q*R) :
    (∀ m : ℤ, A ≤ m → m ≤ B → window Q R C m = window Q R C' m) ↔
      ∀ m : ℤ, A ≤ m → m ≤ B → m*C / Q = m*C' / Q := by
  constructor
  · intro same
    obtain ⟨d, t, rep, slack⟩ := (window_iff hA hB hQ hR).mp same
    -- Testing the quotient at A against 0 and A*R locates C+d in [0,Q*R).
    have threshold (x r : ℤ) : A*r ≤ A*x / Q ↔ Q*r ≤ x := by
      rw [Int.le_ediv_iff_mul_le hQ, mul_assoc, mul_comm r Q,
        mul_le_mul_iff_right₀ (show 0 < A by omega)]
    have agree (r : ℤ) : Q*r ≤ C ↔ Q*r ≤ C+d := by
      rw [← threshold C r, ← threshold (C+d) r,
        (quotient_iff hQ).mpr (slack A le_rfl (by omega))]
    have lo : 0 ≤ C+d := by simpa using (agree 0).mp (by simpa using c.1)
    have hi : C+d < Q*R := lt_of_not_ge fun h => (not_le.mpr c.2) ((agree R).mpr h)
    have eq : C+d = C' := by
      calc
        C+d = (C+d) % (Q*R) := (Int.emod_eq_of_lt lo hi).symm
        _ = C' % (Q*R) := by rw [rep, Int.add_mul_emod_self_right]
        _ = C' := Int.emod_eq_of_lt c'.1 c'.2
    intro m left right
    rw [← eq]
    exact (quotient_iff hQ).mpr (slack m left right)
  · intro same m left right
    unfold window
    rw [same m left right]

/-- Maximum of the inclusive lower bounds on the adjustment. -/
def lower (Q C : ℤ) (h : A ≤ B) : ℤ :=
  (Finset.Icc A B).sup' (Finset.nonempty_Icc.mpr h) fun m => -((m*C % Q) / m)

/-- Minimum of the inclusive upper bounds on the adjustment. -/
def upper (Q C : ℤ) (h : A ≤ B) : ℤ :=
  (Finset.Icc A B).inf' (Finset.nonempty_Icc.mpr h) fun m => (Q - 1 - m*C % Q) / m

/-- Intersect the integer intervals for each input. Subtracting one before
division makes the upper endpoint inclusive even when a carry is exact. -/
theorem slack_iff (hA : 1 ≤ A) (h : A ≤ B) :
    (∀ m : ℤ, A ≤ m → m ≤ B → 0 ≤ m*C % Q + m*d ∧ m*C % Q + m*d < Q) ↔
      lower Q C h ≤ d ∧ d ≤ upper Q C h := by
  simp only [lower, upper, Finset.sup'_le_iff, Finset.le_inf'_iff, Finset.mem_Icc,
    and_imp, ← forall_and]
  refine forall_congr' fun m => forall_congr' fun left => forall_congr' fun _ => ?_
  have pos : 0 < m := by omega
  rw [show (-((m*C % Q) / m) ≤ d) ↔ -d ≤ (m*C % Q) / m by omega,
    Int.le_ediv_iff_mul_le pos, Int.le_ediv_iff_mul_le pos, neg_mul, mul_comm d]
  omega

/-- For canonical constants the interval applies directly to their difference. -/
theorem canonical_bounds_iff (hA : 1 ≤ A) (hB : A + 1 ≤ B) (hQ : 0 < Q) (hR : 2*B + 1 < R)
    (c : 0 ≤ C ∧ C < Q*R) (c' : 0 ≤ C' ∧ C' < Q*R) :
    (∀ m : ℤ, A ≤ m → m ≤ B → window Q R C m = window Q R C' m) ↔
      lower Q C (show A ≤ B by omega) ≤ C'-C ∧ C'-C ≤ upper Q C (show A ≤ B by omega) := by
  rw [canonical_iff hA hB hQ hR c c', ← slack_iff hA (show A ≤ B by omega)]
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← quotient_iff hQ, show C + (C'-C) = C' by omega]

end AsIfReal.WindowSlack
