import AsIf.Optimizations.ExpCut

/-!
Nonnegative power series evaluated by backward recurrence. Ratio i
advances term i to term i+1, and the initial term is one. The series
need not decrease at first. The certificate requires only that all
ratios from a specified index on are at most 1/2.
-/

namespace AsIf.PositiveSeries
open ExpCut

structure Series where
  ratio : Nat → Ratio
  check : Nat → Bool
  bound : ∀ k, check k → ∀ i, 0 < (ratio i).d ∧ (k ≤ i → 2 * (ratio i).n ≤ (ratio i).d)

def step (r x : Ratio) : Ratio := ⟨x.d*r.d + x.n*r.n, x.d*r.d⟩

/-- Truncate after j terms starting at i. -/
def partialSum (s : Series) (i : Nat) : Nat → Ratio
  | 0 => ⟨0,1⟩
  | j+1 => step (s.ratio i) (partialSum s (i+1) j)

/-- The interval [0,2] is invariant beyond the chosen cutoff. -/
theorem tail_bound {s : Series} {k : Nat} (ok : s.check k) {i : Nat} (hi : k ≤ i) (j : Nat) :
    0 < (partialSum s i j).d ∧ (partialSum s i j).n ≤ 2 * (partialSum s i j).d := by
  induction j generalizing i with
  | zero => exact ⟨show 0 < 1 by decide, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨hd,hn⟩ := ih (Nat.le_succ_of_le hi)
    obtain ⟨hr,hc⟩ := s.bound k ok i
    have small := Nat.mul_le_mul_right (s.ratio i).n hn
    rw [Nat.mul_assoc, Nat.mul_left_comm] at small
    have second := Nat.le_trans small (Nat.mul_le_mul_left _ (hc hi))
    simp only [partialSum,step]
    rw [Nat.two_mul]
    exact ⟨Nat.mul_pos hd hr, Nat.add_le_add_left second _⟩

/-- Integers in units 1/B. Rounding the upper estimate adds one unit
even if division happens to be exact. -/
def interval (s : Series) (B i : Nat) : Nat → Nat × Nat
  | 0 => (0,2*B)
  | l+1 =>
    let r := s.ratio i
    let v := interval s B (i+1) l
    (B + v.1*r.n / r.d, B + v.2*r.n / r.d + 1)

private theorem advance {r x : Ratio} (hr : 0 < r.d) {lo hi B : Nat}
    (hl : lo * x.d ≤ x.n * B) (hu : x.n * B ≤ hi * x.d) :
    (B + lo*r.n / r.d) * (step r x).d ≤ (step r x).n * B ∧
    (step r x).n * B ≤ (B + hi*r.n / r.d + 1) * (step r x).d := by
  have l := Nat.mul_le_mul_right x.d (Nat.div_mul_le_self (lo * r.n) r.d)
  have u := Nat.mul_le_mul_right x.d (Nat.le_of_lt (Nat.lt_mul_div_succ (hi*r.n) hr))
  have l' := Nat.mul_le_mul_right r.n hl
  have u' := Nat.mul_le_mul_right r.n hu
  rw [Nat.mul_right_comm lo] at l'
  rw [Nat.mul_right_comm hi] at u'
  have low := Nat.le_trans l l'
  have high := Nat.le_trans u' u
  rw [Nat.mul_right_comm x.n, Nat.mul_right_comm _ r.d, Nat.mul_assoc _ x.d r.d] at low
  rw [Nat.mul_right_comm x.n, Nat.mul_comm r.d, Nat.mul_right_comm _ r.d, Nat.mul_assoc _ x.d r.d] at high
  simp only [step]
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm B, Nat.add_assoc B, Nat.add_mul B, Nat.mul_comm B]
  exact ⟨Nat.add_le_add_left low _,Nat.add_le_add_left high _⟩

theorem enclosure {s : Series} {k i l j : Nat} (ok : s.check k) (stop : k ≤ i + l)
    (hj : l ≤ j) (B : Nat) :
    let v := interval s B i l
    let x := partialSum s i j
    0 < x.d ∧ v.1 * x.d ≤ x.n * B ∧ x.n * B ≤ v.2 * x.d := by
  induction l generalizing i j with
  | zero =>
    have h := tail_bound ok (show k ≤ i by omega) j
    have hx := Nat.mul_le_mul_right B h.2
    rw [Nat.mul_right_comm 2] at hx
    exact ⟨h.1,by simp [interval],hx⟩
  | succ l ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hd,hl,hu⟩ := ih (i := i+1) (j := j) (by omega) (by omega)
      have hr := (s.bound k ok i).1
      exact ⟨Nat.mul_pos hd hr,advance hr hl hu⟩

end AsIf.PositiveSeries
