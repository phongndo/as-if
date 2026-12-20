import AsIf.Optimizations.Exp2Boundary

/-!
Exact rounding cuts for log2 of a positive rational. Given a ≥ b > 0,
the cut at M/2^(q+1) is equivalent to comparing (a/b)^(2^(q+1)) with
2^M. Swap numerator and denominator to round a negative log's magnitude.
For log2(1+x) form the sum on the exact binary32 grid before any rounding.
-/

namespace AsIf.Log2Boundary
open Grid Format DyadicPower Exp2Boundary

def left (f : Format) (b i : Nat) := 2^(midpoint f i) * b^(2^(f.q+1))
def right (f : Format) (a : Nat) := a^(2^(f.q+1))

def crosses (f : Format) (a b i : Nat) : Bool :=
  decide (left f b i < right f a ∨ (left f b i = right f a ∧ i % 2 = 1))

def magnitude (f : Format) (a b : Nat) := bisect (crosses f a b) 0 f.inf

theorem magnitude_spec (f : Format) (a b : Nat) (hb : 0 < b) :
    magnitude f a b ≤ f.inf ∧ ∀ i < f.inf, i < magnitude f a b ↔
      left f b i < right f a ∨ (left f b i = right f a ∧ i % 2 = 1) := by
  have init : Initial (crosses f a b) := by
    intro i j hij
    have inc : midpoint f i < midpoint f j :=
      Nat.add_lt_add (increasing f.nt hij) (increasing f.nt (Nat.succ_lt_succ hij))
    have h : left f b i < left f b j :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) inc) (Nat.pow_pos hb)
    simp only [crosses, decide_eq_true_eq]
    omega
  obtain ⟨_, h, cut⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨h, fun i hi => (cut i (Nat.zero_le _) hi).trans decide_eq_true_iff⟩

def check (B : Nat) (f : Format) (a b r : Nat) : Bool :=
  decide (0 < b ∧ b ≤ a ∧ 0 < r ∧ r < f.inf) &&
  above B a b (f.q+1) (midpoint f (r-1)) && below B a b (f.q+1) (midpoint f r)

theorem check_sound {B : Nat} {f : Format} {a b r : Nat}
    (hB : 0 < B) (h : check B f a b r) : magnitude f a b = r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, _, hr, hfin⟩, lo⟩, hi⟩ := h
  have l : left f b (r-1) < right f a := above_sound hB hb lo
  have u : right f a < left f b r := below_sound hB hb hi
  have low := ((magnitude_spec f a b hb).2 (r-1) (by omega)).mpr (.inl l)
  have high := (magnitude_spec f a b hb).2 r hfin
  omega

/-- x is a finite binary32 word. The rational argument is x or the
mathematically exact 1+x in units 2^-149. A zero result from this
definition signals the nonpositive domain, which the checker excludes. -/
def argument (plus : Bool) (x : Nat) :=
  let base := if plus then 2^binary32.q else 0
  let m := value binary32.n (x % binary32.sign)
  if x < binary32.sign then base + m else base - m

def unit : Nat := 2^binary32.q

/-- Positive argument away from 1. At 1 use the required zero sign
separately for log2p1 of negative zero. -/
def log2 (f : Format) (plus : Bool) (x : Nat) :=
  let a := argument plus x
  if a < unit then f.sign + magnitude f unit a else magnitude f a unit

def cert (f : Format) (plus : Bool) (x r : Nat) : Bool :=
  let a := argument plus x
  let B := 2^(f.q+128)
  decide (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf ∧ a ≠ unit) &&
  if a < unit then decide (f.sign ≤ r) && check B f unit a (r - f.sign)
  else check B f a unit r

theorem certified {f : Format} {plus : Bool} {x r : Nat}
    (h : cert f plus x r) : log2 f plus x = r := by
  simp only [cert, Bool.and_eq_true] at h
  unfold log2
  dsimp only
  split <;> rename_i ha
  · rw [ite_eq_left ha, Bool.and_eq_true] at h
    have hs := of_decide_eq_true h.2.1
    rw [check_sound (Nat.pow_pos (by decide)) h.2.2]
    exact Nat.add_sub_of_le hs
  · rw [ite_eq_right ha] at h
    exact check_sound (Nat.pow_pos (by decide)) h.2

end AsIf.Log2Boundary
