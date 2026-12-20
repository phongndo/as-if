import AsIf.Optimizations.Exp2Boundary

/-!
Concrete exp2m1 rounding. Compare the output magnitude with an adjacent
midpoint M/D. For x ≥ 0 the corresponding test is 1 + M/D < 2^x.
For a negative input -x it is 1/(1 - M/D) < 2^x, provided M < D.
At and above 1 the negative branch never crosses. Natural subtraction
models that case by making the denominator zero.
-/

namespace AsIf.Exp2m1Boundary

open Grid Format Exp2Boundary DyadicPower

def num (f : Format) (neg : Bool) (i : Nat) :=
  if neg then divisor f else divisor f + midpoint f i

def den (f : Format) (neg : Bool) (i : Nat) :=
  if neg then divisor f - midpoint f i else divisor f

def lhs (f : Format) (neg : Bool) (k i : Nat) := num f neg i ^ (2^k)
def rhs (f : Format) (neg : Bool) (m k i : Nat) := 2^m * den f neg i ^ (2^k)

def crosses (f : Format) (neg : Bool) (m k i : Nat) : Bool :=
  decide (lhs f neg k i < rhs f neg m k i ∨
    (lhs f neg k i = rhs f neg m k i ∧ i % 2 = 1))

def magnitude (f : Format) (neg : Bool) (m k : Nat) :=
  bisect (crosses f neg m k) 0 f.inf

private theorem miss {f : Format} {i : Nat} (h : divisor f ≤ midpoint f i) (m k : Nat) :
    rhs f true m k i < lhs f true k i := by
  have hd : 0 < divisor f := Nat.pow_pos (by decide)
  simp only [lhs, rhs, num, den, ↓reduceIte, Nat.sub_eq_zero_of_le h,
    Nat.zero_pow (Nat.pow_pos (by decide : 0 < 2)), Nat.mul_zero]
  exact Nat.pow_pos hd

theorem magnitude_spec (f : Format) (neg : Bool) (m k : Nat) :
    magnitude f neg m k ≤ f.inf ∧ ∀ i < f.inf, i < magnitude f neg m k ↔
      lhs f neg k i < rhs f neg m k i ∨
      (lhs f neg k i = rhs f neg m k i ∧ i % 2 = 1) := by
  have init : Initial (crosses f neg m k) := by
    intro i j hij
    have h : midpoint f i < midpoint f j :=
      Nat.add_lt_add (increasing f.nt hij) (increasing f.nt (Nat.succ_lt_succ hij))
    have hp : 2^k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    simp only [crosses, decide_eq_true_eq]
    cases neg
    · have inc : lhs f false k i < lhs f false k j :=
        Nat.pow_lt_pow_left (Nat.add_lt_add_left h _) hp
      have eq : rhs f false m k i = rhs f false m k j := rfl
      omega
    · by_cases hj : divisor f ≤ midpoint f j
      · have := miss hj m k
        omega
      · have dec : rhs f true m k j < rhs f true m k i := by
          have hden : den f true j < den f true i := by simp only [den, ↓reduceIte]; omega
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hden hp) (Nat.pow_pos (by decide))
        have eq : lhs f true k i = lhs f true k j := rfl
        omega
  obtain ⟨_, h, cut⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨h, fun i hi => (cut i (Nat.zero_le _) hi).trans decide_eq_true_iff⟩

theorem monotone (f : Format) (neg : Bool) {m n : Nat} (h : m ≤ n) (k : Nat) :
    magnitude f neg m k ≤ magnitude f neg n k := by
  apply Nat.le_of_not_lt
  intro contra
  let i := magnitude f neg n k
  have hi : i < f.inf := Nat.lt_of_lt_of_le contra (magnitude_spec f neg m k).1
  have lo := ((magnitude_spec f neg m k).2 i hi).mp contra
  have above : i < magnitude f neg n k := by
    apply ((magnitude_spec f neg n k).2 i hi).mpr
    have inc : rhs f neg m k i ≤ rhs f neg n k i :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
    omega
  exact Nat.lt_irrefl _ above

def check (B : Nat) (f : Format) (neg : Bool) (m k r : Nat) : Bool :=
  decide (0 < r ∧ r < f.inf ∧ 0 < den f neg (r-1) ∧ 0 < den f neg r) &&
  below B (num f neg (r-1)) (den f neg (r-1)) k m &&
  above B (num f neg r) (den f neg r) k m

theorem check_sound {B : Nat} {f : Format} {neg : Bool} {m k r : Nat}
    (hb : 0 < B) (h : check B f neg m k r) : magnitude f neg m k = r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hfin, h1, h2⟩, l⟩, u⟩ := h
  have hl : lhs f neg k (r-1) < rhs f neg m k (r-1) := below_sound hb h1 l
  have hh : rhs f neg m k r < lhs f neg k r := above_sound hb h2 u
  have low := ((magnitude_spec f neg m k).2 (r-1) (by omega)).mpr (.inl hl)
  have high := (magnitude_spec f neg m k).2 r hfin
  omega

/-- Sign is inherited from x, including the sign of an input zero. -/
def exp2m1 (f : Format) (x : Nat) :=
  let neg := decide (binary32.sign ≤ x)
  let m := value binary32.n (x % binary32.sign)
  (if neg then f.sign else 0) + magnitude f neg m binary32.q

def cert (f : Format) (x r : Nat) : Bool :=
  let neg := decide (binary32.sign ≤ x)
  let s := if neg then f.sign else 0
  decide (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf ∧ s ≤ r) &&
    check (2^384) f neg (value binary32.n (x % binary32.sign)) binary32.q (r-s)

theorem certified {f : Format} {x r : Nat} (h : cert f x r) : exp2m1 f x = r := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold exp2m1
  dsimp only
  rw [check_sound (Nat.pow_pos (by decide)) h.2]
  simp only [decide_eq_true_eq]
  exact Nat.add_sub_of_le h.1.2.2

private theorem input_mono (neg : Bool) {i j : Nat} (h : i ≤ j) :
    magnitude binary32 neg (value binary32.n i) binary32.q ≤
    magnitude binary32 neg (value binary32.n j) binary32.q := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact Nat.le_refl _
  · exact monotone _ _ (Nat.le_of_lt (increasing binary32.nt lt)) _

/-- The boundary of -1 is exactly -(1 - 2^-25). The tie belongs to -1. -/
private theorem tie (k : Nat) :
    lhs binary32 true k 0x3f7fffff = rhs binary32 true (25 * 2^k) k 0x3f7fffff := by
  have exactCut : num binary32 true 0x3f7fffff =
      2^25 * den binary32 true 0x3f7fffff := by decide +kernel
  unfold lhs rhs
  rw [exactCut, Nat.mul_pow, Nat.pow_mul 2 25]

private theorem negative_bound (m : Nat) :
    magnitude binary32 true m binary32.q ≤ 0x3f800000 := by
  have hi := (magnitude_spec binary32 true m binary32.q).2 0x3f800000 (by decide)
  have below := miss (f := binary32) (i := 0x3f800000) (by decide +kernel) m binary32.q
  omega

private theorem at_neg25 :
    magnitude binary32 true (value binary32.n 0x41c80000) binary32.q = 0x3f800000 := by
  have h : value binary32.n 0x41c80000 = 25 * 2^binary32.q := by decide
  rw [h]
  have hi := negative_bound (25 * 2^binary32.q)
  have lo := ((magnitude_spec binary32 true (25 * 2^binary32.q) binary32.q).2
    0x3f7fffff (by decide)).mpr (.inr ⟨tie _, by decide⟩)
  exact Nat.le_antisymm hi lo

private theorem not_crossed {f : Format} {neg : Bool} {m k i : Nat}
    (hi : i < f.inf) (hd : 0 < den f neg i)
    (h : above (2^256) (num f neg i) (den f neg i) k m) :
    magnitude f neg m k ≤ i := by
  have strict : rhs f neg m k i < lhs f neg k i := above_sound (by decide) hd h
  exact Nat.le_of_not_lt fun gt =>
    (((magnitude_spec f neg m k).2 i hi).mp gt).elim (Nat.lt_asymm strict)
      fun eq => Nat.ne_of_lt strict eq.1.symm

private theorem crossed {f : Format} {neg : Bool} {m k i : Nat}
    (hi : i < f.inf) (hd : 0 < den f neg i)
    (h : below (2^256) (num f neg i) (den f neg i) k m) :
    i < magnitude f neg m k :=
  ((magnitude_spec f neg m k).2 i hi).mpr (.inl (below_sound (by decide) hd h))

private theorem before_neg25 :
    magnitude binary32 true (value binary32.n 0x41c7ffff) binary32.q < 0x3f800000 :=
  Nat.lt_succ_of_le (not_crossed (i := 0x3f7fffff) (by decide) (by decide) (by decide +kernel))

/-- For negative finite input magnitude i, exactly i ≥ 25 rounds to -1. -/
theorem negative_plateau (i : Nat) :
    magnitude binary32 true (value binary32.n i) binary32.q = 0x3f800000 ↔
      0x41c80000 ≤ i := by
  constructor
  · intro eq
    apply Nat.le_of_not_lt
    intro h
    have lt := Nat.lt_of_le_of_lt (input_mono true (show i ≤ 0x41c7ffff by omega)) before_neg25
    exact Nat.ne_of_lt lt eq
  · intro ge
    exact Nat.le_antisymm (negative_bound _) (at_neg25 ▸ input_mono true ge)

private theorem at_128 :
    magnitude binary32 false (value binary32.n 0x43000000) binary32.q = binary32.inf := by
  exact Nat.le_antisymm (magnitude_spec ..).1
    (crossed (i := binary32.last) (by decide) (by decide) (by decide +kernel))

private theorem before_128 :
    magnitude binary32 false (value binary32.n 0x42ffffff) binary32.q < binary32.inf :=
  Nat.lt_succ_of_le (not_crossed (i := binary32.last) (by decide) (by decide) (by decide +kernel))

/-- The overflow threshold for nonnegative binary32 inputs is exactly 128. -/
theorem overflow (i : Nat) :
    magnitude binary32 false (value binary32.n i) binary32.q = binary32.inf ↔
      0x43000000 ≤ i := by
  constructor
  · intro eq
    apply Nat.le_of_not_lt
    intro h
    have lt := Nat.lt_of_le_of_lt (input_mono false (show i ≤ 0x42ffffff by omega)) before_128
    exact Nat.ne_of_lt lt eq
  · intro ge
    exact Nat.le_antisymm (magnitude_spec ..).1 (at_128 ▸ input_mono false ge)

end AsIf.Exp2m1Boundary
