import AsIf.Float.IEEE754

/-!
Compare a positive rational a/b with the positive 2^k-th root of 2^m.
Repeated squaring of a/b at fixed precision keeps the intermediate
integers small. Exponents are *data*, never materialized powers during
a certificate check. Soundness is stated using exact natural powers.

For binary32 exp2 this is the entire analytic question at a rounding
boundary. Reverse the comparison and take reciprocals for negative x.
-/

namespace AsIf.DyadicPower

structure Estimate where
  digits : Nat
  shift : Nat

/-- The estimate in units 1/B. -/
def Estimate.raw (v : Estimate) : Nat := v.digits * 2^v.shift

private def directed (up : Bool) (x y : Nat) : Prop := if up then y ≤ x else x ≤ y

private def div (up : Bool) (x y : Nat) : Nat := x / y + (if up then 1 else 0)

private theorem div_bound (up : Bool) (x : Nat) {y : Nat} (hy : 0 < y) :
    directed up (div up x y * y) x := by
  cases up
  · exact Nat.div_mul_le_self x y
  · rw [Nat.mul_comm]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ x hy)

/-- Extract a power of two before rounding the squared digits. Correctness
does not require the estimate to stay in a normalized range. -/
private def square (up : Bool) (B : Nat) (v : Estimate) : Estimate :=
  let d := v.digits ^ 2
  let t := if 2*B*B ≤ d then 1 else 0
  ⟨div up d (B * 2^t), t + v.shift * 2⟩

private theorem directed.mul {up : Bool} {x y : Nat} (h : directed up x y) (n : Nat) :
    directed up (x*n) (y*n) := by
  cases up <;> exact Nat.mul_le_mul_right _ h

private theorem directed.pow {up : Bool} {x y : Nat} (h : directed up x y) (n : Nat) :
    directed up (x^n) (y^n) := by
  cases up <;> exact Nat.pow_le_pow_left h n

private theorem directed.trans {up : Bool} {x y z : Nat}
    (h : directed up x y) (g : directed up y z) : directed up x z := by
  cases up
  · exact Nat.le_trans h g
  · exact Nat.le_trans g h

private theorem square_bound (up : Bool) {B : Nat} (hb : 0 < B) (v : Estimate) :
    directed up ((square up B v).raw * B) (v.raw ^ 2) := by
  let t := if 2*B*B ≤ v.digits^2 then 1 else 0
  have h := (div_bound up (v.digits ^ 2) (Nat.mul_pos hb
    (show 0 < 2^t from Nat.pow_pos (by decide)))).mul (2^(v.shift*2))
  unfold Estimate.raw square
  dsimp only
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
  have heq (x a b : Nat) : x * (a*b) * B = x * (B*a) * b := by ac_rfl
  rw [heq]
  exact h

/-- Outward bounds for (a/b)^(2^k) with a common scale B. -/
def estimate (up : Bool) (B a b : Nat) : Nat → Estimate
  | 0 =>
    let e := (a / b).log2
    ⟨div up (a*B) (b*2^e), e⟩
  | k+1 => square up B (estimate up B a b k)

private theorem estimate_bound (up : Bool) {B a b : Nat} (hB : 0 < B) (hb : 0 < b) (k : Nat) :
    directed up ((estimate up B a b k).raw * b^(2^k)) (a^(2^k) * B) := by
  induction k with
  | zero =>
    simp only [estimate, Estimate.raw, Nat.pow_zero, Nat.pow_one]
    rw [Nat.mul_assoc, Nat.mul_comm _ b]
    exact div_bound up _ (Nat.mul_pos hb (Nat.pow_pos (by decide)))
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_mul, estimate]
    have hs := (square_bound up hB (estimate up B a b k)).mul ((b^(2^k))^2)
    have h := ih.pow 2
    rw [Nat.mul_pow, Nat.mul_pow] at h
    have ht := hs.trans h
    rw [Nat.mul_right_comm _ B, Nat.pow_two B, ← Nat.mul_assoc] at ht
    cases up <;> exact Nat.le_of_mul_le_mul_right ht hB

/-- Sufficient strict inequalities. A false test is inconclusive. -/
def below (B a b k m : Nat) : Bool :=
  let v := estimate true B a b k
  decide (v.shift < m ∧ v.digits < 2*B)

def above (B a b k m : Nat) : Bool :=
  let v := estimate false B a b k
  decide (m ≤ v.shift ∧ B < v.digits ∨ m < v.shift ∧ B ≤ v.digits)

theorem below_sound {B a b k m : Nat} (hB : 0 < B) (hb : 0 < b)
    (test : below B a b k m) : a^(2^k) < 2^m * b^(2^k) := by
  let v := estimate true B a b k
  have h : v.shift < m ∧ v.digits < 2*B := of_decide_eq_true test
  have u : a^(2^k) * B ≤ v.raw * b^(2^k) := estimate_bound true hB hb k
  have hv : v.raw < 2^m * B := by
    calc
      v.raw < 2*B*2^v.shift := Nat.mul_lt_mul_of_pos_right h.2 (Nat.pow_pos (by decide))
      _ = 2^(v.shift+1) * B := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 2^m * B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.1)
  apply Nat.lt_of_mul_lt_mul_right (a := B)
  rw [Nat.mul_right_comm (2^m)]
  exact Nat.lt_of_le_of_lt u (Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos hb))

theorem above_sound {B a b k m : Nat} (hB : 0 < B) (hb : 0 < b)
    (test : above B a b k m) : 2^m * b^(2^k) < a^(2^k) := by
  let v := estimate false B a b k
  have h : m ≤ v.shift ∧ B < v.digits ∨ m < v.shift ∧ B ≤ v.digits := of_decide_eq_true test
  have l : v.raw * b^(2^k) ≤ a^(2^k) * B := estimate_bound false hB hb k
  have hv : 2^m * B < v.raw := by
    rw [Nat.mul_comm]
    rcases h with h | h
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.1))
        (Nat.mul_lt_mul_of_pos_right h.2 (Nat.pow_pos (by decide)))
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h.1) hB)
        (Nat.mul_le_mul_right _ h.2)
  apply Nat.lt_of_mul_lt_mul_right (a := B)
  rw [Nat.mul_right_comm (2^m)]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos hb)) l

/-- Rational comparisons when the estimated power is small enough to
materialize its exponent. The estimates themselves are directed. -/
theorem lower {B a b : Nat} (hB : 0 < B) (hb : 0 < b) (k : Nat) :
    (estimate false B a b k).raw * b^(2^k) ≤ a^(2^k) * B :=
  estimate_bound false hB hb k

theorem upper {B a b : Nat} (hB : 0 < B) (hb : 0 < b) (k : Nat) :
    a^(2^k) * B ≤ (estimate true B a b k).raw * b^(2^k) :=
  estimate_bound true hB hb k

end AsIf.DyadicPower
