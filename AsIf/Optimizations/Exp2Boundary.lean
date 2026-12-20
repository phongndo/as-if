import AsIf.Optimizations.DyadicPower

/-!
Rounding 2^x for finite binary inputs without an approximation to ln 2.

For x = ±m / 2^k the exact output y is the unique positive root of
y^(2^k) = 2^m or 1/2^m. Compare the grid midpoints by raising them to
this integer power and clearing both denominators. These exact cuts
are a specification, not an efficient way to evaluate the function.
-/

namespace AsIf.Exp2Boundary

open Grid Format DyadicPower

def midpoint (f : Format) (i : Nat) := value f.n i + value f.n (i+1)
def divisor (f : Format) := 2^(f.q+1)

def left (f : Format) (neg : Bool) (m k i : Nat) :=
  midpoint f i ^ (2^k) * (if neg then 2^m else 1)

def right (f : Format) (neg : Bool) (m k : Nat) :=
  divisor f ^ (2^k) * (if neg then 1 else 2^m)

def crosses (f : Format) (neg : Bool) (m k i : Nat) : Bool :=
  decide (left f neg m k i < right f neg m k ∨
    (left f neg m k i = right f neg m k ∧ i % 2 = 1))

def rounded (f : Format) (neg : Bool) (m k : Nat) :=
  bisect (crosses f neg m k) 0 f.inf

theorem rounded_spec (f : Format) (neg : Bool) (m k : Nat) :
    rounded f neg m k ≤ f.inf ∧
    ∀ i < f.inf, i < rounded f neg m k ↔
      left f neg m k i < right f neg m k ∨
      (left f neg m k i = right f neg m k ∧ i % 2 = 1) := by
  have init : Initial (crosses f neg m k) := by
    intro i j hij
    have h : left f neg m k i < left f neg m k j := by
      have inc : midpoint f i < midpoint f j :=
        Nat.add_lt_add (increasing f.nt hij) (increasing f.nt (Nat.succ_lt_succ hij))
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_left inc (Nat.ne_of_gt (Nat.pow_pos (by decide))))
        (by split; exact Nat.pow_pos (by decide); decide)
    simp only [crosses, decide_eq_true_eq]
    omega
  obtain ⟨_, h, cut⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨h, fun i hi => (cut i (Nat.zero_le _) hi).trans decide_eq_true_iff⟩

private theorem midpoint_pos (f : Format) (i : Nat) : 0 < midpoint f i :=
  Nat.add_pos_right _ (Nat.lt_of_le_of_lt (Nat.zero_le _)
    (increasing f.nt (Nat.lt_succ_self i)))

/-- Sufficient certificate for an interior, strictly rounded result.
For negative arguments the two reciprocal comparisons exchange roles. -/
def check (B : Nat) (f : Format) (neg : Bool) (m k r : Nat) : Bool :=
  decide (0 < r ∧ r < f.inf) &&
  if neg then
    above B (divisor f) (midpoint f (r-1)) k m && below B (divisor f) (midpoint f r) k m
  else
    below B (midpoint f (r-1)) (divisor f) k m && above B (midpoint f r) (divisor f) k m

theorem check_sound {B : Nat} {f : Format} {neg : Bool} {m k r : Nat}
    (hb : 0 < B) (h : check B f neg m k r) : rounded f neg m k = r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hfin⟩, cert⟩ := h
  have hd : 0 < divisor f := Nat.pow_pos (by decide)
  have bounds : left f neg m k (r-1) < right f neg m k ∧
      right f neg m k < left f neg m k r := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at cert
      simp only [left, right, Bool.false_eq_true, ↓reduceIte, Nat.mul_one,
        Nat.mul_comm _ (2^m)]
      exact ⟨below_sound hb hd cert.1, above_sound hb hd cert.2⟩
    · simp only [↓reduceIte, Bool.and_eq_true] at cert
      simp only [left, right, ↓reduceIte, Nat.mul_one, Nat.mul_comm _ (2^m)]
      exact ⟨above_sound hb (midpoint_pos f _) cert.1, below_sound hb (midpoint_pos f _) cert.2⟩
  have low := ((rounded_spec f neg m k).2 (r-1) (by omega)).mpr (.inl bounds.1)
  have high := (rounded_spec f neg m k).2 r hfin
  omega

/-- Finite binary32 input bits, positive output magnitude in format f.
Signed zeros have the same value. The last grid point represents overflow. -/
def exp2 (f : Format) (x : Nat) :=
  rounded f (decide (binary32.sign ≤ x))
    (value binary32.n (x % binary32.sign)) binary32.q

def cert (f : Format) (x r : Nat) : Bool :=
  decide (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf) &&
  check (2^256) f (decide (binary32.sign ≤ x))
    (value binary32.n (x % binary32.sign)) binary32.q r

theorem certified {f : Format} {x r : Nat} (h : cert f x r) : exp2 f x = r :=
  check_sound (Nat.pow_pos (by decide)) (Bool.and_eq_true _ _ |>.mp h).2

/-- Direct binary32 rounding and rounding through binary64 give different
words at both missed inputs. The binary64-to-binary32 step uses the
project's exact format conversion. -/
theorem double_rounding :
    exp2 binary32 0x3b429d37 = 0x3f804385 ∧
    exp2 binary64 0x3b429d37 = 0x3ff0087090000000 ∧
    IEEE754.f64ToF32Mode .rn (exp2 binary64 0x3b429d37) = 0x3f804384 ∧
    exp2 binary32 0xbcf3a937 = 0x3f7ac6b1 ∧
    exp2 binary64 0xbcf3a937 = 0x3fef58d610000000 ∧
    IEEE754.f64ToF32Mode .rn (exp2 binary64 0xbcf3a937) = 0x3f7ac6b0 := by
  have a : exp2 binary64 0x3b429d37 = 0x3ff0087090000000 := certified (by decide +kernel)
  have b : exp2 binary64 0xbcf3a937 = 0x3fef58d610000000 := certified (by decide +kernel)
  rw [a, b]
  exact ⟨certified (by decide +kernel), rfl, by decide +kernel,
    certified (by decide +kernel), rfl, by decide +kernel⟩

end AsIf.Exp2Boundary
