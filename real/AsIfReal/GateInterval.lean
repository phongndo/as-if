import AsIf.Optimizations.DividePromote
import AsIf.Optimizations.GateInterval
import AsIfReal.Exp
import AsIfReal.Math64.Nearest

/-!
The generated binary32 exponential discharges the hypotheses of the
half-interval theorem. Finite inputs use correct rounding, including
underflow and overflow. The two infinities and NaNs use the special cases
of the same generated function. No property of a system expf is assumed.
-/

namespace AsIfReal.GateInterval

open AsIf AsIf.EFT.Lane AsIf.MathCore AsIf.Ordered AsIf.ActivationGate

/- `MonoSpec` quantifies over naturals. Outside binary32, the format
classifies the sign by a lower bound, so truncation alone would change it.
Repack those fields and prove that the ordered key is unchanged. -/
private def input (x : ℕ) : W :=
  BitVec.ofNat 32 (F.pack (decide (F.sign ≤ x)) (x % F.sign))

private theorem pack_bound (s : Bool) (x : ℕ) : F.pack s (x % F.sign) < 2^32 := by
  unfold Format.pack
  rw [F_sign]
  split <;> omega

private theorem input_key (x : ℕ) : word F (input x).toNat = word F x := by
  have h : x % F.sign < F.sign := Nat.mod_lt _ (by decide)
  rw [input, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack_bound _ _)]
  unfold word Format.rank
  rw [Format.classify_pack _ h, (Format.packed _ h).1]
  simp only [Format.classify, decide_eq_true_eq, ge_iff_le]

private theorem input_word {x : ℕ} (hx : x < 2^32) : input x = BitVec.ofNat 32 x := by
  unfold input Format.pack
  rw [F_sign]
  congr 1
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem nonnan {x : W} (hx : 1 ≤ word F x.toNat) :
    x = 0xff800000#32 ∨ finite x ∨ x = 0x7f800000#32 := by
  have h : x.toNat % F.sign ≤ F.inf := le_of_not_gt fun h => by
    rw [word_nan h] at hx
    omega
  rcases Nat.lt_or_eq_of_le h with lt | eq
  · exact .inr (.inl lt)
  rw [F_sign, F_inf] at eq
  have := x.isLt
  by_cases neg : 2^31 ≤ x.toNat
  · left
    apply BitVec.eq_of_toNat_eq
    change x.toNat = 0xff800000
    omega
  · right
    right
    apply BitVec.eq_of_toNat_eq
    change x.toNat = 0x7f800000
    omega

private theorem finite_key {x : W} (hx : finite x) :
    1 < word F x.toNat ∧ word F x.toNat < top F := by
  unfold finite at hx
  rw [word_of_nonnan F x.isLt hx.le]
  unfold signed zero top
  split <;> omega

private theorem exp_bound {x : W} (hx : 1 ≤ word F x.toNat) :
    (as_if_expf_cr x).toNat ≤ F.inf := by
  rcases nonnan hx with rfl | fx | rfl
  · rw [expf_special.2.1]
    decide
  · exact (expf_correct fx).1
  · rw [expf_special.1]
    decide

private theorem exp_key {x : W} (hx : 1 ≤ word F x.toNat) :
    word F (as_if_expf_cr x).toNat = zero F + (as_if_expf_cr x).toNat :=
  word_pack F false (exp_bound hx)

/-- Numerical order includes both zero signs and both infinities. The
result has no sign bit, so its word order agrees with numerical order. -/
theorem exp_mono {x y : W} (hx : 1 ≤ word F x.toNat) (h : word F x.toNat ≤ word F y.toNat) :
    (as_if_expf_cr x).toNat ≤ (as_if_expf_cr y).toNat := by
  have hy := hx.trans h
  rcases nonnan hx with rfl | fx | rfl
  · rw [expf_special.2.1]
    exact Nat.zero_le _
  · rcases nonnan hy with rfl | fy | rfl
    · exact absurd h (not_le_of_gt (finite_key fx).1)
    · refine Math64.Nearest.mono (Math64.nearest32_iff.mpr (expf_correct fx))
        (Math64.nearest32_iff.mpr (expf_correct fy)) (Real.exp_le_exp.mpr ?_)
      have v : val x ≤ val y := (fle_iff fx fy).mp (decide_eq_true ⟨hx, h⟩)
      unfold real
      exact div_le_div_of_nonneg_right (by exact_mod_cast v) (by positivity)
    · rw [expf_special.1]
      exact exp_bound hx
  · rcases nonnan hy with rfl | fy | rfl
    · exact absurd h (by decide)
    · exact absurd h (not_le_of_gt (finite_key fy).2)
    · exact le_rfl

/-- Extend the generated exponential to the natural-number input convention
of the comparison model. -/
def expWord (x : ℕ) : ℕ := (as_if_expf_cr (input x)).toNat

private theorem exp_nonneg (x : ℕ) (hx : 1 ≤ word F x) : zero F ≤ word F (expWord x) := by
  rw [← input_key x] at hx
  rw [expWord, exp_key hx]
  exact Nat.le_add_right _ _

private theorem exp_order : MonotoneCompare.MonoSpec F expWord 1 := by
  refine ⟨le_rfl, by decide, ?_, ?_, ?_⟩
  · intro x hx
    rw [← input_key x] at hx
    have nan : F.inf < (input x).toNat % F.sign := by
      by_contra! h
      rw [word_of_nonnan F (input x).isLt h] at hx
      unfold signed zero at hx
      split at hx <;> omega
    exact word_nan (f := F) (nan := expWord x) (expf_special.2.2 _ nan)
  · exact fun x hx => lt_of_lt_of_le (by decide : 0 < zero F) (exp_nonneg x hx)
  · intro x y hx h
    rw [← input_key x] at hx h
    rw [← input_key y] at h
    rw [expWord, expWord, exp_key hx, exp_key (hx.trans h)]
    exact Nat.add_le_add_left (exp_mono hx h) _

/-- Evaluate the generated code at the two adjacent pairs. -/
theorem exp_half : HalfExp expWord := by
  refine ⟨exp_order, exp_nonneg, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Ordered equality after three nearest-even operations, for every
binary32 input. Both comparisons use the same word. -/
theorem sigmoid_eq_half (x : W) :
    ordEq F (ieeeSigmoid F 0x7fc00000 0x3f800000
      (fun i => (as_if_expf_cr (BitVec.ofNat 32 i)).toNat) x.toNat) 0x3f000000 =
        halfInterval x.toNat := by
  have h : ActivationGate.fneg F x.toNat < 2^32 := pack_bound _ _
  simpa only [ieeeSigmoid, expWord, input_word h] using
    ActivationGate.sigmoid_eq_half exp_half x.toNat

/- Relate the interchange-format operations to the word operations used
by the generated code, including the conversions back to 32 bits. -/
private theorem neg_bits (x : W) :
    BitVec.ofNat 32 (ActivationGate.fneg F x.toNat) = MathCore.fneg x := by
  have low : (neg x).toNat % 2^31 = x.toNat % 2^31 := by
    rw [neg, BitVec.toNat_xor, Nat.xor_mod_two_pow,
      show (0x80000000#32).toNat % 2^31 = 0 by decide, Nat.xor_zero]
  have high := neg_zero_iff x
  rw [F_sign] at high
  have := (neg x).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ActivationGate.fneg F x.toNat < 2^32 from
    pack_bound _ _)]
  by_cases hx : 2^31 ≤ x.toNat <;>
    simp only [MathCore.fneg, ActivationGate.fneg, Format.pack, F_sign, hx,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> omega

private theorem add_bits (x y : W) :
    (fadd x y).toNat = IEEE754.fadd F .rn 0x7fc00000 x.toNat y.toNat := by
  have sum (a b : Fused.Exact) : a.add .nearest b = IEEE754.addExact .rn a b := by
    cases a <;> cases b <;> rfl
  have encode (a : Fused.Exact) :
      Fused.write F .nearest 0x7fc00000 a = IEEE754.writeMode F .rn 0x7fc00000 a := by
    cases a <;> rfl
  rw [fadd, add, BitVec.toNat_ofNat, show 2^32 = 2 * F.sign by decide, Nat.mod_eq_of_lt
    (Fused.write_bound (f := F) (nan := 0x7fc00000) (by decide) _ _), encode, sum]
  rfl

private theorem div_bits (x : W) :
    (fdiv 0x3f800000#32 x).toNat = IEEE754.fdiv F .rn 0x7fc00000 0x3f800000 x.toNat := by
  rw [fdiv, Real32.div, BitVec.toNat_ofNat, show 2^32 = 2 * F.sign by decide, Nat.mod_eq_of_lt
    (Division.Promote.divide_bound (f := F) (nan := 0x7fc00000) (by decide) _ _)]
  simp only [show (0x3f800000#32).toNat = 0x3f800000 by decide,
    Division.divide, IEEE754.fdiv, IEEE754.roundMag_rn,
    show ¬ F.inf < 0x3f800000 % F.sign by decide,
    show 0x3f800000 % F.sign ≠ F.inf by decide,
    show 0x3f800000 % F.sign ≠ 0 by decide,
    false_or, false_and, or_false, ↓reduceIte]

/-- The same Boolean using only the binary32 operations of `MathCore`.
The expression rounds exp, the sum and the quotient separately. -/
theorem staged_eq_half (x : W) :
    feq (fdiv 0x3f800000#32 (fadd 0x3f800000#32 (as_if_expf_cr (MathCore.fneg x))))
      0x3f000000#32 = (flt 0xb43fffff#32 x && fle x 0x33c00000#32) := by
  rw [feq, div_bits, add_bits, ← neg_bits]
  exact sigmoid_eq_half x

/-- Even the full less/equal/greater/unordered result against one
constant cannot determine this particular staged equality. -/
theorem one_comparison_insufficient (cut : ℕ) :
    ¬ Observation.Sufficient (fun x : W => comparison cut x.toNat)
      (fun x => feq (fdiv 0x3f800000#32 (fadd 0x3f800000#32
        (as_if_expf_cr (MathCore.fneg x)))) 0x3f000000#32) := by
  simp only [staged_eq_half]
  exact ActivationGate.one_comparison_insufficient cut

end AsIfReal.GateInterval
