import AsIf.MathCore.Exp10m1Near
import AsIf.MathCore.Exp2m1Tiny

/-! The branch of `as_if_exp10m1f_cr` for `|x| < 2^-53`: `ln 10` times the significand of `x`, scaled once. -/

namespace AsIf.Exp10m1
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi

set_option exponentiation.threshold 500

/-- **The branch for `|x| < 2^-53`.** With `|x| = M/2^23*2^-K`, the result is the sign of `x` on the
pair `t`, close to `M/2^23*ln 10`, scaled by `2^-K`. -/
theorem tiny_parts {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x25000000) :
    ∃ (M K : Nat) (t : DF) (k : W), 2^23 ≤ M ∧ M < 2^24 ∧ 54 ≤ K ∧ K ≤ 149 ∧ k.toInt = -(K:Int) ∧
      value F.n (x.toNat % 2^31)*2^K = M*2^126 ∧
      Power.tiny ln10 x = (x &&& 0x80000000#32) ||| asif_mc_scale_df_pow2 t k ∧
      Exp.Pair t.hi t.lo ∧
      Within (rv t.hi + rv t.lo - (M:Rat)/2^23*(4828871/2^21 - 9000285/2^48)) (285/100*((M:Rat)/2^23)/2^48) := by
  have ax : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  obtain ⟨M, K, m1, m2, k1, k2, e1, e2, e3⟩ := Sincos.split_spec (ax := x &&& 0x7fffffff#32)
    (by rw [ax]; exact pos) (by rw [ax]; omega)
  rw [ax] at e3
  have K54 : 54 ≤ K := by
    have v : value F.n (x.toNat % 2^31) < value F.n 0x25000000 := value_strict lt
    rw [show value F.n 0x25000000 = 2^96 by decide +kernel] at v
    apply Nat.le_of_not_lt
    intro n
    have p : 2^K ≤ 2^53 := Nat.pow_le_pow_right (by decide) (by omega)
    have a : value F.n (x.toNat % 2^31)*2^K < 2^96*2^K := Nat.mul_lt_mul_of_pos_right v (Nat.pow_pos (by decide))
    have b : 2^96*2^K ≤ 2^96*2^53 := Nat.mul_le_mul_left _ p
    have c : 2^23*2^126 ≤ M*2^126 := Nat.mul_le_mul_right _ m1
    omega
  obtain ⟨fm, vm⟩ := Sincos.val_one e1 m1 m2
  have rm : rv (Power.split x).1 = (M:Rat)/2^23 := by
    rw [Exp2m1.split_eq]
    unfold rv
    rw [vm, Rat.intCast_natCast, Rat.natCast_mul, show ((2^126 : Nat) : Rat) = 2^126 by decide +kernel]
    have : (2:Rat)^149 = 2^126*2^23 := by decide +kernel
    rw [this]
    have q1 : (2:Rat)^126 ≠ 0 := by decide +kernel
    have q2 : (2:Rat)^23 ≠ 0 := by decide +kernel
    generalize (2:Rat)^126 = B at *
    generalize (2:Rat)^23 = C at *
    grind
  have dm : (2^21 : Int) ∣ val (Power.split x).1 := by
    rw [Exp2m1.split_eq, vm]
    refine ⟨(M:Int)*2^105, ?_⟩
    rw [Int.natCast_mul, Int.natCast_pow, show ((2:Nat):Int)^126 = 2^21*2^105 by decide +kernel]
    generalize (2:Int)^21 = A
    generalize (2:Int)^105 = B
    grind
  have Mq1 : (1:Rat) ≤ (M:Rat)/2^23 := by
    have : ((2^23 : Nat) : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr m1
    push_cast at this; grind
  have Mq2 : (M:Rat)/2^23 ≤ 2 := by
    have : (M : Rat) ≤ ((2^24 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    push_cast at this; grind
  obtain ⟨tp, tv, -⟩ := mul_ln (by rw [Exp2m1.split_eq]; exact fm) (.inl rm) (by grind) Mq2 dm
  rw [rm] at tv
  refine ⟨M, K, asif_df_mul_f ln10 (Power.split x).1, (Power.split x).2, m1, m2, K54, k2, ?_, e3, rfl, tp, tv⟩
  rw [Exp2m1.split_eq]; exact e2

end AsIf.Exp10m1
