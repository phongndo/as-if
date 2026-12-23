import AsIf.MathCore.Exp2m1Near
import AsIf.MathCore.SinpiTiny

/-! The branch of `as_if_exp2m1f_cr` for `|x| < 2^-51`: `ln 2` times the significand of `x`, scaled once. -/

namespace AsIf.Exp2m1
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi

set_option exponentiation.threshold 500

/-- **The pair `m*ln 2`** for a significand `1 ≤ m ≤ 2`, as `mul_ln`. -/
theorem mul_one_ln {x : W} {A : Rat} (fx : finite x) (pos : rv x = A) (A1 : 1 ≤ A) (A2 : A ≤ 2)
    (dx : (2^21 : Int) ∣ val x) :
    Exp.Pair (asif_df_mul_f ln2 x).hi (asif_df_mul_f ln2 x).lo ∧
      Within (rv (asif_df_mul_f ln2 x).hi + rv (asif_df_mul_f ln2 x).lo - rv x*(11629080/2^24 - 8577800/2^52))
        (73/100*A/2^48) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny = 1/2^149 := rfl
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨h1, h2⟩ := ln2_words
  have f1 : finite (0x3f317218#32 : W) := by unfold finite; decide
  have f2 : finite (0xb102e308#32 : W) := by unfold finite; decide
  have tA : tiny ≤ A/2^98 := by rw [t1]; grind
  have wx : Within (rv x) A := by unfold Within; rw [pos]; constructor <;> grind
  have e : asif_df_mul_f ln2 x = asif_df_fast2sum (fmul 0x3f317218#32 x)
      (fmaf 0xb102e308#32 x (fmaf 0x3f317218#32 x (fneg (fmul 0x3f317218#32 x)))) := rfl
  rw [e]
  clear e
  obtain ⟨g1, n1⟩ := mul_near (B := 11629080/2^24*A) f1 fx
    (by rw [h1]; unfold Within at *; constructor <;> grind) (by grind)
  obtain ⟨g2, n2⟩ := ln2_exact fx dx g1
  generalize fmul 0x3f317218#32 x = p at *
  generalize fmaf 0x3f317218#32 x (fneg p) = e at *
  rw [h1] at n1 n2
  obtain ⟨g3, n3⟩ := fma_near (B := 8577800/2^52*A + (u*(11629080/2^24*A) + tiny)) f2 fx g2
    (by rw [h2, n2]; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  rw [h2, n2] at n3
  generalize fmaf 0xb102e308#32 x e = q at *
  have wq : Within (rv q) (A/2^24) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have bp : 69/100*A ≤ rv p ∨ rv p ≤ -(69/100*A) := by
    rw [hu] at *; unfold Within at *
    rw [pos] at n1
    left; grind
  have r := fast_exact (S := 6932/10000*A) g1 g3 (order_words wq bp (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wq.mono (by grind)) (by grind) (by grind)
  dsimp only at r
  obtain ⟨rp, re, -⟩ := r
  refine ⟨rp, ?_⟩
  rw [re]; rw [hu] at *; unfold Within at *; constructor <;> grind

theorem split_eq (x : W) : Power.split x = Sincos.splitOf (x &&& 0x7fffffff#32) := by
  unfold Power.split Sincos.splitOf; rfl

/-- **The branch for `|x| < 2^-51`.** With `|x| = M/2^23*2^-K`, the result is the sign of `x` on the
pair `t`, close to `M/2^23*ln 2`, scaled by `2^-K`. -/
theorem tiny_parts {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x26000000) :
    ∃ (M K : Nat) (t : DF) (k : W), 2^23 ≤ M ∧ M < 2^24 ∧ 52 ≤ K ∧ K ≤ 149 ∧ k.toInt = -(K:Int) ∧
      value F.n (x.toNat % 2^31)*2^K = M*2^126 ∧
      Power.tiny ln2 x = (x &&& 0x80000000#32) ||| asif_mc_scale_df_pow2 t k ∧
      Exp.Pair t.hi t.lo ∧
      Within (rv t.hi + rv t.lo - (M:Rat)/2^23*(11629080/2^24 - 8577800/2^52)) (73/100*((M:Rat)/2^23)/2^48) := by
  have ax : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  obtain ⟨M, K, m1, m2, k1, k2, e1, e2, e3⟩ := Sincos.split_spec (ax := x &&& 0x7fffffff#32)
    (by rw [ax]; exact pos) (by rw [ax]; omega)
  rw [ax] at e3
  have K52 : 52 ≤ K := by
    have v : value F.n (x.toNat % 2^31) < value F.n 0x26000000 := value_strict lt
    rw [show value F.n 0x26000000 = 2^98 by decide +kernel] at v
    apply Nat.le_of_not_lt
    intro n
    have p : 2^K ≤ 2^51 := Nat.pow_le_pow_right (by decide) (by omega)
    have a : value F.n (x.toNat % 2^31)*2^K < 2^98*2^K := Nat.mul_lt_mul_of_pos_right v (Nat.pow_pos (by decide))
    have b : 2^98*2^K ≤ 2^98*2^51 := Nat.mul_le_mul_left _ p
    have c : 2^23*2^126 ≤ M*2^126 := Nat.mul_le_mul_right _ m1
    omega
  obtain ⟨fm, vm⟩ := Sincos.val_one e1 m1 m2
  have rm : rv (Power.split x).1 = (M:Rat)/2^23 := by
    rw [split_eq]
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
    rw [split_eq, vm]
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
  obtain ⟨tp, tv⟩ := mul_one_ln (by rw [split_eq]; exact fm) rm Mq1 Mq2 dm
  rw [rm] at tv
  refine ⟨M, K, asif_df_mul_f ln2 (Power.split x).1, (Power.split x).2, m1, m2, K52, k2, ?_, e3, rfl, tp, tv⟩
  rw [split_eq]; exact e2

end AsIf.Exp2m1
