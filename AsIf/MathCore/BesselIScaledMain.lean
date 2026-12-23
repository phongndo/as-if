import AsIf.MathCore.BesselIMain

/-! The parts that `as_if_i0ef_cr` and `as_if_i1ef_cr` share. -/

namespace AsIf.BesselI
open MathCore EFT.Lane Alg Erf

/-- The product of `v` with `e^(-a)`, below 8. -/
def nearOut (v : DF) (a : W) : W := asif_mc_scale_df_pow2
  (asif_df_mul v (asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32)).1) (asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32)).2

/-- `√(2πx)*e^(-x)*I_n x`: a polynomial below `2^26`, then `1 + c/x`, and 1 from `2^48` on. -/
def wideP (n : Nat) (a : W) : DF :=
  cond (flt a 0x4c800000#32)
    (cond (fle 0x41800000#32 a) (evalT (farT n 1) (farArg 1 a)) (evalT (farT n 3) (farArg 3 a)))
    (cond (BitVec.ult a 0x57800000#32)
      (asif_df_fast2sum 0x3f800000#32 (fdiv (cond (Nat.beq n 0) 0x3e000000#32 (fneg 0x3ec00000#32)) a)) (DF.mk 0x3f800000#32 0x00000000#32))

/-- The product with `1/√(2πx)`. -/
def wideOut (P : DF) (a : W) : W := asif_mc_scale_df_pow2 (farBase P a) ((-halfExpo a) - 1#32)

/-- The inputs whose results are closest to a midpoint, from `2^46` or `2^50` on: `a = 1.6518...*4^k`. -/
def isClosest (a : W) : Bool := (a &&& 0xffffff#32) == 0xd36d77#32
def closest (a : W) : W := 0x3f1eedec#32 - ((a - 0x3ed36d77#32) >>> 1)

/-! ### The code for the kernel -/

noncomputable def nearOutF (v : DF) (a : W) (k : W → Bool) : Bool :=
  forceWord (fneg a) fun b => Hyp.coreF b fun e h l => dfMulF v ⟨h, l⟩ fun r => Hyp.scaleF r.hi r.lo e k

theorem nearOutF_sound {v : DF} {a : W} {k : W → Bool} (h : nearOutF v a k = true) : k (nearOut v a) = true := by
  simp only [nearOutF, forceWord_eq] at h
  have h := Hyp.coreF_sound h
  simp only [dfMulF_eq] at h
  unfold nearOut
  generalize asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32) = r at *
  obtain ⟨⟨eh, el⟩, ek⟩ := r
  exact Expm1.scale_pair h

noncomputable def widePF {α : Type} (n : Nat) (a : W) (k : DF → α) : α :=
  cond (flt a 0x4c800000#32)
    (cond (fle 0x41800000#32 a) (farArgF 1 a fun u => polyF (farT n 1) u k) (farArgF 3 a fun u => polyF (farT n 3) u k))
    (cond (BitVec.ult a 0x57800000#32)
      (forceWord (cond (Nat.beq n 0) 0x3e000000#32 (fneg 0x3ec00000#32)) fun c => divF c a fun q => fastSumF 0x3f800000#32 q k)
      (k (DF.mk 0x3f800000#32 0x00000000#32)))

theorem widePF_eq {α : Type} (n : Nat) (a : W) (k : DF → α) : widePF n a k = k (wideP n a) := by
  unfold widePF wideP
  simp only [farArgF_eq, polyF_eq, forceWord_eq, divF_eq, fastSumF_eq]
  cases flt a 0x4c800000#32 <;> cases fle 0x41800000#32 a <;> cases BitVec.ult a 0x57800000#32 <;> rfl

/-- The result of `e^(-x)*I_n x` from 8 on. -/
noncomputable def wideF (n : Nat) (a : W) (k : W → Bool) : Bool :=
  widePF n a fun P => farBaseF P a fun b => forceWord ((-halfExpo a) - 1#32) fun w => forceInt w.toInt fun e =>
  Hyp.scaleF b.hi b.lo e k

theorem wideF_sound {n : Nat} {a : W} {k : W → Bool} (h : wideF n a k = true) : k (wideOut (wideP n a) a) = true := by
  simp only [wideF, widePF_eq, farBaseF_eq, forceWord_eq, forceInt_eq] at h
  exact Expm1.scale_pair h

end AsIf.BesselI
