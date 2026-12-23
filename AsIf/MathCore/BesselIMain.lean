import AsIf.MathCore.ErffPoly
import AsIf.MathCore.AtanMain
import AsIf.MathCore.Expm1Eval
import AsIf.MathCore.Expm1Main
import AsIf.MathCore.ExpPoints

/-! The parts that `as_if_i0f_cr`, `as_if_i1f_cr` and their scaled versions share. -/

namespace AsIf.BesselI
open MathCore EFT.Lane Alg Erf

variable {α : Type}

/-- The word `m/2^g` for `m` with 24 bits. -/
def wordOf (g m : Nat) : W := BitVec.ofNat 32 ((149-g)*2^23 + m)

/-! ### Small arguments -/

/-- `x²/8 - 1`. -/
def nearArg (a : W) : DF :=
  asif_df_mul_f (asif_df_add_f (asif_df_2prod a a) (fneg 0x41000000#32)) 0x3e000000#32

/-- `a - c`. -/
def segArg (c a : W) : DF := DF.mk (fsub a c) 0x00000000#32

def T04 : List DF := pairs ASIF_I0_0_4_HI ASIF_I0_0_4_LO
def T46 : List DF := pairs ASIF_I0_4_6_HI ASIF_I0_4_6_LO
def T68 : List DF := pairs ASIF_I0_6_8_HI ASIF_I0_6_8_LO
def U04 : List DF := pairs ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO
def U46 : List DF := pairs ASIF_I1_4_6_HI ASIF_I1_4_6_LO
def U68 : List DF := pairs ASIF_I1_6_8_HI ASIF_I1_6_8_LO

/-- `P(u)`. -/
def evalT (T : List DF) (u : DF) : DF := horner (fun p => asif_df_mul p u) T

/-! ### Large arguments -/

/-- `√(2πx)*e^(-x)*I_n x` as a polynomial in `32/x-1`, for `s = 1` and `x ≥ 16`, or in `32/x-3`. -/
def farT : Nat → Nat → List DF
  | 0, 1 => pairs ASIF_P0_0_16_HI ASIF_P0_0_16_LO
  | 0, _ => pairs ASIF_P0_16_8_HI ASIF_P0_16_8_LO
  | _, 1 => pairs ASIF_P1_0_16_HI ASIF_P1_0_16_LO
  | _, _ => pairs ASIF_P1_16_8_HI ASIF_P1_16_8_LO

def shiftOf (s : Nat) : W := cond (Nat.beq s 1) (fneg 0x3f800000#32) (fneg 0x40400000#32)

/-- `32/x - s`. -/
def farArg (s : Nat) (a : W) : DF := asif_df_add_f (asif_df_mul_f
  (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32)) 0x42000000#32) (shiftOf s)

/-- Half of the exponent, rounded down. -/
def halfExpo (a : W) : W := ((a >>> 23) - 127#32).sshiftRight 1

/-- `a/4^k`, between 1 and 4. -/
def mant (a : W) : W :=
  ((((a >>> 23) - 127#32) - (2#32 * halfExpo a) + 127#32) <<< 23) ||| (a &&& 0x7fffff#32)

/-- `√(2/π)`. -/
def rootTwoPi : DF := DF.mk 0x3f4c422a#32 0xb2c2bc9b#32

/-- `P*√(2/π)/√(a/4^k)`. -/
def farBase (P : DF) (a : W) : DF := asif_df_mul P (asif_df_mul (asif_bessel_inv_sqrt_norm (mant a)) rootTwoPi)

def farProd (P : DF) (a : W) : DF := asif_df_mul (farBase P a) (asif_exp_df_scaled (DF.mk a 0x00000000#32)).1

def farOut (P : DF) (a : W) : W := asif_mc_scale_df_pow2 (farProd P a)
  (((asif_exp_df_scaled (DF.mk a 0x00000000#32)).2 - halfExpo a) - 1#32)

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_bessel_inv_sqrt_norm

theorem eval04 (u : DF) : asif_ibessel_eval_df ASIF_I0_0_4_HI ASIF_I0_0_4_LO 12#32 u = evalT T04 u := by rfl
theorem eval46 (u : DF) : asif_ibessel_eval_df ASIF_I0_4_6_HI ASIF_I0_4_6_LO 14#32 u = evalT T46 u := by rfl
theorem eval68 (u : DF) : asif_ibessel_eval_df ASIF_I0_6_8_HI ASIF_I0_6_8_LO 14#32 u = evalT T68 u := by rfl
theorem eval04' (u : DF) : asif_ibessel_eval_df ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO 12#32 u = evalT U04 u := by rfl
theorem eval46' (u : DF) : asif_ibessel_eval_df ASIF_I1_4_6_HI ASIF_I1_4_6_LO 14#32 u = evalT U46 u := by rfl
theorem eval68' (u : DF) : asif_ibessel_eval_df ASIF_I1_6_8_HI ASIF_I1_6_8_LO 14#32 u = evalT U68 u := by rfl
theorem eval01 (u : DF) : asif_ibessel_eval_df ASIF_P0_0_16_HI ASIF_P0_0_16_LO 11#32 u = evalT (farT 0 1) u := by rfl
theorem eval03 (u : DF) : asif_ibessel_eval_df ASIF_P0_16_8_HI ASIF_P0_16_8_LO 12#32 u = evalT (farT 0 3) u := by rfl
theorem eval11 (u : DF) : asif_ibessel_eval_df ASIF_P1_0_16_HI ASIF_P1_0_16_LO 11#32 u = evalT (farT 1 1) u := by rfl
theorem eval13 (u : DF) : asif_ibessel_eval_df ASIF_P1_16_8_HI ASIF_P1_16_8_LO 12#32 u = evalT (farT 1 3) u := by rfl

/-! ### The code for the kernel -/

noncomputable def polyF (T : List DF) (u : DF) (k : DF → α) : α := hornerF (fun p k => dfMulF p u k) T k

theorem polyF_eq (T : List DF) (u : DF) (k : DF → α) : polyF T u k = k (evalT T u) :=
  hornerF_eq (g := fun p => asif_df_mul p u) (fun p k => dfMulF_eq p u k) T k

noncomputable def nearArgF (a : W) (k : DF → α) : α := twoProdF a a fun t => forceWord (fneg 0x41000000#32) fun c =>
  dfAddWordF t c fun t => dfMulWordF t 0x3e000000#32 k

theorem nearArgF_eq (a : W) (k : DF → α) : nearArgF a k = k (nearArg a) := by
  simp only [nearArgF, twoProdF_eq, forceWord_eq, dfAddWordF_eq, dfMulWordF_eq, nearArg]

noncomputable def segArgF (c a : W) (k : DF → α) : α := subF a c fun u => k (DF.mk u 0x00000000#32)

theorem segArgF_eq (c a : W) (k : DF → α) : segArgF c a k = k (segArg c a) := by
  simp only [segArgF, subF_eq, segArg]

noncomputable def farArgF (s : Nat) (a : W) (k : DF → α) : α :=
  dfDivF (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32) fun v => dfMulWordF v 0x42000000#32 fun v =>
  forceWord (shiftOf s) fun c => dfAddWordF v c k

theorem farArgF_eq (s : Nat) (a : W) (k : DF → α) : farArgF s a k = k (farArg s a) := by
  simp only [farArgF, dfDivF_eq, dfMulWordF_eq, forceWord_eq, dfAddWordF_eq, farArg]

noncomputable def rootF (x : W) (k : DF → α) : α :=
  sqrtF x fun r => divF 0x3f800000#32 r fun s => twoProdF s s fun p => dfMulWordF p x fun p => dfNegF p fun p =>
  dfAddWordF p 0x3f800000#32 fun d => mulF 0x3f000000#32 s fun h => dfMulWordF d h fun c => addF c.hi c.lo fun c =>
  fastSumF s c k

theorem rootF_eq (x : W) (k : DF → α) : rootF x k = k (asif_bessel_inv_sqrt_norm x) := by
  simp only [rootF, sqrtF_eq, divF_eq, twoProdF_eq, dfMulWordF_eq, dfNegF_eq, dfAddWordF_eq, mulF_eq, addF_eq,
    fastSumF_eq, asif_bessel_inv_sqrt_norm]

noncomputable def farBaseF (P : DF) (a : W) (k : DF → α) : α :=
  forceWord (mant a) fun x => rootF x fun r => dfMulF r rootTwoPi fun r => dfMulF P r k

theorem farBaseF_eq (P : DF) (a : W) (k : DF → α) : farBaseF P a k = k (farBase P a) := by
  simp only [farBaseF, forceWord_eq, rootF_eq, dfMulF_eq, farBase]

/-- The result of `I_n` from 8 on. -/
noncomputable def farF (n s : Nat) (a : W) (k : W → Bool) : Bool :=
  farArgF s a fun u => polyF (farT n s) u fun P => farBaseF P a fun b => Hyp.coreF a fun e h l =>
  dfMulF b ⟨h, l⟩ fun r => forceWord ((BitVec.ofInt 32 e - halfExpo a) - 1#32) fun w => forceInt w.toInt fun e =>
  Hyp.scaleF r.hi r.lo e k

theorem farF_sound {n s : Nat} {a : W} {k : W → Bool} (h : farF n s a k = true) :
    k (farOut (evalT (farT n s) (farArg s a)) a) = true := by
  simp only [farF, farArgF_eq, polyF_eq, farBaseF_eq] at h
  have h := Hyp.coreF_sound h
  simp only [dfMulF_eq, forceWord_eq, forceInt_eq, BitVec.ofInt_toInt] at h
  unfold farOut farProd
  generalize asif_exp_df_scaled (DF.mk a 0x00000000#32) = r at *
  obtain ⟨⟨eh, el⟩, ek⟩ := r
  exact Expm1.scale_pair h

end AsIf.BesselI
