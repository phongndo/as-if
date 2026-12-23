import AsIf.MathCore.BesselIScaledMain
import AsIf.MathCore.InvsoftplusLog

/-! The parts that `as_if_k0f_cr`, `as_if_k1f_cr` and their scaled versions share. -/

namespace AsIf.BesselK
open MathCore EFT.Lane Alg Erf
open BesselI (evalT nearArg nearArgF nearArgF_eq polyF polyF_eq T04 U04 shiftOf halfExpo mant rootF rootF_eq)

variable {α : Type}

/-! ### From 2 on -/

/-- The range `r` has the variable `c/x-s` in `[-1, 1]`: from 8 on with `(c, s) = (16, 1)`, from 4 to 8 with `(16, 3)`, and from
2 to 4 with `(8, 3)`. -/
def starC (r : Nat) : Nat := cond (Nat.beq r 2) 8 16
def starS (r : Nat) : Nat := cond (Nat.beq r 0) 1 3
def starW (r : Nat) : W := cond (Nat.beq r 2) 0x41000000#32 0x41800000#32

/-- `√(2x/π)*e^x*K_n x` as a polynomial in `c/x-s`. -/
def farT : Nat → Nat → List DF
  | 0, 0 => pairs ASIF_Q0_0_8_HI ASIF_Q0_0_8_LO
  | 0, 1 => pairs ASIF_Q0_8_4_HI ASIF_Q0_8_4_LO
  | 0, _ => pairs ASIF_Q0_4_2_HI ASIF_Q0_4_2_LO
  | _, 0 => pairs ASIF_Q1_0_8_HI ASIF_Q1_0_8_LO
  | _, 1 => pairs ASIF_Q1_8_4_HI ASIF_Q1_8_4_LO
  | _, _ => pairs ASIF_Q1_4_2_HI ASIF_Q1_4_2_LO

def farArg (r : Nat) (a : W) : DF := asif_df_add_f (asif_df_mul_f
  (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32)) (starW r)) (shiftOf (starS r))

def farPart (n r : Nat) (a : W) : DF := evalT (farT n r) (farArg r a)

def farSum (n : Nat) (a : W) : DF :=
  cond (fle 0x41000000#32 a) (farPart n 0 a) (cond (fle 0x40800000#32 a) (farPart n 1 a) (farPart n 2 a))

/-- The same up to infinity: `1 + (4n²-1)/8/x` from `2^26` on, and 1 from `2^48` on. -/
def wideSum (n : Nat) (a : W) : DF :=
  cond (flt a 0x4c800000#32) (farSum n a) (cond (BitVec.ult a 0x57800000#32)
    (asif_df_fast2sum 0x3f800000#32 (fdiv (cond (Nat.beq n 0) (fneg 0x3e000000#32) 0x3ec00000#32) a)) (DF.mk 0x3f800000#32 0x00000000#32))

/-- `√(π/2)`. -/
def rootHalfPi : DF := DF.mk 0x3fa06c99#32 0xaf1d8fa7#32

/-- `P*√(π/2)/√(a/4^k)`. -/
def farBase (P : DF) (a : W) : DF := asif_df_mul P (asif_df_mul (asif_bessel_inv_sqrt_norm (mant a)) rootHalfPi)

/-- `e^a*K_n a`. -/
def wideOut (P : DF) (a : W) : W := asif_mc_scale_df_pow2 (farBase P a) (-halfExpo a)

/-- `K_n a`. -/
def farOut (P : DF) (a : W) : W := asif_mc_scale_df_pow2
  (asif_df_mul (farBase P a) (asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32)).1)
  ((asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32)).2 - halfExpo a)

/-! ### Below 2 -/

def neg (r : DF) : DF := DF.mk (fneg r.hi) (fneg r.lo)

/-- `log (a/2)`. -/
def lnHalf (a : W) : DF :=
  asif_df_add (asif_lgamma_log_df_pos (DF.mk a 0x00000000#32)) (neg (DF.mk 0x3f317218#32 0xb102e308#32))

/-- `x²/2 - 1`. -/
def restArg (a : W) : DF :=
  asif_df_mul_f (asif_df_add_f (asif_df_2prod a a) (fneg 0x40000000#32)) 0x3f000000#32

def R0 : List DF := pairs ASIF_K0_R0_HI ASIF_K0_R0_LO
def R1 : List DF := pairs ASIF_K1_R1_HI ASIF_K1_R1_LO

/-- `K_0 a = R - log (a/2)*I_0 a`, from `2^-26` on. -/
def near0 (a : W) : DF :=
  asif_df_add (evalT R0 (restArg a)) (neg (asif_df_mul (lnHalf a) (evalT T04 (nearArg a))))

/-- `-γ - log (a/2)`. -/
def tiny0 (a : W) : DF := asif_df_add (DF.mk 0xbf13c468#32 0x31e4127a#32) (neg (lnHalf a))

/-- `K_1 a = 1/a + log (a/2)*I_1 a + a*R`. -/
def near1 (a : W) : DF :=
  asif_df_add (asif_df_add (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32))
    (asif_df_mul (lnHalf a) (asif_df_mul_f (evalT U04 (nearArg a)) a))) (asif_df_mul_f (evalT R1 (restArg a)) a)

/-- `v*e^a`. -/
def nearOut (v : DF) (a : W) : W := asif_mc_scale_df_pow2
  (asif_df_mul v (asif_exp_df_scaled (DF.mk a 0x00000000#32)).1) (asif_exp_df_scaled (DF.mk a 0x00000000#32)).2

/-! ### The code for the kernel -/

noncomputable def farArgF (r : Nat) (a : W) (k : DF → α) : α :=
  dfDivF (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32) fun v => forceWord (starW r) fun c =>
  dfMulWordF v c fun v => forceWord (shiftOf (starS r)) fun c => dfAddWordF v c k

theorem farArgF_eq (r : Nat) (a : W) (k : DF → α) : farArgF r a k = k (farArg r a) := by
  simp only [farArgF, dfDivF_eq, forceWord_eq, dfMulWordF_eq, dfAddWordF_eq, farArg]

noncomputable def farPartF (n r : Nat) (a : W) (k : DF → α) : α := farArgF r a fun u => polyF (farT n r) u k

noncomputable def farSumF (n : Nat) (a : W) (k : DF → α) : α :=
  cond (fle 0x41000000#32 a) (farPartF n 0 a k) (cond (fle 0x40800000#32 a) (farPartF n 1 a k) (farPartF n 2 a k))

theorem farSumF_eq (n : Nat) (a : W) (k : DF → α) : farSumF n a k = k (farSum n a) := by
  unfold farSumF farSum farPartF farPart
  simp only [farArgF_eq, polyF_eq]
  cases fle 0x41000000#32 a <;> cases fle 0x40800000#32 a <;> rfl

noncomputable def wideSumF (n : Nat) (a : W) (k : DF → α) : α :=
  cond (flt a 0x4c800000#32) (farSumF n a k) (cond (BitVec.ult a 0x57800000#32)
    (forceWord (cond (Nat.beq n 0) (fneg 0x3e000000#32) 0x3ec00000#32) fun c => divF c a fun q => fastSumF 0x3f800000#32 q k)
    (k (DF.mk 0x3f800000#32 0x00000000#32)))

theorem wideSumF_eq (n : Nat) (a : W) (k : DF → α) : wideSumF n a k = k (wideSum n a) := by
  unfold wideSumF wideSum
  simp only [farSumF_eq, forceWord_eq, divF_eq, fastSumF_eq]
  cases flt a 0x4c800000#32 <;> cases BitVec.ult a 0x57800000#32 <;> rfl

noncomputable def farBaseF (P : DF) (a : W) (k : DF → α) : α :=
  forceWord (mant a) fun x => rootF x fun r => dfMulF r rootHalfPi fun r => dfMulF P r k

theorem farBaseF_eq (P : DF) (a : W) (k : DF → α) : farBaseF P a k = k (farBase P a) := by
  simp only [farBaseF, forceWord_eq, rootF_eq, dfMulF_eq, farBase]

noncomputable def wideF (n : Nat) (a : W) (k : W → Bool) : Bool :=
  wideSumF n a fun P => farBaseF P a fun b => forceWord (-halfExpo a) fun w => forceInt w.toInt fun e => Hyp.scaleF b.hi b.lo e k

theorem wideF_sound {n : Nat} {a : W} {k : W → Bool} (h : wideF n a k = true) : k (wideOut (wideSum n a) a) = true := by
  simp only [wideF, wideSumF_eq, farBaseF_eq, forceWord_eq, forceInt_eq] at h
  exact Expm1.scale_pair h

noncomputable def farF (n : Nat) (a : W) (k : W → Bool) : Bool :=
  farSumF n a fun P => farBaseF P a fun b => forceWord (fneg a) fun c => Hyp.coreF c fun e h l =>
  dfMulF b ⟨h, l⟩ fun r => forceWord (BitVec.ofInt 32 e - halfExpo a) fun w => forceInt w.toInt fun e => Hyp.scaleF r.hi r.lo e k

theorem farF_sound {n : Nat} {a : W} {k : W → Bool} (h : farF n a k = true) : k (farOut (farSum n a) a) = true := by
  simp only [farF, farSumF_eq, farBaseF_eq, forceWord_eq] at h
  have h := Hyp.coreF_sound h
  simp only [dfMulF_eq, forceInt_eq, BitVec.ofInt_toInt] at h
  unfold farOut
  generalize asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32) = r at *
  obtain ⟨⟨eh, el⟩, ek⟩ := r
  exact Expm1.scale_pair h

noncomputable def lnHalfF (a : W) (k : DF → Bool) : Bool :=
  Invsoftplus.lnF (DF.mk a 0x00000000#32) fun l => dfNegF (DF.mk 0x3f317218#32 0xb102e308#32) fun c => dfAddF l c k

theorem lnHalfF_eq (a : W) (k : DF → Bool) : lnHalfF a k = k (lnHalf a) := by
  simp only [lnHalfF, Invsoftplus.lnF_eq, dfNegF_eq, dfAddF_eq, lnHalf, neg]

noncomputable def restArgF (a : W) (k : DF → α) : α := twoProdF a a fun t => forceWord (fneg 0x40000000#32) fun c =>
  dfAddWordF t c fun t => dfMulWordF t 0x3f000000#32 k

theorem restArgF_eq (a : W) (k : DF → α) : restArgF a k = k (restArg a) := by
  simp only [restArgF, twoProdF_eq, forceWord_eq, dfAddWordF_eq, dfMulWordF_eq, restArg]

noncomputable def near0F (a : W) (k : DF → Bool) : Bool :=
  lnHalfF a fun l => nearArgF a fun u => polyF T04 u fun i => dfMulF l i fun p => dfNegF p fun p =>
  restArgF a fun u => polyF R0 u fun r => dfAddF r p k

theorem near0F_eq (a : W) (k : DF → Bool) : near0F a k = k (near0 a) := by
  simp only [near0F, lnHalfF_eq, nearArgF_eq, polyF_eq, dfMulF_eq, dfNegF_eq, restArgF_eq, dfAddF_eq, near0, neg]

noncomputable def tiny0F (a : W) (k : DF → Bool) : Bool :=
  lnHalfF a fun l => dfNegF l fun l => dfAddF (DF.mk 0xbf13c468#32 0x31e4127a#32) l k

theorem tiny0F_eq (a : W) (k : DF → Bool) : tiny0F a k = k (tiny0 a) := by
  simp only [tiny0F, lnHalfF_eq, dfNegF_eq, dfAddF_eq, tiny0, neg]

noncomputable def near1F (a : W) (k : DF → Bool) : Bool :=
  lnHalfF a fun l => nearArgF a fun u => polyF U04 u fun i => dfMulWordF i a fun i => dfMulF l i fun p =>
  dfDivF (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk a 0x00000000#32) fun q => dfAddF q p fun q =>
  restArgF a fun u => polyF R1 u fun r => dfMulWordF r a fun r => dfAddF q r k

theorem near1F_eq (a : W) (k : DF → Bool) : near1F a k = k (near1 a) := by
  simp only [near1F, lnHalfF_eq, nearArgF_eq, polyF_eq, dfMulWordF_eq, dfMulF_eq, dfDivF_eq, restArgF_eq, dfAddF_eq, near1]

noncomputable def nearOutF (v : DF) (a : W) (k : W → Bool) : Bool :=
  Hyp.coreF a fun e h l => dfMulF v ⟨h, l⟩ fun r => Hyp.scaleF r.hi r.lo e k

theorem nearOutF_sound {v : DF} {a : W} {k : W → Bool} (h : nearOutF v a k = true) : k (nearOut v a) = true := by
  have h := Hyp.coreF_sound h
  simp only [dfMulF_eq] at h
  unfold nearOut
  generalize asif_exp_df_scaled (DF.mk a 0x00000000#32) = r at *
  obtain ⟨⟨eh, el⟩, ek⟩ := r
  exact Expm1.scale_pair h

end AsIf.BesselK
