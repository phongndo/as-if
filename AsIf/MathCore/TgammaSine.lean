import AsIf.MathCore.TgammaPoly

/-!
The errors of `asif_tgamma_sinpi_half_df` for an angle up to `π*b/64`: the runs of both polynomials, the steps after them and the
truncated series, with exact rationals.
-/

namespace AsIf.Tgamma
open MathCore EFT.Lane
open BesselI (wordRat size)

def sinHigh : List W := [fneg 0x32d7322b#32, 0x3638ef1d#32]
def sinLow : List DF := [⟨0xb9500d01#32, 0x2c3fcbfd#32⟩, ⟨0x3c088889#32, 0xafeeeeef#32⟩, ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩]
def cosHigh : List W := [fneg 0x3493f27e#32, 0x37d00d01#32]
def cosLow : List DF := [⟨0xbab60b61#32, 0x2e13e93f#32⟩, ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩]

/-- The largest square of an angle. -/
def topOf (b : Nat) : Rat := (31416/640000*b)^2

/-- The run of a polynomial whose first word is `w`, on `[0, T]`. -/
def runFrom (w : W) (high : List W) (low : List DF) (T : Rat) : Bool × Sums :=
  pairRun (T/2) (T/2) (1063/100*T) low (wordRun (T/2) (T/2) (1063/100*T) high (true, ⟨wordRat w, 0, 1/2^20, 0, false⟩))

/-- The run passed, and its value has the sign, the relative error `e*2^-48` and a size below `v/T`. -/
def runOk (neg : Bool) (w : W) (high : List W) (low : List DF) (T e v : Rat) : Bool :=
  let n := runFrom w high low T
  let m := cond neg (-n.2.m) n.2.m
  n.1 && n.2.norm && decide (n.2.E ≤ e*(m - n.2.r)) && decide (T*(m + n.2.r) ≤ v) && decide (1/2^10 ≤ m - n.2.r)

/-- The distance of the coefficients from those of the series, on `[0, T]`. -/
def gapOf (T : Rat) : Rat → List (Rat × Rat) → Rat
  | _, [] => 0
  | p, (c, d) :: l => size (c - d)*p + gapOf T (p*T) l

def sinCoeffs : List (Rat × Rat) := [(wordRat 0xbe2aaaab#32 + wordRat 0x31aaaaab#32, -1/6), (wordRat 0x3c088889#32 + wordRat 0xafeeeeef#32, 1/120),
  (wordRat 0xb9500d01#32 + wordRat 0x2c3fcbfd#32, -1/5040), (wordRat 0x3638ef1d#32, 1/362880), (wordRat (fneg 0x32d7322b#32), -1/39916800),
  (wordRat 0x2f309231#32, 1/6227020800)]
def cosCoeffs : List (Rat × Rat) := [(wordRat 0x3d2aaaab#32 + wordRat 0xb0aaaaab#32, 1/24), (wordRat 0xbab60b61#32 + wordRat 0x2e13e93f#32, -1/720),
  (wordRat 0x37d00d01#32, 1/40320), (wordRat (fneg 0x3493f27e#32), -1/3628800), (wordRat 0x310f76c7#32, 1/479001600)]

def sinGap (T : Rat) : Rat := gapOf T T sinCoeffs + T^7/1307674368000 + 2*T^8/355687428096000
def cosGap (T : Rat) : Rat := gapOf T (T^2) cosCoeffs + T^7/87178291200 + 2*T^8/20922789888000

/-- The errors after the run, after the sum with 1, and of the series. -/
def sinOk (T e v f s : Rat) : Bool :=
  runOk true 0x2f309231#32 sinHigh sinLow T e v && decide (0 < T) && decide (T ≤ 1) && decide (0 ≤ e) && decide (e ≤ 2^10) && decide (v ≤ 1/2) && decide (0 ≤ f) && decide (f ≤ 2^10) &&
    decide (0 ≤ s) && decide (s ≤ 2^10) && decide ((e + 16632/1000)*v + 101/100 ≤ f*(1 - v)) && decide (sinGap T ≤ s/2^48*(1 - v - sinGap T))

def cosOk (T e v f u g s : Rat) : Bool :=
  runOk false 0x310f76c7#32 cosHigh cosLow T e v && decide (0 < T) && decide (T ≤ 1) && decide (0 ≤ e) && decide (e ≤ 2^12) && decide (v ≤ 1/4) && decide (0 ≤ f) && decide (f ≤ 2^10) &&
    decide (T/2 ≤ u) && decide (u ≤ 1/2) && decide (0 ≤ g) && decide (g ≤ 2^10) && decide (0 ≤ s) && decide (s ≤ 2^10) &&
    decide ((e + 16632/1000)*v + 101/200 ≤ f*(1/2 - v)) && decide ((f + 16632/1000)*u + 101/100 ≤ g*(1 - u)) &&
    decide (cosGap T ≤ s/2^48*(1 - u - cosGap T))

/-- For the angles up to `π*b/64`, `b = 8, ..., 16`. -/
def sinRows : List (Rat × Rat × Rat × Rat) := [(3.72, 0.02571, 1.58, 0.02), (4.83, 0.03254, 1.77, 0.03), (6.74, 0.04017, 2.04, 0.06),
  (9.87, 0.0486, 2.42, 0.14), (14.79, 0.05784, 3.01, 0.32), (22.26, 0.06788, 3.92, 0.77), (33.26, 0.07873, 5.36, 1.83), (49.05, 0.09038, 7.64, 4.32),
  (71.19, 0.10284, 11.2, 9.96)]

/-- For the angles up to `π*b/64`, `b = 2, 4, ..., 16`. -/
def cosRows : List (Rat × Rat × Rat × Rat × Rat × Rat) := [(3.44, 0.00041, 1.03, 0.00482, 1.11, 0.01), (17.41, 0.00161, 1.13, 0.01928, 1.38, 0.01),
  (78.08, 0.00362, 1.71, 0.04338, 1.89, 0.01), (242.17, 0.00643, 4.4, 0.07711, 2.86, 0.07), (590.35, 0.01005, 13.49, 0.12048, 5.28, 0.55),
  (1228.57, 0.01446, 38.13, 0.17349, 12.72, 4.07), (2289.79, 0.01968, 95.56, 0.23614, 36.01, 28.56), (3936.11, 0.02571, 215.34, 0.30843, 104.92, 179.84)]

set_option Elab.async false

theorem sin_rows : ∀ j < 9, (fun r : Rat × Rat × Rat × Rat => sinOk (topOf (j + 8)) r.1 r.2.1 r.2.2.1 r.2.2.2) (sinRows.getD j default) = true := by
  decide +kernel

theorem cos_rows : ∀ j < 8, (fun r : Rat × Rat × Rat × Rat × Rat × Rat => cosOk (topOf (2*j + 2)) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)
    (cosRows.getD j default) = true := by decide +kernel

theorem sin_code (r : W) (h : fle (fabsf r) 0x3e800000#32 = true) (z z2 : DF) (hz : asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ r = z)
    (hz2 : asif_df_mul z z = z2) : asif_tgamma_sinpi_half_df r =
      asif_df_mul z (asif_df_add_f (asif_df_mul (pairs z2 sinLow ⟨words z2.hi sinHigh 0x2f309231#32, 0#32⟩) z2) 0x3f800000#32) := by
  subst hz hz2
  unfold asif_tgamma_sinpi_half_df
  dsimp only
  rw [h]; rfl

theorem cos_code (r : W) (h : fle (fabsf r) 0x3e800000#32 = false) (z z2 q : DF)
    (hz : asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (fsub 0x3f000000#32 (fabsf r)) = z) (hz2 : asif_df_mul z z = z2)
    (hq : asif_df_add_f (asif_df_mul (asif_df_add_f (asif_df_mul (pairs z2 cosLow ⟨words z2.hi cosHigh 0x310f76c7#32, 0#32⟩) z2) (fneg 0x3f000000#32)) z2)
      0x3f800000#32 = q) : asif_tgamma_sinpi_half_df r = cond (flt r 0#32) ⟨fneg q.hi, fneg q.lo⟩ q := by
  subst hz hz2 hq
  unfold asif_tgamma_sinpi_half_df
  dsimp only
  rw [h]; rfl

end AsIf.Tgamma
