import AsIfReal.ErfTools
import AsIfReal.CloglogLog

/-! The second word of `asif_lgamma_log_df_pos` below 1, as in `LgammaLow`. The proofs are the ones of `Invsoftplus.ln_real`
and `Cloglog.log_real`. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open Real32 AsIf.EFT AsIf.LogTools
open AsIf.Log2 (significand Decoded decode)
open AsIf.Softplus (reduced)
open AsIf.Invsoftplus (sigOf expOf lnRest lnAt ln_eq)
open AsIfReal.Erf (fast_any)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

theorem low_below {y : DF} (o : Ok y) (y0 : 0 < real y.hi) (y1 : real y.hi < 1) (sub : y.hi.toNat < 2^23 → y.lo = 0#32) :
    |real (asif_lgamma_log_df_pos y).lo| ≤ 1/2^22*(|dv (asif_lgamma_log_df_pos y)| + 1/2^8) := by
  obtain ⟨e₀, m, P⟩ := AsIfReal.Invsoftplus.parts_of o y0 y1 sub
  have m23 := P.bound
  have j65 : (m+2^16)/2^17 < 65 := by omega
  obtain ⟨fs, vs⟩ := AsIf.Log2.significand_val m23
  have hj : (((significand m &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    have t : (significand m).toNat % 2^23 = m := by unfold significand; rw [toNat_small (by omega)]; omega
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, AsIf.MathCore.frac_eq, t]
    simp only [BitVec.toNat_ofNat]
    omega
  have eq : asif_lgamma_log_df_pos y = lnRest (reduced ⟨significand m, (sigOf y).lo⟩ (ASIF_LOG2_INVC.getD ((m+2^16)/2^17) 0))
      ((m+2^16)/2^17) (ofInt (BitVec.ofInt 32 e₀)) := by
    rw [ln_eq, P.exp]
    unfold lnAt
    rw [P.hi, hj, ← P.hi]
  rw [eq]
  have wd := AsIfReal.Invsoftplus.negative_words (-e₀).toNat (by have := P.low; omega)
  rw [show -((-e₀).toNat : ℤ) = e₀ by have := P.high; omega] at wd
  have pe : (0:ℝ) < 2^e₀ := by positivity
  have inv : (2:ℝ)^(-e₀)*2^e₀ = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have rs : real (significand m) = 1 + (m:ℝ)/2^23 := by
    refine Asin.of_val vs ?_
    push_cast; rw [show (2:ℝ)^149 = 2^23*2^126 by norm_num]; field_simp; ring
  have mb : (m:ℝ) ≤ 2^23 := by exact_mod_cast m23.le
  have M1 : 1 ≤ 1 + (m:ℝ)/2^23 := by linarith [show (0:ℝ) ≤ (m:ℝ)/2^23 by positivity]
  have M2 : 1 + (m:ℝ)/2^23 ≤ 2 := by have : (m:ℝ)/2^23 ≤ 1 := by rw [div_le_one (by positivity)]; exact mb
                                     linarith
  -- The low word stays small.
  have sm := o.small
  have hl : |real (sigOf y).lo| ≤ 1/2^24*(1 + (m:ℝ)/2^23) := by
    rw [P.tail, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(-e₀))]
    rw [P.head, abs_of_pos (by positivity : 0 < (1 + (m:ℝ)/2^23)*2^e₀)] at sm
    calc |real y.lo| *2^(-e₀) ≤ 1/2^24*((1 + (m:ℝ)/2^23)*2^e₀)*2^(-e₀) := by gcongr
      _ = 1/2^24*(1 + (m:ℝ)/2^23)*(2^(-e₀)*2^e₀) := by ring
      _ = _ := by rw [inv, mul_one]
  have hy : dv y = (1 + (m:ℝ)/2^23 + real (sigOf y).lo)*2^e₀ := by
    unfold dv
    rw [P.head, P.tail]; linear_combination (-(real y.lo))*inv
  have ol : Ok ⟨significand m, (sigOf y).lo⟩ := ⟨fs, P.lo, by dsimp only; rw [rs, abs_of_pos (by linarith : 0 < 1 + (m:ℝ)/2^23)]; exact hl⟩
  generalize (sigOf y).lo = l at *
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := AsIf.Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range _ j65
  have tab := Log.table_near j65
  have nc := AsIf.Softplus.near_center m23
  have rest := fun {z : DF} (hz : LogTools.Inside [z.hi, z.lo] AsIf.Logf.small) => AsIf.Invsoftplus.rest_near hz j65 P.low P.high wd.1 wd.2
  rw [Logf.centers_eq _ j65, Logf.ln2_eq] at rest
  generalize AsIf.Invsoftplus.total e₀ = gap at *
  generalize (m+2^16)/2^17 = j at *
  have rc : real (ASIF_LOG2_INVC.getD j 0) = ((AsIf.Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine Asin.of_val vc ?_
    push_cast; norm_num; ring
  generalize ASIF_LOG2_INVC.getD j 0 = c at *
  generalize AsIf.Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have near : |X*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show X*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hX]; push_cast; field_simp; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  rw [← hX] at rs M1 M2 hl hy
  obtain ⟨z1, z2, z3, z4, z5⟩ := AsIfReal.Softplus.reduced_real ol rs fc rc M1 M2 (by linarith) (by linarith) near
  generalize reduced ⟨significand m, l⟩ c = z at *
  have C0 : (0:ℝ) < I/256 := by linarith
  have n1 := abs_le.mp near
  have lb : |real l*((I:ℝ)/256)| ≤ 1/2^23 := by
    rw [abs_mul, abs_of_pos C0]
    have a : |real l| ≤ 1/2^24*2 := hl.trans (by gcongr)
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (a.trans (by norm_num))
  have lb := abs_le.mp lb
  have e : (X + real l)*((I:ℝ)/256) = X*(I/256) + real l*(I/256) := by ring
  have X1 : 0.9905 ≤ (X + real l)*((I:ℝ)/256) := by rw [e]; norm_num at n1 lb ⊢; linarith [n1.1, lb.1]
  have size : |dv z| ≤ 77/2^13 := by
    have a := abs_le.mp z5
    rw [abs_le]; norm_num at a n1 lb ⊢; constructor <;> linarith [a.1, a.2, n1.1, n1.2, lb.1, lb.2]
  obtain ⟨⟨S, w, eqS, fS, fw, wz, Sz⟩, fh, fl, nearR⟩ := rest (AsIfReal.Softplus.inside_small z1 z2 z3 z4)
  have U : (0:ℝ) < 2^160 := by positivity
  have wz := within_real wz
  have Sz := within_real Sz
  rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at wz Sz
  push_cast at wz Sz
  rw [eqS]
  obtain ⟨-, -, d, -, b⟩ := fast_any fS fw (by norm_num [-abs_nonneg] at *; linarith)
  have a1 := abs_add_le (dv (asif_df_fast2sum S w)) (-(dv (asif_df_fast2sum S w) - (real S + real w)))
  have a2 := abs_sub_abs_le_abs_sub (real S) (-real w)
  rw [show dv (asif_df_fast2sum S w) + -(dv (asif_df_fast2sum S w) - (real S + real w)) = real S + real w by ring, abs_neg] at a1
  rw [abs_neg, _root_.sub_neg_eq_add] at a2
  refine b.trans ?_
  norm_num [-abs_nonneg] at *; linarith

end AsIfReal.Lgamma
