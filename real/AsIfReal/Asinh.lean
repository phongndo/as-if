import AsIfReal.Logf
import AsIfReal.Sinh
import AsIfReal.Asin
import AsIfReal.Acos
import AsIf.MathCore.AsinhTail
import AsIf.MathCore.AsinhLow
import AsIf.MathCore.AsinhAll
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
`as_if_asinhf_cr` is correctly rounded. The first parts, the logarithm of a pair and the walk over the midpoints,
also serve `acoshf`.
-/

namespace AsIfReal.Asinh
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p
open AsIfReal.Asin (real_of of_val prod_ok zero_word word_pair)
open AsIf.Asinh
open AsIf.Sweep (forceNat_eq)
open Real (log)
open AsIf.Model (Within)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! The logarithm of a pair. -/

theorem within_real {a b : ℚ} (h : Within a b) : |(a:ℝ)| ≤ b := by
  rw [abs_le]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem unit_real : ((AsIf.Model.unit : ℚ) : ℝ) = 2^160 := by
  rw [show AsIf.Model.unit = 2^160 from rfl]; norm_num

theorem one_neg : finite (fneg 0x3f800000#32) ∧ real (fneg 0x3f800000#32) = -1 :=
  ⟨finite_neg real_one.1, by rw [real_neg, real_one.2]⟩

/-- The last step of a sum, when the second word is small and the result is not. -/
theorem fast_ok {S c : W} (fS : finite S) (fc : finite c) (hc : |real c| ≤ 1/2^10) (hS : |real S| ≤ 2^10)
    (big : 3/2^10 ≤ |dv (asif_df_fast2sum S c)|) : Ok (asif_df_fast2sum S c) := by
  have a := abs_add_le (real S) (real c)
  rcases le_total |real c| |real S| with order | order
  · exact (fast_real fS fc (by norm_num [-abs_nonneg] at *; linarith) order).1
  · exfalso
    have g := abs_near (fast_crude fS fc (by norm_num [-abs_nonneg] at *; linarith)).2.2.1
    norm_num [-abs_nonneg] at *; linarith

/-- The high word as its significand and exponent. -/
theorem high_real {h : W} {e m : ℕ} (code : h.toNat = (e+127)*2^23 + m) (m23 : m < 2^23) (e1 : e ≤ 127) :
    val h = ((2^23+m)*2^(e+126) : ℕ) ∧ real h = (1 + (m:ℝ)/2^23)*2^e := by
  have c := val_code h
  have v : val h = ((2^23+m)*2^(e+126) : ℕ) := by
    have p := c.2.1 (by omega)
    have q := c.1
    rw [Nat.mod_eq_of_lt (by omega), value_fields (by omega), show h.toNat/2^23-1 = e+126 by omega,
      show h.toNat%2^23 = m by omega] at q
    omega
  refine ⟨v, ?_⟩
  unfold real
  rw [v]
  push_cast
  rw [pow_add, show (2:ℝ)^149 = 2^126*2^23 by norm_num]
  ring

/-- **The reduced argument.** It is `m*c - 1` for the exact significand `m`, up to `14.4/2^49`. -/
theorem reduced_real {s l c : W} {M C : ℝ} (o : Ok ⟨s, l⟩) (hs : real s = M) (fc : finite c) (hc : real c = C)
    (M1 : 1 ≤ M) (M2 : M ≤ 2) (C1 : 1/2 ≤ C) (_ : C ≤ 1) (near : |M*C - 1| ≤ 77/2^13 - 1/2^19) :
    finite (reduced ⟨s, l⟩ c).hi ∧ finite (reduced ⟨s, l⟩ c).lo ∧ |real (reduced ⟨s, l⟩ c).hi| ≤ 77/2^13 ∧
      |real (reduced ⟨s, l⟩ c).lo| ≤ 1/2^30 ∧ |dv (reduced ⟨s, l⟩ c) - ((M + real l)*C - 1)| ≤ 104/10/2^49 := by
  have sm := o.small
  dsimp only at sm
  have MC := abs_le.mp near
  have P0 : 0 < M*C := by positivity
  have small : |real l| ≤ 1/2^23 := by
    rw [hs, abs_of_nonneg (by linarith : 0 ≤ M)] at sm; norm_num [-abs_nonneg] at sm ⊢; linarith
  obtain ⟨⟨x, pr⟩, e1, e2⟩ := mulf_real o fc (by rw [hs, hc, abs_of_pos P0]; norm_num at *; linarith)
    (by rw [hs, hc, abs_of_pos P0]; norm_num at *; linarith)
  have or := (ok_of_pair pr).1
  unfold reduced
  generalize asif_df_mul_f ⟨s, l⟩ c = r at *
  rw [show dv ⟨s, l⟩ = M + real l by unfold dv; dsimp only; rw [hs]] at e2
  dsimp only at e1 e2
  rw [hs, hc, abs_of_pos P0] at e1 e2
  obtain ⟨fo, eo⟩ := one_neg
  have e1' := abs_le.mp e1
  have rh : |real r.hi| ≤ 1011/1000 := by rw [abs_le]; norm_num at *; constructor <;> linarith
  have rl := or.small.trans (mul_le_mul_of_nonneg_left rh (by positivity))
  obtain ⟨o1, d1⟩ := two_real or.hi fo (by rw [eo, abs_neg, abs_one]; norm_num [-abs_nonneg] at *; linarith)
  have sz1 := ok_parts o1
  rw [d1, eo] at sz1
  have near1 : |real r.hi + -1| ≤ 77/2^13 - 1/2^20 := by
    rw [abs_le]; norm_num at *; constructor <;> linarith
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi (fneg 0x3f800000#32) = t at *
  have t1 := sz1.2.2.trans (mul_le_mul_of_nonneg_left near1 (by positivity))
  have t0 := sz1.1
  obtain ⟨f2, d2⟩ := add_real o1.lo or.lo (by
    have := abs_add_le (real t.lo) (real r.lo); norm_num [-abs_nonneg] at *; linarith)
  generalize fadd t.lo r.lo = w at *
  have wz : |real w| ≤ 103/100/2^24 := by
    have a := abs_near d2
    have b := abs_add_le (real t.lo) (real r.lo)
    norm_num [-abs_nonneg] at *; linarith
  have total : dv r + -1 = real t.hi + (real t.lo + real r.lo) := by
    have : dv t = real t.hi + real t.lo := rfl
    have : dv r = real r.hi + real r.lo := rfl
    linarith
  have fin {R : DF} (h : |dv R - (real t.hi + real w)| ≤ 1/2^23*|real w| + 1/2^45*|real w|) :
      |dv R - ((M + real l)*C - 1)| ≤ 104/10/2^49 := by
    have a := abs_add_le (dv R - (real t.hi + real w)) (real w - (real t.lo + real r.lo))
    have b := abs_add_le (dv R - (real t.hi + real w) + (real w - (real t.lo + real r.lo))) (dv r - (M + real l)*C)
    rw [show dv R - (real t.hi + real w) + (real w - (real t.lo + real r.lo)) + (dv r - (M + real l)*C) =
      dv R - ((M + real l)*C - 1) by linarith] at b
    have : M*C ≤ 1011/1000 := by norm_num at *; linarith
    norm_num [-abs_nonneg] at *; linarith
  have hiB : |real t.hi| ≤ 77/2^13 - 1/2^21 := by
    norm_num [-abs_nonneg] at *; linarith
  rcases le_total |real w| |real t.hi| with order | order
  · obtain ⟨o3, d3⟩ := fast_real o1.hi f2 (by
      have := abs_add_le (real t.hi) (real w); norm_num [-abs_nonneg] at *; linarith) order
    have p := ok_parts o3
    have sum := abs_add_le (real t.hi) (real w)
    refine ⟨o3.hi, o3.lo, ?_, ?_, fin ?_⟩
    · rw [d3] at p; norm_num [-abs_nonneg] at *; linarith
    · have hi : |real (asif_df_fast2sum t.hi w).hi| ≤ 77/2^13 := by
        rw [d3] at p; norm_num [-abs_nonneg] at *; linarith
      have sm := o3.small
      norm_num [-abs_nonneg] at hi sm ⊢; linarith
    · rw [d3, _root_.sub_self, abs_zero]; positivity
  · obtain ⟨g1, g2, g3, g4, g5⟩ := fast_crude o1.hi f2 (by norm_num [-abs_nonneg] at *; linarith)
    have sum := abs_add_le (real t.hi) (real w)
    refine ⟨g1, g2, ?_, ?_, fin (g3.trans ?_)⟩
    · norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
    · gcongr

theorem ofInt_real {e k : ℕ} (h : e + k ≤ 128) :
    finite (ofInt (BitVec.ofNat 32 e + BitVec.ofNat 32 k)) := (exponent_val h).1

/-- A real pair in the units of the analysis. -/
theorem inside_small {z : DF} (f1 : finite z.hi) (f2 : finite z.lo) (h1 : |real z.hi| ≤ 77/2^13)
    (h2 : |real z.lo| ≤ 1/2^30) : LogTools.Inside [z.hi, z.lo] Logf.small := by
  have go {w : W} {r : ℕ} (h : |real w| ≤ r/2^160) : Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ) : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv, le_div_iff₀ (by positivity)] at h
    have h' : |Real32.rv w| * 2^160 ≤ (r:ℚ) := by exact_mod_cast h
    rw [Int.cast_zero, _root_.sub_zero, show AsIf.Model.unit = 2^160 from rfl]
    rw [← abs_of_pos (show (0:ℚ) < 2^160 by positivity), ← abs_mul] at h'
    exact abs_le.mp h'
  exact ⟨⟨f1, go (h1.trans (by push_cast; norm_num))⟩, ⟨f2, go (h2.trans (by push_cast; norm_num))⟩, trivial⟩

set_option maxHeartbeats 1000000 in
/-- **`asif_log_df`.** The logarithm of a pair `y ≥ 1` with the exponent `e`, plus `k*log 2`, up to
`(15*(e+k+2) + 16)/2^49`. Close to 1 the function takes another path. -/
theorem log_real {y : DF} (o : Ok y) {e m k : ℕ} (code : y.hi.toNat = (e+127)*2^23 + m) (m23 : m < 2^23)
    (e1 : e ≤ 100 ∨ y.lo = 0#32 ∧ e ≤ 127) (ek : e + k ≤ 128) (away : e + k = 0 → 2^16 ≤ m)
    (large : 1/2^8 ≤ log (dv y) + k*log 2) :
    Ok (asif_log_df y (BitVec.ofNat 32 k)) ∧
      |dv (asif_log_df y (BitVec.ofNat 32 k)) - (log (dv y) + k*log 2)| ≤ (15*(e+k+2) + 16)/2^49 := by
  have e127 : e ≤ 127 := by omega
  obtain ⟨he, hm, hj⟩ := fields code m23
  obtain ⟨vh, rh⟩ := high_real code m23 e127
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have rs : real (Log2.significand m) = M := by
    rw [hM]; refine of_val vs ?_
    push_cast; ring
  rw [← hM] at rh
  have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
  have M1 : 1 ≤ M := by rw [hM]; have : 0 ≤ (m:ℝ)/2^23 := by positivity
                        linarith
  have M2 : M < 2 := by rw [hM]; have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
                        linarith
  have E0 : (0:ℝ) < 2^e := by positivity
  have M0 : 0 < M := lt_of_lt_of_le one_pos M1
  -- The low word after the scaling.
  obtain ⟨ol, el⟩ : Ok ⟨Log2.significand m, lowOf y⟩ ∧ |real (lowOf y) - real y.lo/2^e| ≤ 41/10/2^49 := by
    have sm := o.small
    rcases e1 with e1 | ⟨e1, -⟩
    · have sm' : 2^24*(val y.lo).natAbs ≤ (2^23+m)*2^(e+126) := by
        unfold real at sm
        rw [vh, abs_div, abs_div, abs_int, abs_int, Int.natAbs_natCast, abs_of_pos (by positivity : (0:ℝ) < 2^149),
          ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity), one_div_mul_eq_div,
          le_div_iff₀ (by positivity)] at sm
        rw [Nat.mul_comm]; exact_mod_cast sm
      obtain ⟨c, fc, vc, eq, fp, sz⟩ := low_scale code m23 e1 o.lo sm'
      have rc : real c = 1/2^e := by
        refine of_val vc ?_
        push_cast
        rw [show (2:ℝ)^149 = 2^(149-e)*2^e by rw [← pow_add]; congr 1; omega]
        field_simp
      have small : |real y.lo*real c| ≤ 1/2^23 := by
        rw [rc, mul_one_div, abs_div, abs_of_pos E0, div_le_iff₀ E0]
        rw [rh, abs_of_pos (mul_pos M0 E0)] at sm
        have := mul_le_mul_of_nonneg_right M2.le E0.le
        norm_num [-abs_nonneg] at sm ⊢; linarith
      have t := (mul_real o.lo fc (small.trans (by norm_num))).2
      rw [eq]
      refine ⟨⟨fs, fp, ?_⟩, ?_⟩
      · dsimp only
        unfold real
        rw [vs, show ((2^23+m : ℕ) : ℤ)*2^126 = (((2^23+m)*2^126 : ℕ) : ℤ) by push_cast; ring,
          abs_div, abs_div, abs_int, abs_int, Int.natAbs_natCast, abs_of_pos (by positivity : (0:ℝ) < 2^149),
          ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
        have : ((val (fmul y.lo c)).natAbs : ℝ) ≤ (2^23+m)*2^102 := by exact_mod_cast sz
        push_cast
        refine this.trans (le_of_eq ?_)
        ring
      · rw [rc, mul_one_div] at t small
        norm_num [-abs_nonneg] at t small ⊢; linarith
    · have z : lowOf y = 0#32 := by
        have := low_zero e (by omega)
        unfold lowOf
        rw [he, e1]; exact this
      rw [z, e1, zero_word.2, zero_div, _root_.sub_zero, abs_zero]
      exact ⟨⟨fs, zero_word.1, by dsimp only; rw [zero_word.2, abs_zero]; positivity⟩, by positivity⟩
  -- The table.
  obtain ⟨j, hj'⟩ : ∃ j, j = (m+2^16)/2^17 := ⟨_, rfl⟩
  have j65 : j < 65 := by omega
  rw [← hj'] at hj
  obtain ⟨t1, t2, t3⟩ := entries j j65
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range j j65
  have tab := Log.table_near j65
  have two := Log.ln2_near
  have nc := near_center m23
  rw [← hj'] at nc
  rw [log_parts, he, hm, hj, t1, t2, t3]
  generalize hc : ASIF_LOG2_INVC.getD j 0 = c at *
  have rc : real c = ((Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine of_val vc ?_
    push_cast; ring
  generalize Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have near : |M*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show M*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hM]; push_cast; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  have C1 : (1:ℝ)/2 ≤ I/256 := by linarith
  have C2 : (I:ℝ)/256 ≤ 1 := by linarith
  generalize hC : (I:ℝ)/256 = C at *
  obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol rs fc rc M1 M2.le C1 C2 near
  generalize hz : reduced ⟨Log2.significand m, lowOf y⟩ c = z at *
  obtain ⟨fw, vw⟩ := exponent_val ek
  obtain ⟨S, d, eq, fS, fd, dz, Sz, r1, r2, near'⟩ := tail_near (z := z) (inside_small z1 z2 z3 z4) j65 ek (by omega) fw vw
  rw [eq]
  -- The value in real numbers.
  have dz : |real d| ≤ 1/2^10 := by
    have := within_real dz
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at this ⊢; linarith
  have Sz : |real S| ≤ 2^10 := by
    have := within_real Sz
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at this ⊢; linarith
  have near' := within_real near'
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_sub, Rat.cast_add,
    ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_add, Rat.cast_add, Logf.ln_series, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv,
    Rat.cast_mul, Rat.cast_div, Rat.cast_div, Logf.centers_eq j j65, Logf.ln2_eq] at near'
  simp only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at near'
  have size : |dv z| ≤ 77/2^13 := by
    have := abs_near z5
    have a := abs_add_le (M*C - 1) (real (lowOf y)*C)
    rw [show M*C - 1 + real (lowOf y)*C = (M + real (lowOf y))*C - 1 by ring] at a
    have l := ol.small
    dsimp only at l
    rw [rs, abs_of_pos M0] at l
    have b : |real (lowOf y)*C| ≤ 1/2^23 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < C)]
      have := mul_le_mul_of_nonneg_left C2 (abs_nonneg (real (lowOf y)))
      norm_num [-abs_nonneg] at l ⊢; linarith
    norm_num [-abs_nonneg, -abs_mul] at this a b near ⊢; linarith
  have pz := Logf.ln_poly_near size
  change |dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + _ + _)| * _ ≤ _ at near'
  -- The exact logarithm.
  obtain ⟨X, hX⟩ : ∃ X, X = (M + real y.lo/2^e)*C := ⟨_, rfl⟩
  have ly : |real y.lo/2^e| ≤ 1/2^23 := by
    have sm := o.small
    rw [rh, abs_of_pos (mul_pos M0 E0)] at sm
    rw [abs_div, abs_of_pos E0, div_le_iff₀ E0]
    have := mul_le_mul_of_nonneg_right M2.le E0.le
    norm_num [-abs_nonneg] at sm ⊢; linarith
  have ly' := abs_le.mp ly
  have Q0 : 0 < M + real y.lo/2^e := by have := ly'.1; norm_num at this; linarith
  have C0 : 0 < C := by linarith
  have zX : |(1 + dv z) - X| ≤ 145/10/2^49 := by
    have b : |(real (lowOf y) - real y.lo/2^e)*C| ≤ 41/10/2^49 := by
      rw [abs_mul, abs_of_pos C0]
      exact (mul_le_of_le_one_right (abs_nonneg _) C2).trans el
    have a := abs_add_le (dv z - ((M + real (lowOf y))*C - 1)) ((real (lowOf y) - real y.lo/2^e)*C)
    rw [show dv z - ((M + real (lowOf y))*C - 1) + (real (lowOf y) - real y.lo/2^e)*C = 1 + dv z - X by
      rw [hX]; ring] at a
    norm_num [-abs_nonneg, -abs_mul] at a b z5 ⊢; linarith
  have size' := abs_le.mp size
  have zX' := abs_le.mp zX
  have logs := Log.log_close (B := 99/100) (by norm_num)
    (show 99/100 ≤ 1 + dv z by have a := size'.1; norm_num at a; linarith)
    (show 99/100 ≤ X by have a := size'.1; have b := zX'.2; norm_num at a b; linarith) zX
  have value : log (dv y) = log X + -log C + e*log 2 := by
    have : dv y = X/C*2^e := by
      unfold dv
      rw [rh, hX, mul_div_assoc, div_self C0.ne', mul_one, add_mul, div_mul_cancel₀ _ E0.ne']
    rw [this, Real.log_mul (div_pos (hX ▸ mul_pos Q0 C0) C0).ne' E0.ne', Real.log_div (hX ▸ mul_pos Q0 C0).ne' C0.ne',
      Real.log_pow]; ring
  have ln : |((e+k : ℕ) : ℝ)*(Log.ln2/2^100) - (e+k)*log 2| ≤ 1/2^90 := by
    rw [Nat.cast_add, ← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
    have : (e:ℝ)+k ≤ 128 := by exact_mod_cast ek
    calc _ ≤ 128*(1/2^99:ℝ) := mul_le_mul this Log.ln2_near (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have near' : |dv (asif_df_fast2sum S d) - (log (dv y) + k*log 2)| ≤ (15*(e+k+2) + 16)/2^49 := by
    rw [← le_div_iff₀ (by positivity)] at near'
    have g : (((Logf.gap ((e+k : ℕ) : ℤ) + 2^109 + (2^110 + 2^63) : ℕ) : ℝ))/2^160 ≤ (15*(e+k+2) + 1/10*8)/2^49 := by
      unfold Logf.gap Logf.reach
      rw [ite_eq_left (by omega), Int.toNat_natCast]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num; linarith
    have near' := near'.trans g
    rw [value]
    rw [show dv (asif_df_fast2sum S d) - (log X + -log C + e*log 2 + k*log 2) =
      (dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + (Log.lnTable.getD j 0 : ℤ)/2^100 +
        ((e+k : ℕ) : ℝ)*(Log.ln2/2^100))) + (((log (1 + dv z) - log X) - (log (1 + dv z) - Log.poly Logf.coeffs (dv z))) +
        ((((e+k : ℕ) : ℝ)*(Log.ln2/2^100) - (e+k)*log 2) - (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100))) by ring]
    have a1 := abs_sub (log (1 + dv z) - log X) (log (1 + dv z) - Log.poly Logf.coeffs (dv z))
    have a2 := abs_sub (((e+k : ℕ) : ℝ)*(Log.ln2/2^100) - (e+k)*log 2) (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100)
    refine (abs_add_le _ _).trans ((add_le_add near' ((abs_add_le _ _).trans (add_le_add (a1.trans
      (add_le_add logs pz)) (a2.trans (add_le_add ln tab))))).trans ?_)
    rw [show (15*((e:ℝ)+k+2) + 16)/2^49 = (15*(e+k+2) + 1/10*8)/2^49 + 152/10/2^49 by ring]
    refine add_le_add le_rfl ?_
    norm_num
  refine ⟨?_, near'⟩
  -- The last step is exact, because the result is large.
  have b1 : (15*((e:ℝ)+k+2) + 16)/2^49 ≤ 1/2^20 := by
    have : (e:ℝ)+k ≤ 128 := by exact_mod_cast ek
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have b2 := abs_near (x := log (dv y) + k*log 2) (y := dv (asif_df_fast2sum S d)) (d := 1/2^20)
    (by rw [abs_sub_comm]; exact near'.trans b1)
  exact fast_ok fS fd dz Sz (by
    have := le_abs_self (log (dv y) + k*log 2)
    norm_num [-abs_nonneg] at b2 large ⊢; linarith)

/-! The walk over the midpoints of the results. -/

open Hyp (Mix Patch Span weight)
open AsIf.Exp (units offset inCell cellOf LN)
open AsIfReal.Expm1

/-- A word of almost `2^23` units is a multiple of the unit. -/
theorem on_grid {x : W} {v : ℕ} (lo : (2^23 - 1/4)*2^v ≤ (val x : ℝ)) :
    ∃ N : ℤ, val x = N*((2^v : ℕ) : ℤ) := by
  have c := (val_code x).1
  have le : (val x : ℝ) ≤ ((val x).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
  rw [c] at le
  have lt : (x.toNat % 2^31) = (x.toNat % 2^31) := rfl
  generalize x.toNat % 2^31 = i at *
  have V0 : (1:ℝ) ≤ 2^v := one_le_pow₀ (by norm_num)
  by_cases small : i < 2^23
  · rw [value_low (by omega)] at c le
    have : (i:ℝ) ≤ 2^23 - 1 := by
      have : (i:ℝ) + 1 ≤ 2^23 := by exact_mod_cast small
      linarith
    exfalso; nlinarith
  · rw [value_fields (by omega)] at c le
    have big : v ≤ i/2^23 - 1 := by
      by_contra n
      have a : ((2^23 + i%2^23 : ℕ) : ℝ) ≤ 2^24 - 1 := by
        have : 2^23 + i%2^23 + 1 ≤ 2^24 := by omega
        have : ((2^23 + i%2^23 : ℕ) : ℝ) + 1 ≤ 2^24 := by exact_mod_cast this
        linarith
      have b : (2:ℝ)^(i/2^23-1)*2 ≤ 2^v := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have p : (0:ℝ) < 2^(i/2^23-1) := by positivity
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at le
      have := mul_le_mul_of_nonneg_right a p.le
      nlinarith
    obtain ⟨N, hN⟩ : ((2^v : ℕ) : ℤ) ∣ val x := by
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_natCast, c]
      exact Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 big) _
    exact ⟨N, by rw [hN, mul_comm]⟩

/-- The line of a mix without `e^-t`, in every cell. -/
theorem line_flat {m : Mix} {c Y : ℤ} {X : ℝ} (b0 : m.b = 0) (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56)
    (h1 : -64 ≤ c/32) :
    |((Poly.eval (m.line c) Y : ℤ) : ℝ)/2^612 - mixAt m X| ≤ 0.9/2^48*(|(m.a:ℝ)| * Real.exp X) := by
  have A := (term_near inside hY near h1).1
  have e : ((Poly.eval (m.line c) Y : ℤ) : ℝ)/2^612 =
      m.a*(((weight c : ℤ) : ℝ)/2^164*((Poly.eval Exp.taylor Y : ℤ)/2^448)) + m.c := by
    rw [Mix.eval_line, b0]
    generalize weight c = w1
    generalize weight (-c-1) = w2
    generalize Poly.eval Exp.taylor Y = p1
    generalize Poly.eval Exp.taylor (-Y) = p2
    have s : (2:ℝ)^612 = 2^164*2^448 := by rw [← pow_add]
    have n : (((2^612 : ℕ) : ℤ) : ℝ) = 2^612 := by rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    simp only [Int.cast_add, Int.cast_mul, n, zero_mul, add_zero]
    rw [s]; ring
  rw [e]
  unfold mixAt
  rw [b0, Int.cast_zero, zero_mul, add_zero, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  calc _ ≤ |(m.a:ℝ)| * (0.9/2^48*Real.exp X) := by gcongr
    _ = _ := by ring

/-- **A midpoint that the sweep of a span clears.** -/
theorem span_far {r : Span} {s z : ℤ} {X : ℝ} (X0 : 0 ≤ X) (h : X ≤ 128) (hb : r.mix.b = 0 ∨ X ≤ 40)
    (ok : r.sound = true) (swept : r.part 0 r.count = true) (lo : r.lo ≤ s) (hi : s < r.hi)
    (soft : (s - r.lo).toNat ∉ r.skip) (step : (r.step:ℝ)*s/2^80 = X) (hz : z % 2 = 1) :
    (0.988*r.r1*Real.exp X + r.r2)/2^50 ≤ |mixAt r.mix X - z*(2^r.K/2^24)| +
      0.9/2^48*(|(r.mix.a:ℝ)| * Real.exp X + |(r.mix.b:ℝ)| * Real.exp (-X)) := by
  obtain ⟨c, c1, c2, far⟩ := Span.clear ok swept lo hi soft
  have l := ln2_bounds
  have hK : 0 ≤ 588 + r.K := by
    simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at ok; omega
  obtain ⟨inside, size', near⟩ := cell_at (by rwa [abs_of_nonneg X0]) step c1 c2
  have b := abs_le.mp (inside_bound inside)
  have cell : -64 ≤ c/32 := by
    have c3 : (-4000:ℝ) < 2*c+1 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ log 2/64 by linarith [l.1])
      linarith [l.1]
    have c3 : (-4000:ℤ) < 2*c+1 := by exact_mod_cast c3
    omega
  have line : |((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612 - mixAt r.mix X| ≤
      0.9/2^48*(|(r.mix.a:ℝ)| * Real.exp X + |(r.mix.b:ℝ)| * Real.exp (-X)) := by
    rcases hb with b0 | small
    · refine (line_flat b0 inside size' near cell).trans ?_
      rw [b0, Int.cast_zero, abs_zero, zero_mul, add_zero]
    · refine Expm1.line_near inside size' near cell ?_
      have c4 : (2*c+1 : ℝ) < 4000 := by
        by_contra n
        have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ log 2/64 by linarith [l.1])
        linarith [l.1]
      have c4 : (2*c+1 : ℤ) < 4000 := by exact_mod_cast c4
      omega
  have T := (term_near inside size' near cell).2
  have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
  rw [Nat.cast_natAbs, Int.cast_abs, gap_real] at f
  have h1 : (2:ℝ)^(588 + r.K).toNat = 2^588*2^r.K := split_power (by push_cast; ring) (by omega)
  have h2 : (2:ℝ)^612 = 2^164*(2^398*2^50) := by rw [← pow_add, ← pow_add]
  have h3 : (2:ℝ)^588 = 2^164*(2^398*2^26) := by rw [← pow_add, ← pow_add]
  have h4 : (((2:ℤ)^(588 + r.K).toNat : ℤ) : ℝ) = 2^588*2^r.K := by rw [Int.cast_pow, Int.cast_ofNat, h1]
  rw [Int.cast_sub, Int.cast_mul, h4, h3] at f
  have tri := abs_add_le (((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612 - mixAt r.mix X)
    (mixAt r.mix X - z*(2^r.K/2^24))
  rw [sub_add_sub_cancel] at tri
  have key : (0.988*r.r1*Real.exp X + r.r2)/2^50 ≤
      |((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612 - z*(2^r.K/2^24)| := by
    clear tri line
    rw [h2]
    generalize ((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = P at *
    generalize ((weight c : ℤ) : ℝ) = w at *
    have A0 : (0:ℝ) < 2^164 := by positivity
    have B0 : (0:ℝ) < 2^398 := by positivity
    generalize (2:ℝ)^164 = A at *
    generalize (2:ℝ)^398 = B at *
    have e : P/(A*(B*2^50)) - z*(2^r.K/2^24) = (P - z*(A*(B*2^26)*2^r.K))/(A*(B*2^50)) := by
      rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; ring
    rw [e, abs_div, abs_of_pos (show 0 < A*(B*2^50) by positivity), le_div_iff₀ (by positivity)]
    refine le_trans ?_ f
    have T' : 0.988*Real.exp X*A ≤ w := by rwa [le_div_iff₀ A0] at T
    have : 0.988*Real.exp X*A*r.r1 ≤ w*r.r1 := by gcongr
    calc (0.988*r.r1*Real.exp X + r.r2)/2^50*(A*(B*2^50)) = (0.988*Real.exp X*A*r.r1 + A*r.r2)*B := by
          ring
      _ ≤ _ := by gcongr
  linarith

/-- **A midpoint that the sweep of a patch clears.** -/
theorem patch_far {r : Patch} {s z : ℤ} {X : ℝ} (h : |X| ≤ 1/4) (hX : X*2^r.g = s) (ok : r.sound = true)
    (hd : r.d ≤ 14) (swept : r.swept = true) (lo : r.lo ≤ s) (hi : s < r.hi)
    (soft : (s - r.lo).toNat ∉ r.skip) (hz : z % 2 = 1) :
    r.rel*(2^24/2^r.g)^r.d/2^50 ≤ |mixAt r.mix X - z*(2^r.K/2^24)| +
      (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X|^3/2^63) := by
  have G0 : (0:ℝ) < 2^r.g := by positivity
  have len : AsIf.Hyp.inverse.length = 15 := rfl
  have val : ((Poly.eval (r.mix.series r.g 0 AsIf.Hyp.inverse) s : ℤ) : ℝ)/2^(100 + 14*r.g) =
      macl r.mix X 0 AsIf.Hyp.inverse/2^100 := by
    have h := series_real (m := r.mix) hX AsIf.Hyp.inverse 0
    rw [len, show r.g*15 = 14*r.g + r.g by ring, pow_add] at h
    have h : ((Poly.eval (r.mix.series r.g 0 AsIf.Hyp.inverse) s : ℤ) : ℝ) = 2^(14*r.g)*macl r.mix X 0 AsIf.Hyp.inverse := by
      apply mul_right_cancel₀ G0.ne'; rw [h]; ring
    rw [h, pow_add, mul_comm ((2:ℝ)^100), mul_div_mul_left _ _ (by positivity)]
  have near : |((Poly.eval (r.mix.series r.g 0 AsIf.Hyp.inverse) s : ℤ) : ℝ)/2^(100 + 14*r.g) - mixAt r.mix X| ≤
      (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X|^3/2^63) := by
    rw [val, macl_split]
    have p := macl_near h
    have q := macl_near (X := -X) (by rwa [abs_neg])
    rw [abs_neg] at q
    unfold mixAt
    generalize macl ⟨1, 0, 0⟩ X 0 AsIf.Hyp.inverse/2^100 = u at *
    generalize macl ⟨1, 0, 0⟩ (-X) 0 AsIf.Hyp.inverse/2^100 = v at *
    rw [show r.mix.a*u + r.mix.b*v + r.mix.c - (r.mix.a*Real.exp X + r.mix.b*Real.exp (-X) + r.mix.c) =
      r.mix.a*(u - Real.exp X) + r.mix.b*(v - Real.exp (-X)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    gcongr
  have ht : 0 ≤ 76 + 14*(r.g:ℤ) + r.K := by
    have := of_decide_eq_true ok; omega
  have f := (Nat.cast_le (α := ℝ)).mpr (Patch.clear ok swept lo hi soft hz)
  rw [Nat.cast_natAbs, Int.cast_abs] at f
  have h1 : (2:ℝ)^(76 + 14*(r.g:ℤ) + r.K).toNat = 2^(76 + 14*r.g)*2^r.K :=
    split_power (by push_cast; ring) ht
  have h4 : (((2:ℤ)^(76 + 14*(r.g:ℤ) + r.K).toNat : ℤ) : ℝ) = 2^(76 + 14*r.g)*2^r.K := by
    rw [Int.cast_pow, Int.cast_ofNat, h1]
  have h5 : ((r.rel*2^(50 + 24*r.d + (14-r.d)*r.g) : ℕ) : ℝ) = r.rel*(2^24/2^r.g)^r.d/2^50*2^(100 + 14*r.g) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hd
    rw [show 14 - r.d = a by omega, show 100 + 14*r.g = 100 + (r.d*r.g + a*r.g) by rw [ha]; ring]
    push_cast
    rw [div_pow, ← pow_mul, ← pow_mul, pow_add, pow_add, pow_add, pow_add, mul_comm r.g r.d]
    have c := div_mul_cancel₀ ((2:ℝ)^(24*r.d)) (by positivity : (2:ℝ)^(r.d*r.g) ≠ 0)
    linear_combination (-(r.rel:ℝ)*2^50*2^(a*r.g))*c
  rw [Int.cast_sub, Int.cast_mul, h4, h5] at f
  have S : (0:ℝ) < 2^(100 + 14*r.g) := by positivity
  have e (P : ℝ) : P/2^(100 + 14*r.g) - z*(2^r.K/2^24) = (P - z*(2^(76 + 14*r.g)*2^r.K))/2^(100 + 14*r.g) := by
    rw [show 100 + 14*r.g = 24 + (76 + 14*r.g) by ring, pow_add 2 24, eq_div_iff (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity)]
    ring
  have tri := abs_add_le (((Poly.eval (r.mix.series r.g 0 AsIf.Hyp.inverse) s : ℤ) : ℝ)/2^(100 + 14*r.g) - mixAt r.mix X)
    (mixAt r.mix X - z*(2^r.K/2^24))
  rw [sub_add_sub_cancel] at tri
  have key : (r.rel:ℝ)*(2^24/2^r.g)^r.d/2^50 ≤
      |((Poly.eval (r.mix.series r.g 0 AsIf.Hyp.inverse) s : ℤ) : ℝ)/2^(100 + 14*r.g) - z*(2^r.K/2^24)| := by
    rw [e, abs_div, abs_of_pos S, le_div_iff₀ S]
    exact f
  linarith

theorem mix_eq (σ : ℤ) (h w : ℕ) (t : ℝ) :
    mixAt (mix σ h w) t = 2^h*(Real.exp t + σ*Real.exp (-t)) + 2^w := by
  unfold mixAt mix; push_cast; ring

/-- `e^t + σ*e^-t` grows for `t ≥ 0`. -/
theorem climbs {σ : ℤ} (hσ : σ.natAbs ≤ 1) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) :
    Real.exp a + σ*Real.exp (-a) ≤ Real.exp b + σ*Real.exp (-b) := by
  have e1 := Real.exp_le_exp.mpr ab
  have e2 := Real.exp_le_exp.mpr (neg_le_neg ab)
  have s : σ = -1 ∨ σ = 0 ∨ σ = 1 := by omega
  rcases s with rfl | rfl | rfl
  · push_cast; linarith
  · push_cast; linarith
  · push_cast
    have c := Real.cosh_le_cosh.mpr (show |a| ≤ |b| by rwa [abs_of_nonneg a0, abs_of_nonneg (a0.trans ab)])
    rw [Real.cosh_eq, Real.cosh_eq] at c; linarith

/-- What the tolerance `T` for `2*x` has to leave of the separation of a part. -/
def Room (p : Part) (t T : ℝ) : Prop :=
  match p.sweep with
  | .inl r => T + t^3/2^62 < p.rate*(2^24/2^r.g)^r.d/2^50
  | .inr _ => T + 36/10/2^50*(Real.exp t + Real.exp (-t)) < p.rate*(988/1000*Real.exp t + 1)/2^50

/-- The powers in the units, without evaluating them. -/
theorem units_split (w : ℕ) : ∃ U : ℝ, 0 < U ∧ (3628800:ℝ)*2^1956 = U ∧ (3628800:ℝ)*2^(1954+w) = U/4*2^w ∧
    (3628800:ℝ)*2^(1956+w) = U*2^w ∧ (3628800:ℝ)*2^(1957+w) = 2*U*2^w ∧
    (3628800:ℝ)*2^(1982+w) = 2^26*U*2^w := by
  have key (n : ℕ) : ∃ U : ℝ, 0 < U ∧ (3628800:ℝ)*2^(n+2) = U ∧ (3628800:ℝ)*2^(n+w) = U/4*2^w ∧
      (3628800:ℝ)*2^(n+2+w) = U*2^w ∧ (3628800:ℝ)*2^(n+3+w) = 2*U*2^w ∧ (3628800:ℝ)*2^(n+28+w) = 2^26*U*2^w :=
    ⟨3628800*2^(n+2), by positivity, rfl, by ring, by ring, by ring, by ring⟩
  exact key 1954

theorem units_point {U : ℝ} (h : (3628800:ℝ)*2^1956 = U) (v : ℝ) : v*(3628800*2^1808) = 2*(v/2^149)*U := by
  have key (n : ℕ) : v*(3628800*2^n) = 2*(v/2^149)*(3628800*2^(n+148)) := by
    rw [pow_add]
    generalize (2:ℝ)^n = T
    ring
  rw [← h]
  exact key 1808

/-- **The input near a midpoint of a part is one of the listed ones, and there the result is right.** -/
theorem part_real {p : Part} (ok : p.ok = true) (swept : p.swept = true) {good : W → Bool}
    (hits : p.right good = true) {s : ℤ} (lo : p.lo ≤ s) (hi : s < p.hi) (odd : s % 2 = 1)
    {x : W} (fx : finite x) (x0 : val x ≠ 0) {t T : ℝ} (ht : t*2^p.g = s)
    (near : |Real.exp t + p.σ*Real.exp (-t) - 2*real x| ≤ T) (small : 2^p.h*T ≤ 2^p.w/4)
    (room : Room p t T) : good x = true := by
  unfold Part.ok at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sound, σ1⟩, g60⟩, h149⟩, w104⟩, lo0⟩, lohi⟩, top⟩, start⟩, -⟩ := ok
  have G0 : (0:ℝ) < 2^p.g := by positivity
  have H0 : (0:ℝ) < 2^p.h := by positivity
  have W0 : (0:ℝ) < 2^p.w := by positivity
  have size {s : ℤ} (a : 0 ≤ s) (b : s ≤ p.hi) {t : ℝ} (ht : t*2^p.g = s) : 0 ≤ t ∧ |t| ≤ 128 := by
    have t0 : 0 ≤ t := by
      by_contra n
      have := mul_neg_of_neg_of_pos (not_le.mp n) G0
      rw [ht] at this
      have : s < 0 := by exact_mod_cast this
      omega
    refine ⟨t0, ?_⟩
    rw [abs_of_nonneg t0]
    have : (s:ℝ) ≤ ((2^(p.g+7) : ℤ) : ℝ) := by exact_mod_cast b.trans top
    rw [← ht] at this
    push_cast at this
    rw [pow_add] at this
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) G0
    ring
  obtain ⟨t0, t128⟩ := size (lo0.trans lo) (by omega) ht
  have near' := abs_le.mp near
  -- The input is on the grid.
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val x = N*((2^(p.w+149-p.h) : ℕ) : ℤ) := by
    refine on_grid ?_
    unfold Part.starts at start
    simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at start
    obtain ⟨⟨⟨cell, c1⟩, c2⟩, start⟩ := start
    have hl : ((p.lo:ℝ)/2^p.g)*2^p.g = p.lo := by field_simp
    obtain ⟨l0, l1⟩ := size lo0 (by omega) hl
    have m := (abs_le.mp (mix_point (m := p.mix) g60 hl l1 cell c1 c2)).2
    have start := (Int.cast_le (R := ℝ)).mpr start
    obtain ⟨U, U0, hU, u4, -, -, -⟩ := units_split p.w
    rw [Int.cast_add, Int.cast_mul, units_real, u4] at start
    rw [hU] at m
    clear hU u4
    have a : (2^26+3)*2^p.w/4 ≤ mixAt p.mix ((p.lo:ℝ)/2^p.g) := by
      refine le_of_mul_le_mul_right ?_ U0
      push_cast at start; linarith
    have b := climbs σ1 l0 (show (p.lo:ℝ)/2^p.g ≤ t by
      rw [div_le_iff₀ G0, ht]; exact_mod_cast lo)
    have b := mul_le_mul_of_nonneg_left b H0.le
    unfold Part.mix at a
    rw [mix_eq] at a
    have c := mul_le_mul_of_nonneg_left near'.2 H0.le
    have key : (2^23 - 1/4)*2^p.w ≤ 2^p.h*real x := by linarith
    unfold real at key
    have e : (2:ℝ)^(p.w+149-p.h)*2^p.h = 2^p.w*2^149 := by
      rw [← pow_add, ← pow_add, show p.w+149-p.h+p.h = p.w+149 by omega]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at key
    refine le_of_mul_le_mul_right ?_ H0
    rw [mul_assoc, e]; linarith
  have rx : 2^p.h*real x = N*2^p.w := by
    unfold real
    rw [hN]
    have e : (2:ℝ)^(p.w+149-p.h)*2^p.h = 2^p.w*2^149 := by
      rw [← pow_add, ← pow_add, show p.w+149-p.h+p.h = p.w+149 by omega]
    push_cast
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination (N:ℝ)*e
  -- The mix is near an odd multiple.
  have odd' : |mixAt p.mix t - ((2*N+1 : ℤ) : ℝ)*2^p.w| ≤ 2^p.h*T := by
    unfold Part.mix
    rw [mix_eq, show 2^p.h*(Real.exp t + p.σ*Real.exp (-t)) + 2^p.w - ((2*N+1 : ℤ) : ℝ)*2^p.w =
      2^p.h*(Real.exp t + p.σ*Real.exp (-t) - 2*real x) by push_cast; linear_combination 2*rx, abs_mul,
      abs_of_pos H0]
    gcongr
  have T0 : 0 ≤ T := (abs_nonneg _).trans near
  have absσ : |(p.σ:ℝ)| ≤ 1 := by
    have : |p.σ| ≤ 1 := by rw [Int.abs_eq_natAbs]; exact_mod_cast σ1
    exact_mod_cast this
  have ab : |(p.mix.a:ℝ)| = 2^p.h ∧ |(p.mix.b:ℝ)| ≤ 2^p.h := by
    unfold Part.mix mix
    push_cast
    rw [abs_mul, abs_of_pos H0]
    exact ⟨rfl, mul_le_of_le_one_left H0.le absσ⟩
  have K (K : ℤ) (hK : K = 24 + p.w) : (2:ℝ)^K/2^24 = 2^p.w := by
    rw [hK, zpow_add₀ (by norm_num)]
    simp only [zpow_natCast]
    rw [show (2:ℝ)^(24:ℤ) = 2^24 from zpow_ofNat _ _]; ring
  by_cases soft : (s - p.lo).toNat ∉ p.skip
  · exfalso
    rcases hp : p.sweep with r | r
    · unfold Part.sound at sound
      unfold Room at room
      unfold Part.swept at swept
      unfold Part.lo at lo soft
      unfold Part.hi at hi
      unfold Part.skip at soft
      unfold Part.g at ht
      rw [hp] at sound room swept lo hi soft ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at sound
      obtain ⟨⟨⟨⟨⟨⟨sound, hm⟩, hK⟩, hr⟩, hd⟩, quarter⟩, g2⟩ := sound
      have t4 : |t| ≤ 1/4 := by
        rw [abs_of_nonneg t0]
        have : (s:ℝ) ≤ ((2^(r.g-2) : ℤ) : ℝ) := by exact_mod_cast (hi.le.trans quarter)
        rw [← ht] at this
        push_cast at this
        have e : (2:ℝ)^r.g = 2^(r.g-2)*4 := by
          rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
        rw [e] at this
        have q : (0:ℝ) < 2^(r.g-2) := by positivity
        refine le_of_mul_le_mul_right ?_ q
        linarith
      have f := patch_far t4 ht sound hd swept lo hi soft (z := 2*N+1) (by omega)
      rw [K r.K hK, hm, hr, abs_of_nonneg t0, ab.1] at f
      have f := f.trans (add_le_add odd' (mul_le_mul_of_nonneg_right (add_le_add_right ab.2 (2^p.h))
        (by positivity : 0 ≤ t^3/2^63)))
      have room := mul_lt_mul_of_pos_left room H0
      push_cast at f
      have e : 2^p.h*((p.rate:ℝ)*(2^24/2^r.g)^r.d/2^50) = p.rate*2^p.h*(2^24/2^r.g)^r.d/2^50 := by ring
      rw [e] at room
      have e : (2^p.h+2^p.h)*(t^3/2^63) = 2^p.h*(t^3/2^62) := by ring
      rw [e] at f
      linarith
    · unfold Part.sound at sound
      unfold Room at room
      unfold Part.swept at swept
      unfold Part.lo at lo soft
      unfold Part.hi at hi
      unfold Part.skip at soft
      unfold Part.g at ht g60
      rw [hp] at sound room swept lo hi soft ht g60
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at sound
      obtain ⟨⟨⟨⟨⟨sound, hm⟩, hK⟩, hr1⟩, hr2⟩, far⟩ := sound
      have f := span_far (X := t) t0 (by rwa [abs_of_nonneg t0] at t128) (by
          rcases far with z | z
          · left; rw [hm]; unfold Part.mix mix; rw [z]; simp
          · right
            have : (s:ℝ) ≤ ((40*2^r.g : ℤ) : ℝ) := by exact_mod_cast (hi.le.trans z)
            rw [← ht] at this
            push_cast at this
            exact le_of_mul_le_mul_right this (by positivity)) sound swept lo hi soft
        (by
          dsimp only at g60
          unfold Span.step
          rw [div_eq_iff (by positivity), ← ht, show (2:ℝ)^80 = 2^(80-r.g)*2^r.g by rw [← pow_add]; congr 1; omega]
          push_cast; ring) (z := 2*N+1) (by omega)
      rw [K r.K hK, hm, hr1, hr2, ab.1] at f
      have e0 := Real.exp_pos t
      have e1 := Real.exp_pos (-t)
      have q : 0.9/2^48*(2^p.h * Real.exp t + |(p.mix.b:ℝ)| * Real.exp (-t)) ≤
          2^p.h*(36/10/2^50*(Real.exp t + Real.exp (-t))) := by
        have := mul_le_mul_of_nonneg_right ab.2 e1.le
        calc _ ≤ 0.9/2^48*(2^p.h * Real.exp t + 2^p.h * Real.exp (-t)) := by gcongr
          _ = _ := by rw [show (0.9:ℝ) = 9/10 by norm_num]; ring
      have f := f.trans (add_le_add odd' q)
      have room := mul_lt_mul_of_pos_left room H0
      push_cast at f
      have e : (0.988*(p.rate*2^p.h)*Real.exp t + p.rate*2^p.h)/2^50 =
        2^p.h*(p.rate*(988/1000*Real.exp t + 1)/2^50) := by rw [show (0.988:ℝ) = 988/1000 by norm_num]; ring
      rw [e] at f
      linarith
  · have hg := Part.of_hits hits (not_not.mp soft) lo hi odd
    unfold Part.goodNear at hg
    simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨cell, c1⟩, c2⟩, slack, hg⟩ := hg
    have m := mix_point (m := p.mix) g60 ht t128 cell c1 c2
    generalize p.mix.precise p.g s (cellOf (2^100) p.g s) = P at *
    generalize p.mix.slack (cellOf (2^100) p.g s) = d at *
    have slack := (Int.cast_le (R := ℝ)).mpr slack
    have quot : P/units (1957+p.w) = N := by
      have U0 : (0:ℤ) < units (1957+p.w) := by unfold units; positivity
      obtain ⟨U, U1, hU, -, u6, u7, -⟩ := units_split p.w
      have uu : ((units (1957+p.w) : ℤ) : ℝ) = 2*U*2^p.w := by rw [units_real, u7]
      have us : ((units (1956+p.w) : ℤ) : ℝ) = U*2^p.w := by rw [units_real, u6]
      rw [Int.cast_mul, us] at slack
      rw [hU] at m
      clear hU u6 u7 us
      have o := abs_le.mp (odd'.trans small)
      have o1 := mul_le_mul_of_nonneg_right o.1 U1.le
      have o2 := mul_le_mul_of_nonneg_right o.2 U1.le
      have m := abs_le.mp m
      have WU : 0 < 2^p.w*U := mul_pos W0 U1
      push_cast at o1 o2 slack
      refine le_antisymm (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul U0).mpr ?_)) ((Int.le_ediv_iff_mul_le U0).mpr ?_)
      · have : (P:ℝ) < (((N+1)*units (1957+p.w) : ℤ) : ℝ) := by
          rw [Int.cast_mul, uu]; push_cast; linarith [m.2]
        exact_mod_cast this
      · have : (((N*units (1957+p.w) : ℤ)) : ℝ) ≤ P := by
          rw [Int.cast_mul, uu]; linarith [m.1]
        exact_mod_cast this
    rw [quot] at hg
    exact goodAt_sound hg fx hN (by rw [← hN]; exact x0)

/-- How far `e^t + σ*e^-t` can be from twice the input, when the result is within `δ` of `t`. A part without
`e^-t` leaves that term out. -/
noncomputable def spread (σ : ℤ) (p : Part) (t δ : ℝ) : ℝ :=
  (Real.exp t + Real.exp (-t))*((1+1/2^16)*δ) + if p.σ = σ then 0 else Real.exp (-t)

theorem spread_real {σ : ℤ} (hσ : σ.natAbs ≤ 1) {p : Part} (fam : p.σ = σ ∨ p.σ = 0) {t θ δ : ℝ}
    (near : |t - θ| ≤ δ) (small : δ ≤ 1/2^18) {X : ℝ} (hX : Real.exp θ + σ*Real.exp (-θ) = 2*X) :
    |Real.exp t + p.σ*Real.exp (-t) - 2*X| ≤ spread σ p t δ := by
  have D0 : 0 ≤ δ := (abs_nonneg _).trans near
  have absσ : |(σ:ℝ)| ≤ 1 := by
    have : |σ| ≤ 1 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hσ
    exact_mod_cast this
  have step {u v : ℝ} (h : |v - u| ≤ δ) : |Real.exp u - Real.exp v| ≤ Real.exp u*((1+1/2^16)*δ) := by
    have e : Real.exp v = Real.exp u*Real.exp (v-u) := by rw [← Real.exp_add]; ring_nf
    have b := Real.abs_exp_sub_one_sub_id_le (x := v-u) (h.trans (small.trans (by norm_num)))
    have c := abs_add_le (Real.exp (v-u) - 1 - (v-u)) (v-u)
    rw [show Real.exp (v-u) - 1 - (v-u) + (v-u) = Real.exp (v-u) - 1 by ring] at c
    have sq : (v-u)^2 ≤ δ*(1/2^18) := by
      rw [← sq_abs, pow_two]; exact mul_le_mul h (h.trans small) (abs_nonneg _) D0
    rw [e, show Real.exp u - Real.exp u*Real.exp (v-u) = -(Real.exp u*(Real.exp (v-u) - 1)) by ring, abs_neg,
      abs_mul, abs_of_pos (Real.exp_pos u)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos u).le
    norm_num at *; linarith
  have a := step (u := t) (v := θ) (by rwa [abs_sub_comm])
  have b := step (u := -t) (v := -θ) (by rw [show -θ - -t = t - θ by ring]; exact near)
  have b' : |(σ:ℝ)*(Real.exp (-t) - Real.exp (-θ))| ≤ Real.exp (-t)*((1+1/2^16)*δ) := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) absσ).trans b
  unfold spread
  rw [← hX]
  split
  · next h =>
    rw [h, show Real.exp t + σ*Real.exp (-t) - (Real.exp θ + σ*Real.exp (-θ)) =
      (Real.exp t - Real.exp θ) + σ*(Real.exp (-t) - Real.exp (-θ)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  · next h =>
    have z : p.σ = 0 := by tauto
    rw [z, Int.cast_zero, show Real.exp t + 0*Real.exp (-t) - (Real.exp θ + σ*Real.exp (-θ)) =
      (Real.exp t - Real.exp θ) + (σ*(Real.exp (-t) - Real.exp (-θ)) - σ*Real.exp (-t)) by ring]
    have c : |(σ:ℝ)*Real.exp (-t)| ≤ Real.exp (-t) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_of_le_one_left (Real.exp_pos _).le absσ
    refine (abs_add_le _ _).trans ((add_le_add a ((abs_sub _ _).trans (add_le_add b' c))).trans ?_)
    linarith

/-- **The walk.** Either the result `θ` for the input `x` is away from all midpoints, or `x` is a listed input. -/
theorem walk {parts : List Part} {good : W → Bool}
    (all : ∀ p ∈ parts, p.ok = true ∧ p.swept = true ∧ p.right good = true)
    {x : W} (fx : finite x) (x0 : val x ≠ 0) {θ δ : ℝ} {g : ℕ} {a b : ℤ} (hg : g ≤ 150)
    (cov : covered parts g a b = true) (s0 : 2^24 ≤ θ*2^g) (s1 : θ*2^g ≤ 2^25) (δ1 : δ*2^g ≤ 1/4)
    (range : ∀ z : ℤ, z % 2 = 1 → |θ*2^g - z| < 1/4 → a ≤ z ∧ z < b)
    (tol : ∀ p ∈ parts, p.g = g → ∀ t, |t - θ| < δ → (p.lo:ℝ) ≤ t*2^g → t*2^g < p.hi →
      ∃ T, |Real.exp t + p.σ*Real.exp (-t) - 2*real x| ≤ T ∧ 2^p.h*T ≤ 2^p.w/4 ∧ Room p t T) :
    (∀ i, δ ≤ |θ - cut i|) ∨ good x = true := by
  have G0 : (0:ℝ) < 2^g := by positivity
  by_cases far : ∀ z : ℤ, z % 2 = 1 → δ*2^g ≤ |θ*2^g - z|
  · exact .inl fun i => le_of_mul_le_mul_right (far_all hg s0 s1 (by linarith) far i) G0
  right
  push Not at far
  obtain ⟨z, zo, zn⟩ := far
  obtain ⟨m0, m1⟩ := range z zo (lt_of_lt_of_le zn δ1)
  obtain ⟨p, mem, l, h⟩ := Hyp.covers_sound cov m0 m1
  dsimp only at l h
  obtain ⟨mem, pg⟩ := List.mem_filter.mp mem
  have pg : p.g = g := by simpa using pg
  obtain ⟨ok, sw, hit⟩ := all p mem
  have ht : ((z:ℝ)/2^g)*2^g = z := by field_simp
  have tn : |(z:ℝ)/2^g - θ| < δ := by
    rw [show (z:ℝ)/2^g - θ = -((θ*2^g - z)/2^g) by
      rw [sub_div, mul_div_cancel_right₀ _ G0.ne', neg_sub], abs_neg, abs_div, abs_of_pos G0,
      div_lt_iff₀ G0]
    exact zn
  obtain ⟨T, near, sm, room⟩ := tol p mem pg _ tn (by rw [ht]; exact_mod_cast l) (by rw [ht]; exact_mod_cast h)
  exact part_real ok sw hit l h zo fx x0 (by rw [pg]; exact ht) near sm room

/-- The scale of a binade of results. -/
theorem scale_of {θ : ℝ} {n : ℕ} (hi : θ < 128) (lo : 1/2^n ≤ θ) :
    ∃ g, 18 ≤ g ∧ g ≤ 24+n ∧ 2^24 ≤ θ*2^g ∧ θ*2^g < 2^25 := by
  obtain ⟨j, hj, b0, b1⟩ := Asin.binade (y := θ/64) (n+6) (by linarith) (by
    rw [pow_add, le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) lo
    ring)
  have J0 : (0:ℝ) < 2^j := by positivity
  rw [div_le_iff₀ J0] at b0
  rw [lt_div_iff₀ J0] at b1
  refine ⟨18+j, by omega, by omega, ?_, ?_⟩ <;> rw [pow_add] <;> norm_num at * <;> linarith

/-! The midpoints around a result. -/

theorem side_end {P d E X U : ℝ} (U0 : 0 < U) (m : |P - E*U| ≤ d) :
    (P + d < X*U → E < X) ∧ (X*U + d < P → X < E) := by
  have m := abs_le.mp m
  exact ⟨fun h => lt_of_mul_lt_mul_right (by linarith [m.1]) U0.le,
    fun h => lt_of_mul_lt_mul_right (by linarith [m.2]) U0.le⟩

/-- The comparison in `side`, for any integers: `P` is near `E*U`, and `X*u` is `x*U`. -/
theorem side_cast {P d X u : ℤ} {E x U : ℝ} {above : Bool} (U0 : 0 < U) (m : |(P : ℝ) - E*U| ≤ (d : ℝ))
    (v : (X : ℝ)*u = x*U) (h : cond above (decide (X*u + d < P)) (decide (P + d < X*u)) = true) :
    bif above then x < E else E < x := by
  have s := side_end (X := x) U0 m
  rw [← v] at s
  cases above
  · exact s.1 (by exact_mod_cast of_decide_eq_true h)
  · exact s.2 (by exact_mod_cast of_decide_eq_true h)

theorem side_real {σ : ℤ} {above : Bool} {i : ℕ} {x : W} (h : side σ above i (val x) = true) :
    bif above then 2*real x < Real.exp (cut i) + σ*Real.exp (-cut i) else
      Real.exp (cut i) + σ*Real.exp (-cut i) < 2*real x := by
  unfold side at h
  simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨i0, i1⟩, ⟨⟨⟨⟨g60, cell⟩, c1⟩, c2⟩, top⟩, h⟩ := h
  have G0 : (0:ℝ) < 2^scaleOf i := by positivity
  have ht : cut i*2^scaleOf i = ((numerator i : ℤ) : ℝ) := by
    unfold cut
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    exact_mod_cast mid_split i0 i1
  have size : |cut i| ≤ 128 := by
    rw [abs_of_pos (Asin.cut_pos i)]
    refine le_of_mul_le_mul_right ?_ G0
    rw [ht]
    have : ((numerator i : ℕ) : ℝ) ≤ ((2^(scaleOf i+7) : ℕ) : ℝ) := by exact_mod_cast top
    rw [Int.cast_natCast]
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have m := mix_point (m := ⟨1, σ, 0⟩) g60 ht size cell c1 c2
  have e : mixAt ⟨1, σ, 0⟩ (cut i) = Real.exp (cut i) + σ*Real.exp (-cut i) := by
    unfold mixAt; push_cast; ring
  rw [e] at m
  generalize Mix.precise ⟨1, σ, 0⟩ (scaleOf i) (numerator i) (cellOf (2^100) (scaleOf i) (numerator i)) = P at m h
  generalize Mix.slack ⟨1, σ, 0⟩ (cellOf (2^100) (scaleOf i) (numerator i)) = d at m h
  generalize Real.exp (cut i) + σ*Real.exp (-cut i) = E at m ⊢
  clear cell c1 c2 top size ht e
  obtain ⟨u, hu⟩ : ∃ u, u = units 1808 := ⟨_, rfl⟩
  rw [← hu] at h
  have hu : (u : ℝ) = 3628800*2^1808 := by rw [hu, units_real]
  obtain ⟨U, U0, hU, -, -, -, -⟩ := units_split 0
  rw [hU] at m
  have v : ((val x : ℤ) : ℝ)*u = 2*real x*U := by
    rw [hu]
    unfold real
    exact units_point hU (val x)
  clear hu hU
  exact side_cast U0 m v h

theorem between_real {σ : ℤ} (hσ : σ.natAbs ≤ 1) {x y : W} (h : AsIf.Asinh.between σ x y = true) {θ : ℝ}
    (θ0 : 0 ≤ θ) (hX : Real.exp θ + σ*Real.exp (-θ) = 2*real x) : Nearest θ y := by
  unfold AsIf.Asinh.between at h
  simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨top, lo⟩, hi⟩ := h
  have y0 : 2^23 ≤ y.toNat - 1 := by
    unfold side at lo
    simp only [Bool.and_eq_true, Nat.ble_eq] at lo
    exact lo.1.1
  have lo := side_real lo
  have hi := side_real hi
  simp only [Bool.cond_false, Bool.cond_true] at lo hi
  rw [← hX] at lo hi
  refine Asin.nearest_between (by omega) top ?_ ?_
  · by_contra n
    linarith [climbs hσ θ0 (not_lt.mp n)]
  · by_contra n
    linarith [climbs hσ (Asin.cut_pos _).le (not_lt.mp n)]

/-! The branches that take a logarithm. -/

/-- The error of these branches. -/
noncomputable def logE (θ : ℝ) : ℝ := (48*θ + 135)/2^50

/-- The fields of a word of at least 1. -/
theorem split_code {h : W} (fh : finite h) (lo : 1 ≤ real h) : ∃ e m, h.toNat = (e+127)*2^23 + m ∧ m < 2^23 ∧
    e ≤ 127 ∧ 2^e ≤ real h ∧ real h = (1 + (m:ℝ)/2^23)*2^e := by
  have pos : h.toNat < 2^31 := by
    by_contra n
    have := (Sqrt1pm1.real_code h).2 (not_lt.mp n)
    linarith [abs_nonneg (real h)]
  have fin : h.toNat < 0x7f800000 := by
    have := fh; unfold finite at this; rw [F_sign, F_inf, Nat.mod_eq_of_lt pos] at this; exact this
  have one : 0x3f800000 ≤ h.toNat := by
    by_contra n
    have b := (abs_between (x := h) (i := 0) (j := 0x3f7fffff) (by omega) (by omega)).2
    rw [show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, abs_of_pos (by linarith)] at b
    have b := lo.trans b
    push_cast at b; norm_num at b
  refine ⟨h.toNat/2^23 - 127, h.toNat%2^23, by omega, by omega, by omega, ?_⟩
  obtain ⟨-, r⟩ := high_real (h := h) (e := h.toNat/2^23 - 127) (m := h.toNat%2^23) (by omega) (by omega) (by omega)
  refine ⟨?_, r⟩
  rw [r]
  have p : (0:ℝ) < 2^(h.toNat/2^23 - 127) := by positivity
  have q : (0:ℝ) ≤ ((h.toNat%2^23 : ℕ) : ℝ)/2^23 := by positivity
  nlinarith

/-- An exponent against the logarithm. -/
theorem exponent_le {e : ℕ} {Y : ℝ} (h : (2:ℝ)^e ≤ Y) : (e:ℝ) ≤ 14428/10000*log Y := by
  have a := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at a
  have l := Real.log_two_gt_d9
  have e0 : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have := mul_le_mul_of_nonneg_left l.le e0
  norm_num at *; linarith

/-- The logarithm of a pair near `Y`. -/
theorem log_pair {y : DF} (o : Ok y) {Y : ℝ} (Y1 : 53/50 ≤ Y) (Y2 : Y ≤ 2^40)
    (near : |dv y - Y| ≤ 103/10/2^48*Y) :
    Ok (asif_log_df y 0#32) ∧ |dv (asif_log_df y 0#32) - log Y| ≤ logE (log Y) - 1/2^88 := by
  have n := abs_le.mp near
  have D1 : 1059/1000 ≤ dv y := by norm_num at *; linarith
  have h0 := hi_pos o (by linarith)
  have pr := ok_parts o
  rw [abs_of_pos h0, abs_of_pos (by linarith : 0 < dv y)] at pr
  have h1 : 1058/1000 ≤ real y.hi := by norm_num at *; linarith
  obtain ⟨e, m, code, m23, e127, pw, val⟩ := split_code o.hi (by linarith)
  have e100 : e ≤ 100 := by
    by_contra n
    have a : (2:ℝ)^42 ≤ 2^e := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at *; linarith
  have E := exponent_le (e := e) (Y := Y*(1+1/2^22)) (by norm_num at *; linarith)
  have ly : log (Y*(1+1/2^22)) ≤ log Y + 1/2^22 := by
    rw [Real.log_mul (show 0 < Y by linarith).ne' (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+1/2^22 by norm_num)
    linarith
  have ld := Real.one_sub_inv_le_log_of_pos (show 0 < dv y by linarith)
  have inv : (dv y)⁻¹ ≤ 1000/1059 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num at *; linarith
  obtain ⟨ok, l⟩ := log_real (k := 0) o code m23 (.inl e100) (by omega) (fun z => by
    have z : e = 0 := by omega
    subst z
    rw [val] at h1
    have : (65536:ℝ) ≤ m := by norm_num at h1; linarith
    have : 65536 ≤ m := by exact_mod_cast this
    omega) (by rw [Nat.cast_zero, zero_mul, add_zero]; norm_num at *; linarith)
  rw [Nat.cast_zero, zero_mul, add_zero, add_zero, show BitVec.ofNat 32 0 = 0#32 from rfl] at l
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl] at ok
  refine ⟨ok, ?_⟩
  have c := Log.log_close (B := Y*(999/1000)) (by linarith) (show Y*(999/1000) ≤ dv y by norm_num at *; linarith)
    (show Y*(999/1000) ≤ Y by linarith) near
  have c : |log (dv y) - log Y| ≤ 1032/100/2^48 := by
    refine c.trans (le_of_eq_of_le (b := 103/10/2^48/(999/1000)) ?_ (by norm_num))
    rw [mul_comm Y, mul_div_mul_right _ _ (show 0 < Y by linarith).ne']
  have t := abs_add_le (dv (asif_log_df y 0#32) - log (dv y)) (log (dv y) - log Y)
  rw [sub_add_sub_cancel] at t
  refine t.trans ((add_le_add l c).trans ?_)
  unfold logE
  norm_num at *; linarith [(Nat.cast_nonneg e : (0:ℝ) ≤ e)]

/-- The square root of a pair near `Z`. -/
theorem root_near {r : DF} (o : Ok r) {Z : ℝ} (Z1 : 1/2^40 ≤ Z) (Z2 : Z ≤ 2^60)
    (near : |dv r - Z| ≤ 24/10/2^48*Z) :
    Ok (asif_sqrt_df2 r) ∧ 0 < √Z ∧ √Z ≤ 2^30 ∧ |dv (asif_sqrt_df2 r) - √Z| ≤ 826/100/2^48*√Z := by
  have n := abs_le.mp near
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) Z1
  have r0 : 0 < dv r := by norm_num at *; linarith
  have h0 := hi_pos o r0
  have pr := ok_parts o
  rw [abs_of_pos h0, abs_of_pos r0] at pr
  obtain ⟨os, V0, -, sq⟩ := df_sqrt_real o (by norm_num at *; linarith) (by norm_num at *; linarith)
  generalize asif_sqrt_df2 r = v at *
  obtain ⟨q, hq⟩ : ∃ q, q = √Z := ⟨_, rfl⟩
  have q1 : 0 < q := by rw [hq]; exact Real.sqrt_pos.mpr Z0
  have qq : q^2 = Z := by rw [hq]; exact Real.sq_sqrt Z0.le
  rw [← hq]
  have q60 : q ≤ 2^30 := by
    rw [hq, show (2:ℝ)^30 = √(2^60) by rw [show (2:ℝ)^60 = (2^30)^2 by norm_num]; exact (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt Z2
  have near2 : |dv v^2 - q^2| ≤ 165/10/2^48*q^2 := by
    rw [qq]
    have t := abs_add_le (dv v^2 - dv r) (dv r - Z)
    rw [sub_add_sub_cancel] at t
    norm_num [-abs_nonneg] at *; linarith
  have fac : |dv v - q| * (dv v + q) = |dv v^2 - q^2| := by
    rw [← abs_of_pos (by linarith : 0 < dv v + q), ← abs_mul]
    congr 1; ring
  have crude : |dv v - q| ≤ 165/10/2^48*q := by
    have : |dv v - q| * q ≤ 165/10/2^48*q*q := by
      have : |dv v - q| * q ≤ |dv v - q| * (dv v + q) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      rw [fac] at this
      exact this.trans (near2.trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_right this q1
  have vn := abs_le.mp crude
  refine ⟨os, q1, q60, ?_⟩
  have low : 1999/1000*q ≤ dv v + q := by norm_num at *; linarith
  have : |dv v - q| * (1999/1000*q) ≤ 826/100/2^48*q*(1999/1000*q) := by
    refine (mul_le_mul_of_nonneg_left low (abs_nonneg _)).trans ?_
    rw [fac]
    refine near2.trans ?_
    rw [show 826/100/2^48*q*(1999/1000*q) = 826/100/2^48*(1999/1000)*q^2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg q)
  exact le_of_mul_le_mul_right this (by linarith)

/-- `√Z + x` on pairs. -/
theorem root_sum {r : DF} (o : Ok r) {Z : ℝ} (Z1 : 1/2^40 ≤ Z) (Z2 : Z ≤ 2^60) (near : |dv r - Z| ≤ 24/10/2^48*Z)
    {x : W} (fx : finite x) (x0 : 0 ≤ real x) (x1 : real x ≤ 2^60) :
    Ok (asif_df_add_f (asif_sqrt_df2 r) x) ∧
      |dv (asif_df_add_f (asif_sqrt_df2 r) x) - (√Z + real x)| ≤ 103/10/2^48*(√Z + real x) := by
  obtain ⟨os, q1, q60, root⟩ := root_near o Z1 Z2 near
  generalize asif_sqrt_df2 r = v at *
  generalize √Z = q at *
  have vn := abs_le.mp root
  have V0 : 0 < dv v := by norm_num at *; linarith
  have hv := hi_pos os V0
  have pv := ok_parts os
  rw [abs_of_pos hv, abs_of_pos V0] at pv
  have sm := os.small
  rw [abs_of_pos hv] at sm
  obtain ⟨oa, t, -, -, t1, e⟩ := addf_real os.hi os.lo (sm.trans (by rw [abs_of_pos hv]; norm_num at *; linarith)) fx
    (by rw [abs_of_pos hv, abs_of_nonneg x0]; norm_num at *; linarith)
    (by rw [abs_of_pos hv, abs_of_pos (by linarith)]; norm_num at *; linarith)
  refine ⟨oa, ?_⟩
  rw [abs_of_pos (by linarith : 0 < real v.hi + real x)] at t1
  have s := abs_add_le (dv (asif_df_add_f v x) - (dv v + real x)) (dv v - q)
  rw [show dv (asif_df_add_f v x) - (dv v + real x) + (dv v - q) = dv (asif_df_add_f v x) - (q + real x) by ring] at s
  norm_num [-abs_nonneg] at *; linarith

/-- The words 1/4 and 1. -/
theorem quarter_word : finite 0x3e800000#32 ∧ real 0x3e800000#32 = 1/4 :=
  ⟨by unfold finite; decide +kernel, of_val (k := 2^147) (by decide +kernel) (by push_cast; norm_num)⟩

/-- `log (2*x)`, for the branches of large inputs. -/
theorem double_log {x : W} (fx : finite x) (lo : 2^16 ≤ real x) : Ok (asif_log_df ⟨x, 0#32⟩ 1#32) ∧
    |dv (asif_log_df ⟨x, 0#32⟩ 1#32) - log (2*real x)| ≤ (433/10*log (2*real x) + 93)/2^50 ∧
    11 ≤ log (2*real x) ∧ log (2*real x) ≤ 90 := by
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  obtain ⟨e, m, code, m23, e127, pw, val⟩ := split_code fx (le_trans (by norm_num) lo)
  have two := Real.log_two_gt_d9
  have two' := Real.log_two_lt_d9
  have L : log (2*real x) = log (real x) + ((1:ℕ):ℝ)*log 2 := by
    rw [Real.log_mul (by norm_num) x0.ne']; push_cast; ring
  have big : 16*log 2 ≤ log (real x) := by
    have := Real.log_le_log (by positivity) lo
    rwa [Real.log_pow] at this
  have top : log (real x) ≤ 128*log 2 := by
    have : real x ≤ 2^128 := by
      rw [val]
      have : (m:ℝ) ≤ 2^23 := by exact_mod_cast m23.le
      have a : 1 + (m:ℝ)/2^23 ≤ 2 := by
        have : (m:ℝ)/2^23 ≤ 1 := by rwa [div_le_one (by positivity)]
        linarith
      have b : (2:ℝ)^e ≤ 2^127 := pow_le_pow_right₀ (by norm_num) e127
      calc _ ≤ 2*(2:ℝ)^127 := mul_le_mul a b (by positivity) (by norm_num)
        _ = _ := by norm_num
    have := Real.log_le_log x0 this
    rwa [Real.log_pow] at this
  obtain ⟨op, ev⟩ := word_pair fx
  obtain ⟨ok, l⟩ := log_real (y := ⟨x, 0#32⟩) (k := 1) op code m23 (.inr ⟨rfl, e127⟩) (by omega) (by omega) (by
    rw [ev]; push_cast; norm_num at *; linarith)
  rw [ev, ← L, show BitVec.ofNat 32 1 = 1#32 from rfl] at l
  have E := exponent_le (e := e+1) (Y := 2*real x) (by rw [pow_succ]; linarith)
  refine ⟨ok, l.trans ?_, by rw [L]; push_cast; norm_num at *; linarith, by rw [L]; push_cast; norm_num at *; linarith⟩
  push_cast at E ⊢
  norm_num at *; linarith

/-- The correction of the branches of large inputs. -/
theorem large_real {x q : W} (fx : finite x) (lo : 2^16 ≤ real x) (hi : real x ≤ 2^30) {s : ℝ} (fq : finite q)
    (hq : real q = s/4) (hs : |s| = 1) {θ : ℝ} (near : |θ - (log (2*real x) + s/(4*real x^2))| ≤ 1/2^60) :
    let i := fdiv 0x3f800000#32 x
    let r := asif_df_add_f (asif_log_df ⟨x, 0#32⟩ 1#32) (fmul (fmul q i) i)
    Ok r ∧ |dv r - θ| ≤ logE θ - 1/2^88 := by
  intro i r
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  obtain ⟨o, l, big, top⟩ := double_log fx lo
  obtain ⟨X, hX⟩ : ∃ X, X = 1/real x := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have X1 : X ≤ 1/2^16 := by rw [hX]; exact one_div_le_one_div_of_le (by positivity) lo
  have X2 : 1/2^30 ≤ X := by rw [hX]; exact one_div_le_one_div_of_le x0 hi
  obtain ⟨fi, ei⟩ := div_real real_one.1 fx x0.ne' (by
    rw [real_one.2, abs_one, abs_of_pos x0]; norm_num at *; linarith)
  change finite i at fi
  change |real x * real i - real 0x3f800000#32| ≤ |real x| * (1/2^24 * |real i| + 1/2^150) at ei
  obtain ⟨I, hI⟩ : ∃ I, I = real i := ⟨_, rfl⟩
  -- The quotient.
  have eI : |I - X| ≤ 1/2^23*X := by
    rw [real_one.2, ← hI, abs_of_pos x0] at ei
    have e : real x*I - 1 = real x*(I - X) := by
      have c : real x*X = 1 := by rw [hX, mul_one_div, div_self x0.ne']
      linear_combination c
    rw [e, abs_mul, abs_of_pos x0] at ei
    have ei := le_of_mul_le_mul_left ei x0
    have a := abs_add_le (I - X) X
    rw [sub_add_cancel, abs_of_pos X0] at a
    norm_num [-abs_nonneg] at *; linarith
  have nI := abs_le.mp eI
  have I0 : 0 < I := by norm_num at *; linarith
  have I1 : I ≤ 101/100/2^16 := by norm_num at *; linarith
  have aq : |real q| = 1/4 := by rw [hq, abs_div, hs]; norm_num
  -- The products.
  obtain ⟨f1, m1⟩ := mul_real fq fi (by rw [abs_mul, aq, ← hI, abs_of_pos I0]; norm_num at *; linarith)
  rw [abs_mul (real q), aq, ← hI, abs_of_pos I0] at m1
  have m1 : |real (fmul q i) - real q * I| ≤ 1/2^25*X := by norm_num [-abs_nonneg] at *; linarith
  have w1 : |real (fmul q i)| ≤ 1/3*X := by
    have a := abs_add_le (real (fmul q i) - real q * I) (real q * I)
    rw [sub_add_cancel, abs_mul (real q), aq, abs_of_pos I0] at a
    norm_num [-abs_nonneg] at *; linarith
  have XX : X^2 ≤ 1/2^32 := by
    calc X^2 ≤ (1/2^16)^2 := by gcongr
      _ = _ := by norm_num
  have XX0 : 1/2^60 ≤ X^2 := by
    calc 1/2^60 = (1/2^30:ℝ)^2 := by norm_num
      _ ≤ _ := by gcongr
  have IX : I ≤ 101/100*X := by norm_num at *; linarith
  have w2 : |real (fmul q i) * real i| ≤ 34/100*X^2 := by
    rw [← hI, abs_mul, abs_of_pos I0]
    calc _ ≤ 1/3*X*(101/100*X) := by gcongr
      _ ≤ _ := by linarith [sq_nonneg X]
  obtain ⟨f2, m2⟩ := mul_real f1 fi (w2.trans (by norm_num at *; linarith))
  have m2 : |real (fmul (fmul q i) i) - real (fmul q i) * real i| ≤ 1/2^24*X^2 := by
    norm_num [-abs_nonneg] at *; linarith
  have m3 : |(real (fmul q i) - real q * I)*I| ≤ 1/2^24*X^2 := by
    rw [abs_mul, abs_of_pos I0]
    calc _ ≤ 1/2^25*X*(101/100*X) := by gcongr
      _ ≤ _ := by norm_num; linarith [sq_nonneg X]
  have m4 : |real q*((I - X)*(I + X))| ≤ 101/100/2^24*X^2 := by
    rw [abs_mul, aq, abs_mul, abs_of_pos (add_pos I0 X0)]
    calc 1/4*(|I - X| * (I+X)) ≤ 1/4*(1/2^23*X*(201/100*X)) := by gcongr; linarith
      _ ≤ _ := by norm_num; linarith [sq_nonneg X]
  have corr : |real (fmul (fmul q i) i) - s/(4*real x^2)| ≤ 1/2^54 := by
    have e : s/(4*real x^2) = real q*X^2 := by rw [hq, hX]; ring
    have a := abs_add_le (real (fmul (fmul q i) i) - real (fmul q i) * real i)
      ((real (fmul q i) - real q * I)*I + real q*((I - X)*(I + X)))
    have b := abs_add_le ((real (fmul q i) - real q * I)*I) (real q*((I - X)*(I + X)))
    rw [show real (fmul (fmul q i) i) - real (fmul q i) * real i +
      ((real (fmul q i) - real q * I)*I + real q*((I - X)*(I + X))) =
      real (fmul (fmul q i) i) - real q*X^2 by rw [← hI]; ring] at a
    rw [e]; norm_num [-abs_nonneg] at *; linarith
  have small : |real (fmul (fmul q i) i)| ≤ 1/2^33 := by
    have a := abs_add_le (real (fmul (fmul q i) i) - real (fmul q i) * real i) (real (fmul q i) * real i)
    rw [sub_add_cancel] at a
    norm_num [-abs_nonneg] at *; linarith
  -- The sum.
  have n := abs_le.mp l
  have d0 : 109/10 ≤ dv (asif_log_df ⟨x, 0#32⟩ 1#32) := by norm_num at *; linarith
  have d1 : dv (asif_log_df ⟨x, 0#32⟩ 1#32) ≤ 91 := by norm_num at *; linarith
  have h0 := hi_pos o (by linarith)
  have pr := ok_parts o
  rw [abs_of_pos h0, abs_of_pos (by linarith : 0 < dv (asif_log_df ⟨x, 0#32⟩ 1#32))] at pr
  have sm := o.small
  rw [abs_of_pos h0] at sm
  have near' : |real (asif_log_df ⟨x, 0#32⟩ 1#32).hi + real (fmul (fmul q i) i)| ≤
      101/100*real (asif_log_df ⟨x, 0#32⟩ 1#32).hi ∧ 99/100*real (asif_log_df ⟨x, 0#32⟩ 1#32).hi ≤
      |real (asif_log_df ⟨x, 0#32⟩ 1#32).hi + real (fmul (fmul q i) i)| := by
    have c := abs_le.mp small
    rw [abs_of_pos (by norm_num at *; linarith)]
    constructor <;> norm_num at * <;> linarith
  obtain ⟨oa, t, t0, -, -, e⟩ := addf_real o.hi o.lo (sm.trans (by rw [abs_of_pos h0]; norm_num at *; linarith)) f2
    (by rw [abs_of_pos h0]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [abs_of_pos h0]; refine le_trans ?_ (mul_le_mul_of_nonneg_left near'.2 (by norm_num)); linarith)
  refine ⟨oa, ?_⟩
  have a1 := abs_add_le (dv r - (dv (asif_log_df ⟨x, 0#32⟩ 1#32) + real (fmul (fmul q i) i)))
    (dv (asif_log_df ⟨x, 0#32⟩ 1#32) - log (2*real x))
  have a2 := abs_add_le (real (fmul (fmul q i) i) - s/(4*real x^2)) (log (2*real x) + s/(4*real x^2) - θ)
  have a3 := abs_add_le (dv r - (dv (asif_log_df ⟨x, 0#32⟩ 1#32) + real (fmul (fmul q i) i)) +
    (dv (asif_log_df ⟨x, 0#32⟩ 1#32) - log (2*real x)))
    (real (fmul (fmul q i) i) - s/(4*real x^2) + (log (2*real x) + s/(4*real x^2) - θ))
  rw [show dv r - (dv (asif_log_df ⟨x, 0#32⟩ 1#32) + real (fmul (fmul q i) i)) +
    (dv (asif_log_df ⟨x, 0#32⟩ 1#32) - log (2*real x)) +
    (real (fmul (fmul q i) i) - s/(4*real x^2) + (log (2*real x) + s/(4*real x^2) - θ)) = dv r - θ by ring] at a3
  rw [abs_sub_comm] at near
  have far : |s/(4*real x^2)| ≤ 1/2^33 := by
    rw [show s/(4*real x^2) = s*(X^2/4) by rw [hX]; ring, abs_mul, hs, one_mul, abs_of_pos (by positivity)]
    norm_num at *; linarith
  have n1 := abs_le.mp near
  have n2 := abs_le.mp far
  have e : |dv r - (dv (asif_log_df ⟨x, 0#32⟩ 1#32) + real (fmul (fmul q i) i))| ≤
      1/2^24*(1+1/2^20)*(|t| + |real (asif_log_df ⟨x, 0#32⟩ 1#32).lo|) := e
  have near : |log (2*real x) + s/(4*real x^2) - θ| ≤ 1/2^60 := near
  unfold logE
  norm_num [-abs_nonneg] at *; linarith

/-! Tolerances and small lemmas that `acoshf` and `atanhf` share. -/

/-- The last midpoint of a part bounds the terms of the mix. -/
theorem top_real {p : Part} (ok : p.ok = true) {t : ℝ} (t0 : 0 ≤ t) (ht : t*2^p.g ≤ p.hi) :
    2^p.h*(Real.exp t + p.σ*Real.exp (-t)) ≤ 2^26*2^p.w := by
  unfold Part.ok at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, σ1⟩, g60⟩, -⟩, -⟩, lo0⟩, lohi⟩, top⟩, -⟩, stop⟩ := ok
  unfold Part.stops at stop
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at stop
  obtain ⟨⟨⟨cell, c1⟩, c2⟩, stop⟩ := stop
  have G0 : (0:ℝ) < 2^p.g := by positivity
  have hl : ((p.hi:ℝ)/2^p.g)*2^p.g = p.hi := by field_simp
  have th : t ≤ (p.hi:ℝ)/2^p.g := by rwa [le_div_iff₀ G0]
  have size : |(p.hi:ℝ)/2^p.g| ≤ 128 := by
    rw [abs_of_nonneg (t0.trans th), div_le_iff₀ G0]
    have : (p.hi:ℝ) ≤ ((2^(p.g+7) : ℤ) : ℝ) := by exact_mod_cast top
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have m := (abs_le.mp (mix_point (m := p.mix) g60 hl size cell c1 c2)).1
  have stop := (Int.cast_le (R := ℝ)).mpr stop
  obtain ⟨U, U0, hU, -, -, -, u8⟩ := units_split p.w
  rw [Int.cast_add, units_real, u8] at stop
  rw [hU] at m
  clear hU u8
  have a : mixAt p.mix ((p.hi:ℝ)/2^p.g) ≤ 2^26*2^p.w := by
    refine le_of_mul_le_mul_right ?_ U0
    linarith
  unfold Part.mix at a
  rw [mix_eq] at a
  have b := mul_le_mul_of_nonneg_left (climbs σ1 t0 th) (show (0:ℝ) ≤ 2^p.h by positivity)
  have w : (0:ℝ) < 2^p.w := by positivity
  linarith

/-- The checks on a span allow the error of the logarithm branches. -/
theorem loose_tol {σ : ℤ} {p : Part} (ok : p.ok = true) (loose : p.loose = true) (fam : p.σ = σ ∨ p.σ = 0)
    {t θ : ℝ} (t0 : 0 ≤ t) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 90) (near : |t - θ| < logE θ) (hi : t*2^p.g < p.hi)
    (lo : (p.lo:ℝ) ≤ t*2^p.g) :
    2^p.h*spread σ p t (logE θ) ≤ 2^p.w/4 ∧ Room p t (spread σ p t (logE θ)) := by
  have G0 : (0:ℝ) < 2^p.g := by positivity
  have W0 : (1:ℝ) ≤ 2^p.w := one_le_pow₀ (by norm_num)
  have top := top_real ok t0 hi.le
  have σ1 : p.σ.natAbs ≤ 1 := by
    unfold Part.ok at ok
    simp only [Bool.and_eq_true, Nat.ble_eq] at ok
    exact ok.1.1.1.1.1.1.1.1.2
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp t := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Real.exp (-t) := ⟨_, rfl⟩
  have cd : c*d = 1 := by rw [hc, hd, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have c1 : 1 ≤ c := by rw [hc]; exact Real.one_le_exp t0
  have d0 : 0 < d := by rw [hd]; exact Real.exp_pos _
  have d1 : d ≤ 1 := by nlinarith
  rcases hp : p.sweep with r | r
  · unfold Part.loose at loose; rw [hp] at loose; cases loose
  have g : p.g = r.g := by unfold Part.g; rw [hp]
  have rhi : p.hi = r.hi := by unfold Part.hi; rw [hp]
  have rlo : p.lo = r.lo := by unfold Part.lo; rw [hp]
  unfold Part.loose at loose
  rw [hp] at loose
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq] at loose
  obtain ⟨⟨rate, h26⟩, tail⟩ := loose
  rw [← g, ← rhi] at rate
  rw [← g, ← rlo] at tail
  -- The term that a part without `e^-t` leaves out.
  obtain ⟨x, hx⟩ : ∃ x, x = if p.σ = σ then 0 else d := ⟨_, rfl⟩
  have x1 : x ≤ c/2^56 := by
    rw [hx]
    split
    · positivity
    · next h =>
      have z : p.σ = 0 := by tauto
      have far : 20*2^p.g ≤ p.lo := tail.resolve_left (by omega)
      have far : (20:ℝ)*2^p.g ≤ p.lo := by exact_mod_cast far
      have t20 : 20 ≤ t := le_of_mul_le_mul_right (far.trans lo) G0
      have big : (2:ℝ)^28 ≤ c := by
        have l := Real.log_two_lt_d9
        rw [hc, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
        push_cast; norm_num at *; linarith
      have : d*2^28 ≤ 1 := by rw [← cd, mul_comm c]; exact mul_le_mul_of_nonneg_left big d0.le
      norm_num at *; linarith
  -- The error.
  have E0 : 0 ≤ logE θ := by unfold logE; positivity
  have E1 : logE θ ≤ 1/2^37 := by unfold logE; norm_num at *; linarith
  have n := abs_lt.mp near
  obtain ⟨B, hB⟩ : ∃ B, B = (1+1/2^16)*logE θ*2^50 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have B1 : B ≤ 48*t + 1351/10 := by rw [hB]; unfold logE at *; norm_num at *; linarith
  have B2 : B ≤ 2^13 := by rw [hB]; norm_num at *; linarith
  have e : spread σ p t (logE θ) = (c+d)*B/2^50 + x := by
    unfold spread; rw [← hc, ← hd, ← hx, hB]; ring
  rw [e]
  have cdB : (c+d)*B ≤ (1000/988*(988/1000*c+1))*B := mul_le_mul_of_nonneg_right (by linarith) B0
  constructor
  · have H1 : (2:ℝ)^p.h ≤ 2^26*2^p.w := by
      calc (2:ℝ)^p.h ≤ 2^26 := pow_le_pow_right₀ (by norm_num) h26
        _ ≤ _ := le_mul_of_one_le_right (by positivity) W0
    have H0 : (0:ℝ) < 2^p.h := by positivity
    have sd : -1 ≤ p.σ*d := by
      have s : p.σ = -1 ∨ p.σ = 0 ∨ p.σ = 1 := by omega
      rcases s with s | s | s <;> rw [s] <;> push_cast <;> linarith
    rw [← hc, ← hd] at top
    have hcB : 2^p.h*c ≤ 2^27*2^p.w := by
      have := mul_le_mul_of_nonneg_left sd H0.le
      linarith
    have cd2 : (c+d)*B ≤ c*(2*2^13) := by
      calc _ ≤ (2*c)*2^13 := mul_le_mul (by linarith) B2 B0 (by linarith)
        _ = _ := by ring
    have : (c+d)*B/2^50 + x ≤ c/2^35 := by norm_num at *; linarith
    calc _ ≤ 2^p.h*(c/2^35) := mul_le_mul_of_nonneg_left this H0.le
      _ = 2^p.h*c/2^35 := by ring
      _ ≤ 2^27*2^p.w/2^35 := by gcongr
      _ = 1/2^8*2^p.w := by ring
      _ ≤ _ := by linarith
  · unfold Room
    rw [hp]
    dsimp only
    rw [← hc, ← hd]
    have R : 1013/1000*(48*t + 140) ≤ p.rate := by
      have r1 : (1013:ℝ)*(48*p.hi + 140*2^p.g) ≤ 1000*(p.rate*2^p.g) := by exact_mod_cast rate
      refine le_of_mul_le_mul_right ?_ G0
      linarith
    obtain ⟨W, hW⟩ : ∃ W, W = 988/1000*c+1 := ⟨_, rfl⟩
    have Wp : 0 < W := by rw [hW]; positivity
    have key : 1000/988*(B + 36/10 + 1/64) < p.rate := by linarith
    have k := mul_lt_mul_of_pos_right key Wp
    have cW : (c+d) ≤ 1000/988*W := by rw [hW]; linarith
    have cB := mul_le_mul_of_nonneg_right cW B0
    rw [← hW, div_add' _ _ _ (by positivity), div_mul_eq_mul_div, ← add_div, div_lt_div_iff_of_pos_right (by positivity)]
    have x2 : x*2^50 ≤ c/64 := by norm_num at *; linarith
    have c2 : c ≤ 1000/988*W := by linarith
    linarith

/-- `sinh x` is `x` up to `x^3/5`. -/
theorem sinh_near {X : ℝ} (small : |X| ≤ 1) : |Real.sinh X - X| ≤ |X|^3*(1/5) := by
  have b1 : |Real.exp X - (1 + X + X^2/2 + X^3/6 + X^4/24)| ≤ |X|^5*(1/100) := by
    refine le_trans (le_of_eq (congrArg abs ?_)) ((Real.exp_bound small (show 0 < 5 by norm_num)).trans (le_of_eq ?_))
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
    · rw [show Nat.factorial 5 = 120 from rfl]; norm_num
  have b2 : |Real.exp (-X) - (1 - X + X^2/2 - X^3/6 + X^4/24)| ≤ |X|^5*(1/100) := by
    have b := Real.exp_bound (x := -X) (by rwa [abs_neg]) (show 0 < 5 by norm_num)
    rw [abs_neg] at b
    refine le_trans (le_of_eq (congrArg abs ?_)) (b.trans (le_of_eq ?_))
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
    · rw [show Nat.factorial 5 = 120 from rfl]; norm_num
  have t : |X|^5*(1/100) ≤ |X|^3*(1/100) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg X) small (by norm_num)) (by norm_num)
  have c3 := abs_le.mp (abs_pow X 3).le
  have a1 := abs_le.mp (b1.trans t)
  have a2 := abs_le.mp (b2.trans t)
  rw [Real.sinh_eq, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, c3.1, c3.2, pow_nonneg (abs_nonneg X) 3]

/-- `log ((1+√(1+u))/2)` for a small `u`. -/
theorem half_log {u r : ℝ} (hu : |u| ≤ 1/2^32) (r0 : 0 ≤ r) (hr : r^2 = 1+u) : |log ((1+r)/2) - u/4| ≤ 1/2^62 := by
  have R : 0 < 1 + r := by linarith
  have f : (r-1)*(1+r) = u := by linear_combination hr
  have u2 : |u|^2 ≤ 1/2^64 := by
    calc |u|^2 ≤ (1/2^32)^2 := by gcongr
      _ = _ := by norm_num
  have g : |r-1| ≤ |u| := by
    rw [← f, abs_mul, abs_of_pos R]; exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have sq : |(r-1)*u| ≤ |u|^2 := by rw [abs_mul, pow_two]; gcongr
  have e : (r-1)/2 - u/4 = -((r-1)*u)/(4*(1+r)) := by
    rw [eq_div_iff (by positivity)]; linear_combination (2:ℝ)*f
  have a1 : |(r-1)/2 - u/4| ≤ 1/2^65 := by
    rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 4*(1+r)), div_le_iff₀ (by positivity)]
    norm_num [-abs_nonneg] at *; linarith
  have up := Real.log_le_sub_one_of_pos (show 0 < (1+r)/2 by positivity)
  have dn := Real.one_sub_inv_le_log_of_pos (show 0 < (1+r)/2 by positivity)
  have sq2 : (r-1)^2 ≤ 1/2^64 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) g 2).trans u2
  have inv : 1 - ((1+r)/2)⁻¹ ≥ (r-1)/2 - 1/2^64 := by
    have : 1 - ((1+r)/2)⁻¹ = (r-1)/2 - (r-1)^2/(2*(1+r)) := by
      rw [inv_div, div_eq_mul_inv 2, div_eq_mul_inv ((r-1)^2), mul_inv]
      linear_combination ((1+r)/2 - 2)*mul_inv_cancel₀ R.ne'
    rw [this]
    have : (r-1)^2/(2*(1+r)) ≤ 1/2^64 := by
      rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
    linarith
  have a1 := abs_le.mp a1
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- Words between two bounds. -/
theorem bounds {a : W} {i j : ℕ} {u v : ℝ} (lo : i ≤ a.toNat) (hi : a.toNat ≤ j) (j1 : j < 0x7f800000)
    (hu : (value F.n i : ℝ)/2^149 = u) (hv : (value F.n j : ℝ)/2^149 = v) : finite a ∧ u ≤ real a ∧ real a ≤ v := by
  have m : a.toNat % 2^31 = a.toNat := by omega
  have b := abs_between (x := a) (i := i) (j := j) (by omega) (by omega)
  rw [← (Sqrt1pm1.real_code a).1 (by omega), hu, hv] at b
  exact ⟨by unfold finite; rw [F_sign, F_inf]; omega, b⟩

/-! The polynomial of small inputs. The first lemmas also serve `atanhf`. -/

open Asin (ev ev_add ev_smul ev_mul addL mulL posCell posCell_sound weights odd_deriv)

theorem poly_ev (l : List ℤ) (x : ℝ) : Log.poly l x = ev l x/2^100 := by
  induction l with
  | nil => simp [Log.poly, ev]
  | cons c l ih => rw [Log.poly, ev, ih]; ring

/-- An odd polynomial with a derivative close to that of `f` is close to `f`. -/
theorem odd_close {f f' : ℝ → ℝ} {l : List ℤ} {r a b : ℝ} {n : ℕ} (r0 : 0 ≤ r) (f0 : f 0 = 0)
    (hf : ∀ y ∈ Set.Icc 0 r, HasDerivAt f (f' y) y)
    (near : ∀ y ∈ Set.Icc 0 r, |ev (weights 0 l) (y^2)/2^100 - f' y| ≤ y^2*(a + b*(y^2)^n))
    {x : ℝ} (hx : x ∈ Set.Icc 0 r) :
    |x*ev l (x^2)/2^100 - f x| ≤ a*x^3/3 + b*x^(2*n+3)/(2*n+3) := by
  have key (s : ℝ) (hs : s = 1 ∨ s = -1) :
      0 ≤ s*(x^(2*0+1)*ev l (x^2)/2^100 - f x) + (x^3*(a/3) + x^(2*n+3)*(b/(2*n+3))) := by
    let g : ℝ → ℝ := fun x => s*(x^(2*0+1)*ev l (x^2)/2^100 - f x) + (x^3*(a/3) + x^(2*n+3)*(b/(2*n+3)))
    let g' : ℝ → ℝ := fun x => s*(x^(2*0)*ev (weights 0 l) (x^2)/2^100 - f' x) +
      ((3:ℕ)*x^(3-1)*(a/3) + ((2*n+3 : ℕ) : ℝ)*x^(2*n+3-1)*(b/(2*n+3)))
    have der : ∀ y ∈ Set.Icc 0 r, HasDerivAt g (g' y) y := fun y hy =>
      ((((odd_deriv 0 l y).div_const _).sub (hf y hy)).const_mul s).add
        (((hasDerivAt_pow 3 y).mul_const _).add ((hasDerivAt_pow (2*n+3) y).mul_const _))
    have mono : MonotoneOn g (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => (der y hy).continuousAt.continuousWithinAt)
        (fun y hy => (der y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have hy := interior_subset hy
      rw [(der y hy).deriv]
      have n1 := abs_le.mp (near y hy)
      change 0 ≤ s*(y^(2*0)*ev (weights 0 l) (y^2)/2^100 - f' y) + _
      have e : ((3:ℕ):ℝ)*y^(3-1)*(a/3) + ((2*n+3 : ℕ) : ℝ)*y^(2*n+3-1)*(b/(2*n+3)) = y^2*(a + b*(y^2)^n) := by
        rw [show 3-1 = 2 from rfl, show 2*n+3-1 = 2 + 2*n by omega, pow_add y 2, pow_mul]
        push_cast
        have k : (2*(n:ℝ)+3)*(b/(2*n+3)) = b := by
          rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*n+3 ≠ 0)]
        linear_combination (y^2*(y^2)^n)*k
      rw [e, mul_zero, pow_zero, one_mul]
      rcases hs with rfl | rfl <;> linarith [n1.1, n1.2]
    have := mono (Set.left_mem_Icc.mpr r0) hx hx.1
    have z : g 0 = 0 := by simp [g, f0]
    rw [z] at this
    exact this
  have k1 := key 1 (.inl rfl)
  have k2 := key (-1) (.inr rfl)
  rw [show x^(2*0+1)*ev l (x^2)/2^100 = x*ev l (x^2)/2^100 by ring] at k1 k2
  rw [show a*x^3/3 + b*x^(2*n+3)/(2*n+3) = x^3*(a/3) + x^(2*n+3)*(b/(2*n+3)) by ring, abs_le]
  constructor <;> linarith

/-- The coefficients of `x*(1 + x^2*P(x^2))` in units of `2^-100`. -/
def odd : List ℤ := 2^100 :: polyCoeffs
def slope : List ℤ := weights 0 odd

/-- `(slope^2*(1+z) - 1)/z` in units of `2^-200`. -/
def defect : List ℤ := (mulL (mulL slope slope) [1, 1]).tail

/-- 100 times the bound of the derivative, in units of `2^-200`. -/
def allowance : List ℤ := [300*2^200/(8*2^48), 0, 0, 0, 0, 1800*2^200/2^33]

theorem slope_ok : posCell (addL [-(13*2^96)] slope) 3 1 1 = true := by decide +kernel
theorem defect_ok : mulL (mulL slope slope) [1, 1] = 2^200 :: defect := by decide +kernel
theorem defect_small : ((List.range 16).all fun j =>
    posCell (addL allowance (defect.map (56*·))) 10 8 (16*j+8) &&
    posCell (addL allowance (defect.map (-56*·))) 10 8 (16*j+8)) = true := by decide +kernel

/-- The polynomial itself lies between -3/8 and -1/8. -/
theorem size_low : posCell (addL [-2^97] (polyCoeffs.map (-1*·))) 3 1 1 = true := by decide +kernel
theorem size_high : posCell (addL [3*2^97] (polyCoeffs.map (1*·))) 3 1 1 = true := by decide +kernel

/-- A number of a range lies in one of its cells. -/
theorem cell_of {n q : ℕ} (n0 : 0 < n) {z : ℝ} (z0 : 0 ≤ z) (z1 : 2^q*z ≤ 16*n) :
    ∃ j < n, |2^q*z - ((16*j+8 : ℕ) : ℝ)| ≤ ((8:ℕ) : ℝ) := by
  refine ⟨min (n-1) ⌊2^q*z/16⌋₊, by omega, ?_⟩
  have p : 0 ≤ 2^q*z/16 := by positivity
  have f1 := Nat.floor_le p
  have f2 := Nat.lt_floor_add_one (2^q*z/16)
  generalize ⌊2^q*z/16⌋₊ = f at *
  rcases Nat.le_total f (n-1) with h | h
  · rw [Nat.min_eq_right h]; push_cast; rw [abs_le]; constructor <;> linarith
  · rw [Nat.min_eq_left h]
    push_cast
    rw [abs_le]
    have h : ((n-1 : ℕ) : ℝ) ≤ f := by exact_mod_cast h
    have e : ((n-1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub n0]; simp
    rw [e] at h ⊢
    constructor <;> linarith

theorem slope_near {z w : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/4) (w0 : 0 < w) (hw : w^2*(1+z) = 1) :
    |ev slope z/2^100 - w| ≤ z*(3/8/2^48 + 18/2^33*z^5) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3/8/2^48 + 18/2^33*z^5 := ⟨_, rfl⟩
  obtain ⟨j, hj, near⟩ := cell_of (n := 16) (q := 10) (by decide) z0 (by push_cast; norm_num at *; linarith)
  have c := List.all_eq_true.mp defect_small j (List.mem_range.mpr hj)
  rw [Bool.and_eq_true] at c
  have c1 := posCell_sound c.1 near
  have c2 := posCell_sound c.2 near
  rw [ev_add, ev_smul] at c1 c2
  have al : ev allowance z = 100*2^200*A := by
    rw [hA]; simp only [allowance, ev]; push_cast; ring
  rw [al] at c1 c2
  push_cast at c1 c2
  have d := congrArg (ev · z) defect_ok
  simp only [ev_mul, ev] at d
  push_cast at d
  have low := posCell_sound slope_ok (z := z) (by
    rw [abs_le]; push_cast; constructor <;> norm_num at * <;> linarith)
  rw [ev_add] at low
  simp only [ev] at low
  push_cast at low
  obtain ⟨S, hS⟩ : ∃ S, S = ev slope z/2^100 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ev defect z/2^200 := ⟨_, rfl⟩
  have d' : S^2*(1+z) = 1 + z*E := by
    rw [hS, hE]; linear_combination d/2^200
  have S1 : 13/16 ≤ S := by
    rw [hS, le_div_iff₀ (by positivity)]; norm_num at *; linarith
  rw [← hS, ← hA]
  have E1 : 56/100*|E| ≤ A := by
    have : 56*|ev defect z| ≤ 100*2^200*A := by
      rw [show 56*|ev defect z| = |56*ev defect z| by rw [abs_mul]; norm_num, abs_le]
      constructor <;> linarith
    rw [hE, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^200), mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  clear c1 c2 al d hS hE hA near c low
  have w1 : w ≤ 1 := by
    by_contra n
    have := mul_lt_mul'' (not_le.mp n) (not_le.mp n) (by norm_num) (by norm_num)
    have := mul_nonneg (sq_nonneg w) z0
    nlinarith
  have w4 : w^2 ≤ 56/100*(S+w) := by nlinarith
  have key : (S-w)*(S+w) = z*E*w^2 := by linear_combination w^2*d' - S^2*hw
  have key' : |S-w| * (S+w) = z*|E| * w^2 := by
    have := congrArg abs key
    rwa [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < S+w), abs_of_nonneg z0,
      abs_of_nonneg (sq_nonneg w)] at this
  refine le_of_mul_le_mul_right ?_ (show 0 < S+w by linarith)
  calc |S-w| * (S+w) = z*|E| * w^2 := key'
    _ ≤ z*|E| * (56/100*(S+w)) := mul_le_mul_of_nonneg_left w4 (by positivity)
    _ = z*(56/100*|E|)*(S+w) := by ring
    _ ≤ z*A*(S+w) := by gcongr

/-- **The polynomial is close to the inverse hyperbolic sine.** -/
theorem arsinh_poly {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/2) :
    |x + x^3*Log.poly polyCoeffs (x^2) - Real.arsinh x| ≤ x^3/8/2^48 + 18/13*x^13/2^33 := by
  have h := odd_close (f := Real.arsinh) (f' := fun y => (√(1+y^2))⁻¹) (l := odd) (r := 1/2) (a := 3/8/2^48)
    (b := 18/2^33) (n := 5) (by norm_num) Real.arsinh_zero (fun y _ => Real.hasDerivAt_arsinh y) (fun y hy => ?_)
    ⟨x0, x1⟩
  · rw [show x*ev odd (x^2)/2^100 = x + x^3*Log.poly polyCoeffs (x^2) by
      rw [poly_ev, odd, ev]; push_cast; ring] at h
    refine h.trans (le_of_eq ?_)
    push_cast; ring
  · have p : 0 < 1 + y^2 := by positivity
    exact slope_near (sq_nonneg y) (by nlinarith [hy.1, hy.2]) (inv_pos.mpr (Real.sqrt_pos.mpr p))
      (by rw [inv_pow, Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne'])

/-- `a + c*p` on pairs, where `c` is the cube of `a`. -/
theorem cubic_real {a : W} {c p : DF} {P F : ℝ} (fa : finite a) (lo : 1/2^14 ≤ real a) (hi : real a ≤ 1/2)
    (oc : Ok c) (hc : |dv c - real a^3| ≤ 201/100/2^48*real a^3) (op : Ok p) (hp : |dv p - P| ≤ F/2^48)
    (p0 : 1/10 ≤ |P|) (p1 : |P| ≤ 2/5) (F0 : 0 ≤ F) (F1 : F ≤ 2^8) :
    Ok (asif_df_add ⟨a, 0#32⟩ (asif_df_mul c p)) ∧ |dv (asif_df_add ⟨a, 0#32⟩ (asif_df_mul c p)) -
      (real a + real a^3*P)| ≤ (201/100*real a + (5 + 101/100*F)*real a^3)/2^48 := by
  obtain ⟨s, hs⟩ : ∃ s, s = real a := ⟨_, rfl⟩
  rw [← hs] at lo hi hc ⊢
  have S0 : 0 < s := lt_of_lt_of_le (by positivity) lo
  obtain ⟨C, hC⟩ : ∃ C, C = s^3 := ⟨_, rfl⟩
  have C0 : 1/2^42 ≤ C := by
    rw [hC]; exact le_trans (le_of_eq (by norm_num)) (pow_le_pow_left₀ (by positivity) lo 3)
  have C1 : C ≤ 1/4*s := by
    rw [hC, show s^3 = s^2*s by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) S0.le
  rw [← hC] at hc ⊢
  have Cp : 0 < C := lt_of_lt_of_le (by positivity) C0
  have pc := ok_parts oc
  have pp := ok_parts op
  have hc' := abs_le.mp hc
  have Cv : 0 < dv c := by norm_num at *; linarith
  have ch := hi_pos oc Cv
  rw [abs_of_pos Cv, abs_of_pos ch] at pc
  have pa := abs_near hp
  have pb := abs_near (x := P) (y := dv p) (d := F/2^48) (by rwa [abs_sub_comm])
  -- The product.
  have ch1 : real c.hi ≤ (1+1/2^22)*C := by norm_num at *; linarith
  have ch0 : (1-1/2^22)*C ≤ real c.hi := by norm_num at *; linarith
  have ph1 : |real p.hi| ≤ 401/1000 := by norm_num [-abs_nonneg] at *; linarith
  have ph0 : 99/1000 ≤ |real p.hi| := by norm_num [-abs_nonneg] at *; linarith
  have pv : |dv p| ≤ 401/1000 := by norm_num [-abs_nonneg] at *; linarith
  have cp1 : |real c.hi * real p.hi| ≤ 402/1000*C := by
    rw [abs_mul, abs_of_pos ch]
    calc _ ≤ (1+1/2^22)*C*(401/1000) := mul_le_mul ch1 ph1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by norm_num; linarith
  have cp2 : 1/2^60 ≤ |real c.hi * real p.hi| := by
    rw [abs_mul, abs_of_pos ch]
    calc (1:ℝ)/2^60 ≤ (1-1/2^22)*C*(99/1000) := by norm_num at *; linarith
      _ ≤ _ := mul_le_mul ch0 ph0 (by norm_num) ch.le
  obtain ⟨om, em⟩ := df_mul_real oc.hi oc.lo op.hi op.lo
    (oc.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (op.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (cp1.trans (by norm_num at *; linarith)) cp2
  generalize asif_df_mul c p = m at *
  have e1 : |dv c*dv p - C*P| ≤ (807/1000*C + C*F)/2^48 := by
    have a := abs_add_le ((dv c - C)*dv p) (C*(dv p - P))
    rw [show (dv c - C)*dv p + C*(dv p - P) = dv c*dv p - C*P by ring, abs_mul, abs_mul, abs_of_pos Cp] at a
    have b1 : |dv c - C| * |dv p| ≤ 201/100/2^48*C*(401/1000) :=
      mul_le_mul hc pv (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul_of_nonneg_left hp Cp.le
    rw [← mul_div_assoc] at b2
    norm_num [-abs_nonneg] at *; linarith
  have CF0 : 0 ≤ C*F := by positivity
  have CF : C*F ≤ C*2^8 := mul_le_mul_of_nonneg_left F1 Cp.le
  have e2 := abs_add_le (dv m - dv c*dv p) (dv c*dv p - C*P)
  rw [sub_add_sub_cancel] at e2
  have e3 : |dv m - C*P| ≤ (322/100*C + C*F)/2^48 := by norm_num [-abs_nonneg] at *; linarith
  have CP : |C*P| ≤ 2/5*C := by
    rw [abs_mul, abs_of_pos Cp, mul_comm]; exact mul_le_mul_of_nonneg_right p1 Cp.le
  have M0 := abs_near e3
  have pm := ok_parts om
  have M1 : |real m.hi| ≤ 401/1000*C := by norm_num [-abs_nonneg] at *; linarith
  have M2 := abs_le.mp M1
  -- The sum.
  have small : |real (⟨a, 0#32⟩ : DF).lo| + |real m.lo| ≤ 1/2^24*(401/1000*C) := by
    dsimp only
    rw [zero_word.2, abs_zero, zero_add]
    exact om.small.trans (mul_le_mul_of_nonneg_left M1 (by positivity))
  have H0 : 0 < real (⟨a, 0#32⟩ : DF).hi + real m.hi := by dsimp only; rw [← hs]; linarith
  obtain ⟨oa, ea⟩ := Asin.df_add_real (r := ⟨a, 0#32⟩) (s := m) fa zero_word.1 om.hi om.lo small
    (by rw [abs_of_pos H0]; dsimp only; rw [← hs]; norm_num at *; linarith)
    (by dsimp only; rw [← hs, abs_of_pos S0]; norm_num [-abs_nonneg] at *; linarith)
  rw [abs_of_pos H0, (word_pair fa).2, ← hs] at ea
  refine ⟨oa, ?_⟩
  generalize asif_df_add ⟨a, 0#32⟩ m = R at *
  have t1 := abs_add_le (dv R - (s + dv m)) (dv m - C*P)
  rw [show dv R - (s + dv m) + (dv m - C*P) = dv R - (s + C*P) by ring] at t1
  clear pc pp hc hc' pa pb ph1 ph0 pv cp1 cp2 em e1 e2 hp M0 CP pm small
  norm_num [-abs_nonneg] at *; linarith

/-- The square of a word, for the polynomials. -/
theorem square_real {a : W} (fa : finite a) (lo : 1/2^14 ≤ real a) (hi : real a ≤ 1/2) :
    let t := asif_df_2prod a a
    Ok t ∧ dv t = real a^2 ∧ 0 < real t.hi ∧ real t.hi ≤ (1+1/2^23)*real a^2 ∧
      |real t.lo| ≤ 1/2^24*real t.hi ∧ Ok (asif_df_mul_f t a) ∧
      |dv (asif_df_mul_f t a) - real a^3| ≤ 201/100/2^48*real a^3 := by
  intro t
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have sq0 := mul_le_mul lo lo (by positivity) A0.le
  have sq1 := mul_le_mul hi hi A0.le (by norm_num)
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [abs_of_pos (by positivity)]; norm_num at *; linarith)
  obtain ⟨o2, e2⟩ := prod_ok fa fa f2 (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  obtain ⟨o3, e3⟩ := Asin.mulf_rel o2 fa (by rw [e2]; norm_num at *; linarith)
    (by rw [e2]; norm_num at *; linarith) (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have h2 := hi_pos o2 (by rw [e2]; positivity)
  have pr := ok_parts o2
  rw [abs_of_pos h2, abs_of_pos (by rw [e2]; positivity : 0 < dv (asif_df_2prod a a)), e2,
    show real a*real a = real a^2 by ring] at pr
  have sm := o2.small
  rw [abs_of_pos h2] at sm
  rw [e2, show real a*real a*real a = real a^3 by ring] at e3
  exact ⟨o2, by rw [e2]; ring, h2, pr.1, sm, o3, e3⟩

/-! What the pair polynomials of `asinhf`, `acoshf` and `atanhf` share. -/

theorem inside_span {lo top : ℕ} {t : DF} (o : Ok t) (le : lo ≤ top) (div : 2^23 ∣ top)
    (h0 : (lo:ℝ)/2^159 ≤ real t.hi) (h1 : real t.hi ≤ (top:ℝ)/2^159) : LogTools.Inside [t.hi, t.lo] (span lo top) := by
  obtain ⟨m, rfl⟩ := div
  have p0 : 0 ≤ real t.hi := le_trans (by positivity) h0
  have l := o.small
  rw [abs_of_nonneg p0] at l
  have l := abs_le.mp l
  have go {w : W} {c : ℤ} {r : ℕ} (h : |real w*2^160 - (c:ℝ)| ≤ (r:ℝ)) :
      Within (Real32.rv w*AsIf.Model.unit - (c : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv] at h
    have h' : |Real32.rv w*2^160 - (c:ℚ)| ≤ (r:ℚ) := by exact_mod_cast h
    exact abs_le.mp h'
  rw [div_le_iff₀ (by positivity)] at h0
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  refine ⟨⟨o.hi, go ?_⟩, ⟨o.lo, go ?_⟩, trivial⟩
  · rw [Nat.cast_sub le, abs_le]; push_cast; constructor <;> linarith
  · rw [Nat.mul_div_cancel_left m (by positivity), Int.cast_zero, _root_.sub_zero, abs_le]; constructor <;> linarith

/-- The pair `p` that a polynomial module computes from `t` in a range. -/
theorem poly_pair {p t : DF} {cs : List ℤ} {L T G : ℕ} (near : LogTools.Inside [t.hi, t.lo] (span L T) →
      ∃ S c : W, p = asif_df_fast2sum S c ∧ finite S ∧ finite c ∧ Within (Real32.rv c*AsIf.Model.unit) (2^137 : ℕ) ∧
        Within (Real32.rv S*AsIf.Model.unit) (2^160 : ℕ) ∧ Within ((Real32.rv p.hi + Real32.rv p.lo -
          LogTools.series cs (Real32.rv t.hi + Real32.rv t.lo))*AsIf.Model.unit) (G*2^108 : ℕ))
    (o : Ok t) (le : L ≤ T) (div : 2^23 ∣ T) (h0 : (L:ℝ)/2^159 ≤ real t.hi) (h1 : real t.hi ≤ (T:ℝ)/2^159)
    (big : 1/10 ≤ |Log.poly cs (dv t)|) (G1 : G ≤ 2^13) : Ok p ∧ |dv p - Log.poly cs (dv t)| ≤ G/2^52 := by
  obtain ⟨S, c, eq, fS, fc, cz, Sz, near⟩ := near (inside_span o le div h0 h1)
  have U : (0:ℝ) < 2^160 := by positivity
  have cz := within_real cz
  have Sz := within_real Sz
  have near := within_real near
  rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at cz Sz
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, Logf.ln_series, Rat.cast_add,
    ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv] at near
  change |dv p - Log.poly cs (dv t)| * _ ≤ _ at near
  push_cast at cz Sz near
  have near : |dv p - Log.poly cs (dv t)| ≤ G/2^52 := by rw [le_div_iff₀ (by positivity)]; linarith
  have g : (G:ℝ) ≤ 2^13 := by exact_mod_cast G1
  have g : (G:ℝ)/2^52 ≤ 1/2^39 := by rw [div_le_iff₀ (by positivity)]; linarith
  have back := abs_near (x := Log.poly cs (dv t)) (y := dv p) (d := G/2^52) (by rwa [abs_sub_comm])
  refine ⟨?_, near⟩
  rw [eq] at back ⊢
  exact fast_ok fS fc (by norm_num [-abs_nonneg] at cz ⊢; linarith) (by norm_num [-abs_nonneg] at Sz ⊢; linarith)
    (by norm_num [-abs_nonneg] at big back g ⊢; linarith)

/-- **The polynomial up to 1/2**, on pairs. -/
theorem poly_real {a : W} (fa : finite a) (lo : 1/2^14 ≤ real a) (hi : real a ≤ 1/2) :
    Ok (AsIf.Asinh.poly (asif_df_2prod a a)) ∧
      |dv (AsIf.Asinh.poly (asif_df_2prod a a)) - Log.poly polyCoeffs (real a^2)| ≤ 198/2^48 ∧
      (real a ≤ 13/50 → |dv (AsIf.Asinh.poly (asif_df_2prod a a)) - Log.poly polyCoeffs (real a^2)| ≤ 1/2^48) ∧
      1/10 ≤ |Log.poly polyCoeffs (real a^2)| ∧ |Log.poly polyCoeffs (real a^2)| ≤ 2/5 := by
  obtain ⟨o, e, h0, h1, l, -⟩ := square_real fa lo hi
  generalize asif_df_2prod a a = t at *
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have z1 : real a^2 ≤ 1/4 := by nlinarith
  have z0 : 1/2^28 ≤ real a^2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) lo 2)
  -- The size of the polynomial.
  have size : 1/10 ≤ |Log.poly polyCoeffs (real a^2)| ∧ |Log.poly polyCoeffs (real a^2)| ≤ 2/5 := by
    obtain ⟨P, hP⟩ : ∃ P, P = Log.poly polyCoeffs (real a^2) := ⟨_, rfl⟩
    have c1 := posCell_sound size_low (z := real a^2) (by
      rw [abs_le]; push_cast; constructor <;> norm_num at * <;> linarith [sq_nonneg (real a)])
    have c2 := posCell_sound size_high (z := real a^2) (by
      rw [abs_le]; push_cast; constructor <;> norm_num at * <;> linarith [sq_nonneg (real a)])
    rw [ev_add, ev_smul] at c1 c2
    have size : 1/10 ≤ -P ∧ -P ≤ 2/5 := by
      rw [hP, poly_ev]
      simp only [ev] at c1 c2
      push_cast at c1 c2
      constructor
      · rw [← neg_div, le_div_iff₀ (by positivity)]; norm_num at *; linarith
      · rw [← neg_div, div_le_iff₀ (by positivity)]; norm_num at *; linarith
    rw [← hP, abs_of_neg (by linarith [size.1])]
    exact size
  -- The range of the square.
  have l' := abs_le.mp l
  have D : real t.hi + real t.lo = real a^2 := e
  have h2 : 1/2^29 ≤ real t.hi := by linarith
  have big := size.1
  rw [← e] at big ⊢
  by_cases s : real t.hi ≤ 9/128
  · have near : Ok (AsIf.Asinh.poly t) ∧ |dv (AsIf.Asinh.poly t) - Log.poly polyCoeffs (dv t)| ≤ (16:ℕ)/2^52 := by
      by_cases s' : real t.hi ≤ 1/2^13
      · exact poly_pair (L := 2^130) (T := 2^146) (G := 16) (AsIf.Asinh.poly_near (by decide +kernel)) o (by norm_num) (by norm_num)
          (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big (by norm_num)
      · exact poly_pair (L := 2^146) (T := 9*2^152) (G := 16) (AsIf.Asinh.poly_near (by decide +kernel)) o (by norm_num) (by norm_num)
          (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big (by norm_num)
    have near' : |dv (AsIf.Asinh.poly t) - Log.poly polyCoeffs (dv t)| ≤ 1/2^48 := near.2.trans (by norm_num)
    exact ⟨near.1, near'.trans (by norm_num), fun _ => near', big, by rw [e]; exact size.2⟩
  · obtain ⟨ok, near⟩ := poly_pair (L := 2^152) (T := 2^157 + 2^135) (G := 198*2^4) (AsIf.Asinh.poly_near (by decide +kernel)) o
      (by norm_num) (by norm_num) (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big
      (by norm_num)
    refine ⟨ok, near.trans (by push_cast; norm_num), fun h => absurd ?_ s, big, by rw [e]; exact size.2⟩
    have : real a^2 ≤ (13/50)^2 := by gcongr
    norm_num at *; linarith

/-- **The branch up to 1/2.** -/
theorem low_real {a : W} (fa : finite a) (lo : 1/2^13 ≤ real a) (hi : real a ≤ 1/2) : Ok (low a) ∧
    |dv (low a) - Real.arsinh (real a)| ≤ (201/100*real a + 20511/100*real a^3)/2^48 + 18/13*real a^13/2^33 ∧
    (real a ≤ 13/50 →
      |dv (low a) - Real.arsinh (real a)| ≤ (201/100*real a + 615/100*real a^3)/2^48 + 18/13*real a^13/2^33) := by
  have lo : 1/2^14 ≤ real a := le_trans (by norm_num) lo
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  obtain ⟨-, -, -, -, -, oc, ec⟩ := square_real fa lo hi
  obtain ⟨op, ep, ep', p0, p1⟩ := poly_real fa lo hi
  have ap := arsinh_poly A0.le hi
  have x3 : 0 ≤ real a^3 := by positivity
  have go {F : ℝ} (h : |dv (AsIf.Asinh.poly (asif_df_2prod a a)) - Log.poly polyCoeffs (real a^2)| ≤ F/2^48) (F0 : 0 ≤ F)
      (F1 : F ≤ 2^8) : Ok (low a) ∧ |dv (low a) - Real.arsinh (real a)| ≤
        (201/100*real a + (5 + 101/100*F)*real a^3)/2^48 +
          |real a + real a^3*Log.poly polyCoeffs (real a^2) - Real.arsinh (real a)| := by
    obtain ⟨o, e⟩ := cubic_real fa lo hi oc ec op h p0 p1 F0 F1
    refine ⟨o, ?_⟩
    change |dv (asif_df_add ⟨a, 0#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a) (AsIf.Asinh.poly (asif_df_2prod a a)))) - _| ≤ _
    have t := abs_add_le (dv (asif_df_add ⟨a, 0#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a)
      (AsIf.Asinh.poly (asif_df_2prod a a)))) - (real a + real a^3*Log.poly polyCoeffs (real a^2)))
      (real a + real a^3*Log.poly polyCoeffs (real a^2) - Real.arsinh (real a))
    rw [sub_add_sub_cancel] at t
    exact t.trans (add_le_add e le_rfl)
  obtain ⟨o, e⟩ := go ep (by norm_num) (by norm_num)
  refine ⟨o, e.trans ((add_le_add le_rfl ap).trans ?_), fun h => ?_⟩
  · norm_num at *; linarith
  · refine (go (ep' h) (by norm_num) (by norm_num)).2.trans ((add_le_add le_rfl ap).trans ?_)
    norm_num at *; linarith

/-! The tolerances. -/

/-- The checks on a patch allow the error of the polynomial branch. -/
theorem patch_tol {p : Part} (tol : tolerant p = true) (patch : ∃ r, p.sweep = .inl r) (sign : p.σ = -1)
    (h35 : p.h ≤ 35) {t θ : ℝ} (θ0 : 1/2^13 ≤ θ) (θ1 : θ ≤ 1/4) (near : |t - θ| < 27/10*θ/2^48)
    (hi : t*2^p.g < p.hi) :
    2^p.h*spread (-1) p t (27/10*θ/2^48) ≤ 2^p.w/4 ∧ Room p t (spread (-1) p t (27/10*θ/2^48)) := by
  obtain ⟨r, hp⟩ := patch
  have G0 : (0:ℝ) < 2^p.g := by positivity
  have W0 : (1:ℝ) ≤ 2^p.w := one_le_pow₀ (by norm_num)
  have H0 : (0:ℝ) < 2^p.h := by positivity
  have H1 : (2:ℝ)^p.h ≤ 2^35 := pow_le_pow_right₀ (by norm_num) h35
  have θp : 0 < θ := lt_of_lt_of_le (by positivity) θ0
  have n := abs_lt.mp near
  have t0 : 0 < t := by norm_num at *; linarith
  have t1 : t ≤ 1/4 + 1/2^40 := by norm_num at *; linarith
  have θt : θ ≤ t*(1+1/2^40) := by norm_num at *; linarith
  have g : p.g = r.g := by unfold Part.g; rw [hp]
  have rhi : p.hi = r.hi := by unfold Part.hi; rw [hp]
  unfold tolerant at tol
  rw [hp] at tol
  simp only [Bool.and_eq_true, decide_eq_true_eq] at tol
  obtain ⟨⟨⟨rate, d1⟩, top⟩, -⟩ := tol
  have cosh : Real.exp t + Real.exp (-t) ≤ 207/100 := by
    have T1 : |t| ≤ 1 := by rw [abs_of_pos t0]; norm_num at t1; linarith
    have b1 : |Real.exp t - (1 + t + t^2/2 + t^3/6)| ≤ t^4*(5/96) := by
      have b := Real.exp_bound (x := t) T1 (show 0 < 4 by norm_num)
      rw [abs_of_pos t0] at b
      refine le_trans (le_of_eq (congrArg abs ?_)) (b.trans (le_of_eq ?_))
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
      · rw [show Nat.factorial 4 = 24 from rfl]; norm_num
    have b2 : |Real.exp (-t) - (1 - t + t^2/2 - t^3/6)| ≤ t^4*(5/96) := by
      have b := Real.exp_bound (x := -t) (by rwa [abs_neg]) (show 0 < 4 by norm_num)
      rw [abs_neg, abs_of_pos t0] at b
      refine le_trans (le_of_eq (congrArg abs ?_)) (b.trans (le_of_eq ?_))
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
      · rw [show Nat.factorial 4 = 24 from rfl]; norm_num
    have t1' : t ≤ 2501/10000 := by norm_num at t1; linarith
    have t2 : t^2 ≤ 251/4000 := by nlinarith
    have t4 : t^4 ≤ 4/1000 := by
      rw [show t^4 = t^2*t^2 by ring]; nlinarith [sq_nonneg t]
    have b1 := abs_le.mp b1
    have b2 := abs_le.mp b2
    linarith [b1.2, b2.2]
  have e : spread (-1) p t (27/10*θ/2^48) = (Real.exp t + Real.exp (-t))*((1+1/2^16)*(27/10*θ/2^48)) := by
    unfold spread; rw [ite_eq_left sign, add_zero]
  have bound : spread (-1) p t (27/10*θ/2^48) ≤ 2236/100*t/2^50 := by
    rw [e]
    calc _ ≤ 207/100*((1+1/2^16)*(27/10*θ/2^48)) := mul_le_mul_of_nonneg_right cosh (by positivity)
      _ ≤ _ := by norm_num at *; linarith
  constructor
  · calc _ ≤ 2^35*(2236/100*t/2^50) := mul_le_mul H1 bound (by rw [e]; positivity) (by positivity)
      _ ≤ 1/4 := by norm_num at t1 ⊢; linarith
      _ ≤ _ := by linarith
  · unfold Room
    rw [hp]
    dsimp only
    have h : t*2^r.g ≤ 2^25 := by
      rw [g, rhi] at hi
      have : (r.hi:ℝ) ≤ 2^25 := by exact_mod_cast top
      linarith
    have k : t/2 ≤ 2^24/2^r.g := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [rate, d1, pow_one]
    have cube : t^3 ≤ 1/8*t := by
      rw [show t^3 = t^2*t by ring]; exact mul_le_mul_of_nonneg_right (by nlinarith) t0.le
    have k48 : (48:ℝ)*(t/2)/2^50 ≤ ((48:ℕ):ℝ)*(2^24/2^r.g)/2^50 := by push_cast; gcongr
    refine lt_of_lt_of_le ?_ k48
    norm_num at *; linarith

/-! The inverse hyperbolic sine. -/

theorem self_near {X : ℝ} (x0 : 0 ≤ X) (x1 : X ≤ 1) : Real.arsinh X ≤ X ∧ X ≤ Real.arsinh X + Real.arsinh X^3/5 := by
  have y0 := Real.arsinh_nonneg_iff.mpr x0
  have le := Real.self_le_sinh_iff.mpr y0
  rw [Real.sinh_arsinh] at le
  have s := sinh_near (X := Real.arsinh X) (by rw [abs_of_nonneg y0]; linarith)
  rw [Real.sinh_arsinh, abs_of_nonneg y0] at s
  exact ⟨le, by linarith [(abs_le.mp s).2]⟩

/-- The asymptote of the inverse hyperbolic sine. -/
theorem arsinh_large {X : ℝ} (h : 2^16 ≤ X) : |Real.arsinh X - (log (2*X) + 1/(4*X^2))| ≤ 1/2^62 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) h
  have X2 : (2:ℝ)^32 ≤ X^2 := by
    calc (2:ℝ)^32 = (2^16)^2 := by norm_num
      _ ≤ _ := by gcongr
  have b := half_log (u := 1/X^2) (r := √(1+X^2)/X) (by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by positivity) X2)
    (by positivity) (by
      rw [div_pow, Real.sq_sqrt (by positivity)]; linear_combination mul_inv_cancel₀ (pow_pos X0 2).ne')
  have e : Real.arsinh X = log (2*X) + log ((1 + √(1+X^2)/X)/2) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have c : X*(√(1+X^2)/X) = √(1+X^2) := by rw [mul_div_assoc', mul_div_cancel_left₀ _ X0.ne']
    unfold Real.arsinh; congr 1; linear_combination (-1)*c
  rw [e, show log (2*X) + log ((1 + √(1+X^2)/X)/2) - (log (2*X) + 1/(4*X^2)) =
    log ((1 + √(1+X^2)/X)/2) - 1/X^2/4 by ring]
  exact b

/-- The error before the last rounding. -/
noncomputable def lowE (θ : ℝ) : ℝ := if θ < 1/4 then 27/10*θ/2^48 else logE θ

/-- The sum of the squares. -/
theorem radicand {a : W} (fa : finite a) (lo : 1/2 ≤ real a) (hi : real a ≤ 2^17) :
    Ok (asif_df_add_f (asif_df_2prod a a) 0x3f800000#32) ∧
      |dv (asif_df_add_f (asif_df_2prod a a) 0x3f800000#32) - (real a^2 + 1)| ≤ 24/10/2^48*(real a^2 + 1) := by
  have A0 : 0 < real a := by linarith
  have sq0 : 1/4 ≤ real a^2 := by nlinarith
  have sq1 : real a^2 ≤ 2^34 := by
    calc real a^2 ≤ (2^17)^2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨f2, -⟩ := mul_real fa fa (by
    rw [abs_of_pos (by positivity), ← pow_two]; norm_num at *; linarith)
  obtain ⟨o, e⟩ := prod_ok fa fa f2 (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  rw [← pow_two] at e
  have h := hi_pos o (by rw [e]; positivity)
  have pr := ok_parts o
  rw [abs_of_pos h, e, abs_of_pos (by positivity : 0 < real a^2)] at pr
  have sm := o.small
  obtain ⟨oa, t, -, -, t1, ea⟩ := addf_real o.hi o.lo
    (sm.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) real_one.1
    (by rw [abs_of_pos h, real_one.2, abs_one]; norm_num at *; linarith)
    (by rw [abs_of_pos h, real_one.2, abs_of_pos (by linarith)]; norm_num at *; linarith)
  rw [real_one.2, abs_of_pos (by linarith : 0 < real (asif_df_2prod a a).hi + 1)] at t1
  rw [abs_of_pos h] at sm
  rw [real_one.2, e] at ea
  refine ⟨oa, ea.trans ?_⟩
  norm_num [-abs_nonneg] at *; linarith

/-- **The pair before the last rounding.** -/
theorem core_real {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    Ok (core a) ∧ |dv (core a) - Real.arsinh (real a)| ≤ lowE (Real.arsinh (real a)) - 1/2^88 := by
  by_cases h1 : a.toNat ≤ 0x3f000000
  · obtain ⟨fa, a0, a1⟩ := bounds (u := 1/2^12) (v := 1/2) lo h1 (by decide)
      (by rw [show value F.n 0x39800000 = 2^137 by decide +kernel]; push_cast; norm_num)
      (by rw [show value F.n 0x3f000000 = 2^148 by decide +kernel]; push_cast; norm_num)
    have c : core a = low a := by
      unfold core
      rw [show BitVec.ule a 0x3f000000#32 = true by rw [BitVec.ule_eq_decide_le, decide_eq_true_eq]; exact h1, cond_t]
    rw [c]
    obtain ⟨o, e, e'⟩ := low_real fa (le_trans (by norm_num) a0) a1
    refine ⟨o, ?_⟩
    have A0 : 0 < real a := lt_of_lt_of_le (by positivity) a0
    obtain ⟨s1, s2⟩ := self_near A0.le (by linarith)
    have y0 := Real.arsinh_nonneg_iff.mpr A0.le
    generalize Real.arsinh (real a) = θ at *
    generalize real a = A at *
    have A2 : A^2 ≤ 1/4 := by nlinarith
    unfold lowE
    split
    · next q =>
      have t2 : θ^2 ≤ 1/16 := by nlinarith
      have t3 : θ^3 ≤ 1/16*θ := by
        rw [show θ^3 = θ^2*θ by ring]; exact mul_le_mul_of_nonneg_right t2 y0
      have Aθ : A ≤ 1013/1000*θ := by linarith
      refine (e' (by linarith)).trans ?_
      have A1 : A ≤ 1014/4000 := by linarith
      have A2 : A^2 ≤ 65/1000 := by nlinarith
      have A3 : A^3 ≤ 65/1000*A := by
        rw [show A^3 = A^2*A by ring]; exact mul_le_mul_of_nonneg_right A2 A0.le
      have A13 : A^13 ≤ 1/10^7*A := by
        rw [show A^13 = (A^2)^6*A by ring]
        refine mul_le_mul_of_nonneg_right ?_ A0.le
        calc (A^2)^6 ≤ (65/1000)^6 := by gcongr
          _ ≤ _ := by norm_num
      norm_num at *; linarith
    · next q =>
      refine e.trans ?_
      have A3 : A^3 ≤ 1/8 := by
        calc A^3 ≤ (1/2)^3 := by gcongr
          _ = _ := by norm_num
      have A13 : A^13 ≤ 1/2^13 := by
        calc A^13 ≤ (1/2)^13 := by gcongr
          _ = _ := by norm_num
      unfold logE; norm_num at *; linarith
  have c1 : BitVec.ule a 0x3f000000#32 = false := by
    rw [BitVec.ule_eq_decide_le, decide_eq_false_iff_not]; exact h1
  by_cases h2 : a.toNat < 0x47800000
  · obtain ⟨fa, a0, a1⟩ := bounds (a := a) (u := 1/2) (v := 2^16) (i := 0x3f000000) (j := 0x47800000) (by omega) (by omega) (by decide)
      (by rw [show value F.n 0x3f000000 = 2^148 by decide +kernel]; push_cast; norm_num)
      (by rw [show value F.n 0x47800000 = 2^165 by decide +kernel]; push_cast; norm_num)
    have c : core a = asif_log_df (sum a) 0#32 := by
      unfold core
      rw [c1, cond_f, show BitVec.ult a 0x47800000#32 = true by
        rw [BitVec.ult_eq_decide_lt, decide_eq_true_eq]; exact h2, cond_t]
    rw [c]
    obtain ⟨o, e⟩ := radicand fa a0 (a1.trans (by norm_num))
    have A2 : real a^2 ≤ 2^32 := by
      calc real a^2 ≤ (2^16)^2 := by gcongr
        _ = _ := by norm_num
    obtain ⟨os, es⟩ := root_sum o (by norm_num; linarith [sq_nonneg (real a)]) (by norm_num at *; linarith) e fa (by linarith)
      (a1.trans (by norm_num))
    have q0 : 1118/1000 ≤ √(real a^2 + 1) := Real.le_sqrt_of_sq_le (by nlinarith)
    have q1 : √(real a^2 + 1) ≤ 2^17 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num at *; linarith⟩
    obtain ⟨ol, el⟩ := log_pair os (by linarith) (by norm_num at *; linarith) es
    have θ : Real.arsinh (real a) = log (√(real a^2 + 1) + real a) := by
      unfold Real.arsinh; rw [add_comm (real a), add_comm (1:ℝ)]
    refine ⟨ol, ?_⟩
    change |dv (asif_log_df (sum a) 0#32) - _| ≤ _ at el
    rw [θ]
    refine el.trans (sub_le_sub_right (le_of_eq ?_) _)
    unfold lowE
    rw [ite_eq_right]
    have : 1 - (√(real a^2 + 1) + real a)⁻¹ ≤ log (√(real a^2 + 1) + real a) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have : (√(real a^2 + 1) + real a)⁻¹ ≤ 5/8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    exact not_lt.mpr (by linarith)
  obtain ⟨fa, a0, a1⟩ := bounds (a := a) (u := 2^16) (v := 2^128 - 2^104) (i := 0x47800000) (j := 0x7f7fffff) (by omega) (by omega) (by decide)
    (by rw [show value F.n 0x47800000 = 2^165 by decide +kernel]; push_cast; norm_num)
    (by rw [show value F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have big := arsinh_large a0
  have c : core a = large a := by
    unfold core
    rw [c1, cond_f, show BitVec.ult a 0x47800000#32 = false by
      rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not]; exact h2, cond_f]
  obtain ⟨od, ed, d0, d1⟩ := double_log fa a0
  have pos : 0 ≤ 1/(4*real a^2) := by positivity
  have small : 1/(4*real a^2) ≤ 1/2^34 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (2:ℝ)^34 = 4*(2^16)^2 := by norm_num
      _ ≤ _ := by gcongr
  have b := abs_le.mp big
  have E : lowE (Real.arsinh (real a)) = logE (Real.arsinh (real a)) := by
    unfold lowE; rw [ite_eq_right]
    exact not_lt.mpr (by linarith [b.1, (by norm_num : (1:ℝ)/2^62 ≤ 1)])
  rw [c, E]
  unfold large
  by_cases h3 : a.toNat < 0x4c800000
  · rw [show BitVec.ult a 0x4c800000#32 = true by rw [BitVec.ult_eq_decide_lt, decide_eq_true_eq]; exact h3, cond_t]
    obtain ⟨-, -, a2⟩ := bounds (a := a) (u := 2^16) (v := 2^26) (i := 0x47800000) (j := 0x4c800000) (by omega) (by omega) (by decide)
      (by rw [show value F.n 0x47800000 = 2^165 by decide +kernel]; push_cast; norm_num)
      (by rw [show value F.n 0x4c800000 = 2^175 by decide +kernel]; push_cast; norm_num)
    exact large_real fa a0 (a2.trans (by norm_num)) (s := 1) quarter_word.1 quarter_word.2 abs_one
      (big.trans (by norm_num))
  · rw [show BitVec.ult a 0x4c800000#32 = false by
      rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not]; exact h3, cond_f]
    obtain ⟨-, a2, -⟩ := bounds (a := a) (u := 2^26) (v := 2^128 - 2^104) (i := 0x4c800000) (j := 0x7f7fffff) (by omega) (by omega) (by decide)
      (by rw [show value F.n 0x4c800000 = 2^175 by decide +kernel]; push_cast; norm_num)
      (by rw [show value F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)
    refine ⟨od, ?_⟩
    have small : 1/(4*real a^2) ≤ 1/2^54 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (2:ℝ)^54 = 4*(2^26)^2 := by norm_num
        _ ≤ _ := by gcongr
    have t := abs_add_le (dv (asif_log_df ⟨a, 0#32⟩ 1#32) - log (2*real a)) (log (2*real a) - Real.arsinh (real a))
    rw [sub_add_sub_cancel] at t
    have t2 : |log (2*real a) - Real.arsinh (real a)| ≤ 1/2^53 := by
      have c : (1:ℝ)/2^62 + 1/2^54 ≤ 1/2^53 := by norm_num
      rw [abs_le]; constructor <;> linarith [b.1, b.2]
    refine t.trans ((add_le_add ed t2).trans ?_)
    have t3 := abs_le.mp t2
    unfold logE; norm_num at t3 ⊢; linarith

theorem double_sinh (X : ℝ) :
    Real.exp (Real.arsinh X) + ((-1 : ℤ) : ℝ)*Real.exp (-Real.arsinh X) = 2*X := by
  have := Real.sinh_eq (Real.arsinh X)
  rw [Real.sinh_arsinh] at this
  push_cast; linarith

/-- A tested input. -/
theorem point_real {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) (x0 : 0 ≤ real a)
    (h : good a = true) : Nearest (Real.arsinh (real a)) (as_if_asinhf_cr a) := by
  unfold good at h
  rw [forceWord_eq, fast_eq lo hi] at h
  exact between_real (by decide) h (Real.arsinh_nonneg_iff.mpr x0) (double_sinh _)

/-- **A magnitude from `2^-12` on.** -/
theorem mag_rounds {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    Nearest (Real.arsinh (real a)) (as_if_asinhf_cr a) := by
  obtain ⟨fa, a0, a1⟩ := bounds (u := 1/2^12) (v := 2^128 - 2^104) lo (show a.toNat ≤ 0x7f7fffff by omega) (by decide)
    (by rw [show value F.n 0x39800000 = 2^137 by decide +kernel]; push_cast; norm_num)
    (by rw [show value F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have x0 : val a ≠ 0 := by
    intro z; unfold real at A0; rw [z] at A0; simp at A0
  obtain ⟨o, e⟩ := core_real lo hi
  -- The size of the result.
  have θ0 : 1/2^12 - 1/2^38 ≤ Real.arsinh (real a) := by
    have m := Real.arsinh_le_arsinh.mpr a0
    obtain ⟨s1, s2⟩ := self_near (X := 1/2^12) (by positivity) (by norm_num)
    have y0 := Real.arsinh_nonneg_iff.mpr (show (0:ℝ) ≤ 1/2^12 by positivity)
    generalize Real.arsinh (1/2^12) = y at *
    have c : y^3 ≤ (1/2^12)^3 := pow_le_pow_left₀ y0 s1 3
    clear s1 y0 e
    norm_num at *; linarith
  have θ1 : Real.arsinh (real a) ≤ 129*log 2 := by
    have l : Real.arsinh (real a) ≤ log (2*(2^128)) := by
      unfold Real.arsinh
      refine Real.log_le_log (by positivity) ?_
      have : √(1 + real a^2) ≤ 1 + real a := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      norm_num at *; linarith
    rw [← pow_succ', Real.log_pow, show ((128+1 : ℕ) : ℝ) = 129 by norm_num] at l
    exact l
  have hX := double_sinh (real a)
  have point := point_real lo hi A0.le
  have l1 := Real.log_two_lt_d9
  generalize Real.arsinh (real a) = θ at *
  have θ90 : θ ≤ 90 := by linarith
  have θ13 : 1/2^13 ≤ θ := by norm_num at *; linarith
  have θp : 0 < θ := lt_of_lt_of_le (by positivity) θ13
  obtain ⟨g, g0, g1, s0, s1⟩ := scale_of (n := 13) (by linarith : θ < 128) θ13
  have G0 : (0:ℝ) < 2^g := by positivity
  have E0 : 0 < lowE θ := by unfold lowE logE; split <;> positivity
  have E1 : lowE θ ≤ 1/2^37 ∧ lowE θ*2^g ≤ 1/4 := by
    have small : lowE θ ≤ (48*θ+135)/2^50 := by
      unfold lowE logE; split
      · norm_num at *; linarith
      · exact le_rfl
    refine ⟨by norm_num at *; linarith, ?_⟩
    unfold lowE; split
    · calc _ = 27/10*(θ*2^g)/2^48 := by ring
        _ ≤ _ := by norm_num at *; linarith
    · next q =>
      have : g ≤ 26 := by
        by_contra m
        have : (2:ℝ)^27 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
        have := mul_le_mul (not_lt.mp q) this (by positivity) (by linarith)
        norm_num at *; linarith
      have : (2:ℝ)^g ≤ 2^26 := pow_le_pow_right₀ (by norm_num) this
      refine (mul_le_mul_of_nonneg_left this (show 0 ≤ logE θ by unfold logE; positivity)).trans ?_
      unfold logE; norm_num; linarith
  have fam : ∀ p ∈ AsIf.Asinh.parts, p.σ = -1 ∨ p.σ = 0 := by
    intro p mem
    rcases List.mem_append.mp mem with h | h
    · exact .inl (of_decide_eq_true (List.all_eq_true.mp near_sign p h))
    · exact .inr (of_decide_eq_true (List.all_eq_true.mp far_flat p h))
  have done := walk parts_ok fa x0 (by omega) (cover_ok g (by omega) g0) s0 s1.le E1.2 (fun z zo zn => ?_)
    (fun p mem pg t tn tl th => ⟨_, spread_real (σ := -1) (by decide) (fam p mem) tn.le
      (E1.1.trans (by norm_num)) hX, ?_⟩)
  · rcases done with far | good
    · by_cases hard : a ∈ hardWords
      · exact point (List.all_eq_true.mp entries_ok a hard)
      · rw [ordinary' lo hi hard]
        refine Acos.sum_far o e (by linarith [(by positivity : (0:ℝ) < 1/2^13)]) ?_ (fun i => by
          rw [sub_add_cancel]; exact far i)
        rw [sub_add_cancel]; norm_num at *; linarith
    · exact point good
  · -- The midpoints around the result are in the table.
    have zn := abs_lt.mp zn
    unfold first last
    constructor
    · split
      · next h =>
        rw [h] at zn
        have : (2:ℝ)^25 - 1 < z := by norm_num at *; linarith
        have : (2:ℤ)^25 - 1 < z := by exact_mod_cast this
        omega
      · have : (2:ℝ)^24 - 1 < z := by linarith
        have : (2:ℤ)^24 - 1 < z := by exact_mod_cast this
        omega
    · split
      · next h =>
        rw [h] at zn
        have : (z:ℝ) < 23439865 := by norm_num at *; linarith
        exact_mod_cast this
      · have : (z:ℝ) < 2^25 + 1 := by linarith
        have : z < (2:ℤ)^25 + 1 := by exact_mod_cast this
        omega
  · -- The tolerance.
    have tol := List.all_eq_true.mp tolerant_ok p mem
    have ok := (parts_ok p mem).1
    rw [← pg] at tl th s0 s1
    have tn' := abs_lt.mp tn
    rcases hp : p.sweep with r | r
    · have pg' : p.g = r.g := by unfold Part.g; rw [hp]
      have tol' := tol
      unfold tolerant at tol'
      rw [hp] at tol'
      simp only [Bool.and_eq_true, Nat.ble_eq] at tol'
      have g27 := tol'.2
      have q : θ < 1/4 := by
        by_contra m
        have : (2:ℝ)^27 ≤ 2^p.g := pow_le_pow_right₀ (by norm_num) (by omega)
        have := mul_le_mul (not_lt.mp m) this (by positivity) (by linarith)
        norm_num at *; linarith
      have e : lowE θ = 27/10*θ/2^48 := by unfold lowE; rw [ite_eq_left q]
      rw [e] at tn ⊢
      have mem' : p ∈ nearParts := by
        rcases List.mem_append.mp mem with h | h
        · exact h
        · have l := List.all_eq_true.mp far_loose p h
          unfold Part.loose at l; rw [hp] at l; cases l
      refine patch_tol tol ⟨r, hp⟩ (of_decide_eq_true (List.all_eq_true.mp near_sign p mem')) ?_ θ13 q.le tn th
      unfold Part.ok at ok
      simp only [Bool.and_eq_true, Nat.ble_eq] at ok
      exact ok.1.1.1.1.1.1.2
    · have pg' : p.g = r.g := by unfold Part.g; rw [hp]
      have tol' := tol
      unfold tolerant at tol'
      rw [hp] at tol'
      simp only [Bool.and_eq_true, Nat.ble_eq] at tol'
      obtain ⟨loose, g26⟩ := tol'
      have q : ¬ θ < 1/4 := by
        intro m
        have : (2:ℝ)^p.g ≤ 2^26 := pow_le_pow_right₀ (by norm_num) (by omega)
        have := mul_lt_mul m this (by positivity) (by norm_num)
        norm_num at *; linarith
      have e : lowE θ = logE θ := by unfold lowE; rw [ite_eq_right q]
      rw [e] at tn ⊢
      have E37 := E1.1
      exact loose_tol ok loose (fam p mem) (by norm_num at *; linarith) θp.le θ90 tn th tl

/-- `|x| < 2^-12`: the result is `x`. -/
theorem tiny_rounds {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x39800000) :
    Rounds (Real.arsinh (real x)) x := by
  have b := (abs_between (x := x) (i := 1) (j := 0x39800000) (by omega) h.le)
  rw [show value F.n 0x39800000 = 2^137 by decide +kernel, show value F.n 1 = 1 by decide +kernel] at b
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) b.1
  have x1 : |real x| ≤ 1/2^12 := b.2.trans (by push_cast; norm_num)
  refine rounds_self (by omega) (by omega) ?_
  have key : |Real.arsinh (|real x|) - (|real x|)| ≤ |real x|^3*(1/5) := by
    obtain ⟨s1, s2⟩ := self_near x0.le (x1.trans (by norm_num))
    have y0 := Real.arsinh_nonneg_iff.mpr x0.le
    have c : Real.arsinh |real x|^3 ≤ |real x|^3 := by gcongr
    rw [abs_le]; constructor <;> linarith [pow_pos x0 3]
  have same : |Real.arsinh (real x) - real x| = |Real.arsinh (|real x|) - (|real x|)| := by
    rcases le_total 0 (real x) with s | s
    · rw [abs_of_nonneg s]
    · rw [abs_of_nonpos s, Real.arsinh_neg, ← abs_neg]; congr 1; ring
  rw [same]
  refine lt_of_le_of_lt key ?_
  calc |real x|^3*(1/5) = |real x| * (|real x|^2*(1/5)) := by ring
    _ ≤ |real x| * ((1/2^12)^2*(1/5)) := by gcongr
    _ < |real x| * (1/2^25) := mul_lt_mul_of_pos_left (by norm_num) x0
    _ = _ := by ring

end AsIfReal.Asinh

set_option maxRecDepth 10000

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Asinh

/-- **`as_if_asinhf_cr` is correctly rounded** (to nearest, ties to even) for every finite input. A zero gives
itself, with its sign. -/
theorem asinhf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_asinhf_cr x = x) ∨ Rounds (Real.arsinh (real x)) (as_if_asinhf_cr x) := by
  have f := Exp.fields fx
  by_cases z : x.toNat % 2^31 = 0
  · left; refine ⟨?_, AsIf.Asinh.of_tiny (by omega)⟩
    have c := (val_code x).1
    rw [z, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  by_cases tiny : x.toNat % 2^31 < 0x39800000
  · rw [AsIf.Asinh.of_tiny tiny]; exact tiny_rounds z tiny
  have ra := Hyp.mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  have b := (Hypot1.abs_between (x := x) (i := 0x39800000) (by omega) le_rfl).1
  rw [show value F.n 0x39800000 = 2^137 by decide +kernel] at b
  push_cast at b
  have pos : 0 < |real x| := lt_of_lt_of_le (by positivity) b
  have N := mag_rounds (a := x &&& 0x7fffffff#32) (by omega) (by omega)
  rw [ra] at N
  rw [AsIf.Asinh.magnitude (by omega) (by omega)]
  exact Hyp.signed_rounds Real.arsinh_neg (Real.arsinh_pos_iff.mpr pos) N

/-- The remaining inputs: an infinity gives itself, and a NaN gives a NaN. -/
theorem asinhf_special : as_if_asinhf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_asinhf_cr 0xff800000#32 = 0xff800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_asinhf_cr x).toNat % 2^31 := by
  refine ⟨AsIf.Asinh.of_inf (by decide), AsIf.Asinh.of_inf (by decide), fun x h => ?_⟩
  rw [AsIf.Asinh.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
