import AsIfReal.LogitLog
import AsIf.MathCore.CloglogLog

/-! `asif_lgamma_log_df_pos` for pairs from 1 to 32, and near any number between `2^-60` and 31. The proof is the one of
`Invsoftplus.ln_real` for other exponents. -/

namespace AsIfReal.Cloglog
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open Real32 AsIf.EFT AsIf.LogTools
open AsIf.Log2 (significand Decoded decode)
open AsIf.Softplus (reduced)
open AsIf.Invsoftplus (sigOf expOf lnRest lnAt ln_eq Tail)
open AsIf.Cloglog (lossTop log_rest)
open AsIfReal.Invsoftplus (one_or real_value)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

theorem small_words : ∀ n : ℕ, n < 5 → finite (ofInt (BitVec.ofInt 32 (n:ℤ))) ∧
    val (ofInt (BitVec.ofInt 32 (n:ℤ))) = (n:ℤ)*2^149 := by unfold finite; decide +kernel

/-- What the split into a significand and an exponent gives for pairs from 1 on. The low word may lose its last bits. -/
structure Split (y : DF) (e : ℤ) (m : ℕ) : Prop where
  bound : m < 2^23
  low : 0 ≤ e
  high : e < 5
  hi : (sigOf y).hi = significand m
  lo : finite (sigOf y).lo
  small : |real (sigOf y).lo| ≤ 1/2^24*(1 + (m:ℝ)/2^23)
  tail : |real (sigOf y).lo - real y.lo*2^(-e)| ≤ 1/2^110
  head : real y.hi = (1 + (m:ℝ)/2^23)*2^e
  exp : expOf y.hi = BitVec.ofInt 32 e

theorem split_of {y : DF} (o : Ok y) (y0 : 1 ≤ real y.hi) (y1 : real y.hi < 32) :
    ∃ e m, Split y e m := by
  have T : (0:ℝ) < 2^149 := by positivity
  have s := (real_sign y.hi).1 (by linarith)
  have code : y.hi.toNat < 0x42000000 := by
    by_contra n
    have a : value F.n 0x42000000 ≤ value F.n y.hi.toNat := value_le.mpr (by omega)
    rw [show value F.n 0x42000000 = 32*2^149 by decide +kernel] at a
    rw [real_value s, div_lt_iff₀ T] at y1
    have : ((32*2^149 : ℕ) : ℝ) ≤ value F.n y.hi.toNat := by exact_mod_cast a
    push_cast at this; linarith
  have low : 0x3f800000 ≤ y.hi.toNat := by
    by_contra n
    have a : value F.n y.hi.toNat < value F.n 0x3f800000 := lt_of_not_ge fun h => n (value_le.mp h)
    rw [show value F.n 0x3f800000 = 1*2^149 by decide +kernel] at a
    rw [real_value s, le_div_iff₀ T] at y0
    have : (value F.n y.hi.toNat : ℝ) < ((1*2^149 : ℕ) : ℝ) := by exact_mod_cast a
    push_cast at this; linarith
  obtain ⟨e, m, d⟩ := AsIf.Log2.decoded (x := y.hi) (by omega) (by omega)
  have e1 : 0 ≤ e ∧ e < 5 := by
    have a := AsIfReal.Log2.decoded_value d
    have m1 : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast d.bound
    have m0 : 0 ≤ (m:ℝ)/2^23 := by positivity
    constructor
    · by_contra n
      have q : (2:ℝ)^e ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have p : (0:ℝ) < 2^e := by positivity
      have : (1 + (m:ℝ)/2^23)*2^e < 2*2^e := mul_lt_mul_of_pos_right (by linarith) p
      rw [a] at y0
      norm_num at q; linarith
    · by_contra n
      have p : (2:ℝ)^(5:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : 1*(2:ℝ)^(5:ℤ) ≤ (1 + (m:ℝ)/2^23)*2^e := mul_le_mul (by linarith) p (by positivity) (by linarith)
      norm_num at this y1; linarith
  have hexp : expOf y.hi = BitVec.ofInt 32 e := by
    rw [← d.exp, BitVec.ofInt_toInt]
    unfold expOf decode
    cases BitVec.ult y.hi 0x800000#32 <;> rfl
  have fr := d.frac
  · have u : BitVec.ult y.hi 0x800000#32 = false := by rw [BitVec.ult, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨E, hE⟩ : ∃ E, E = y.hi.toNat/2^23 := ⟨_, rfl⟩
    have hm : m = y.hi.toNat % 2^23 := by
      unfold decode at fr
      rw [u, cond_f, AsIf.MathCore.frac_eq] at fr
      exact fr.symm
    -- The scale.
    have w : ((127#32 - ((y.hi >>> 23) - 127#32)) <<< 23).toNat = (254 - E)*2^23 := by
      have a : (y.hi >>> 23).toNat = E := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hE]
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_sub, a, Nat.shiftLeft_eq]
      simp only [BitVec.toNat_ofNat]
      omega
    generalize hw : (127#32 - ((y.hi >>> 23) - 127#32)) <<< 23 = S at *
    have fS : finite S := by unfold finite; rw [w, F_sign, F_inf]; omega
    have vS : val S = ((2^(276-E) : ℕ) : ℤ) := by
      rw [AsIf.Log2.val_pos (by omega), w, value_fields (by omega), show (254-E)*2^23/2^23 - 1 = 253 - E by omega,
        show 2^23 + (254-E)*2^23 % 2^23 = 2^23 by omega, ← pow_add]
      congr 2; omega
    have vh : val y.hi = (((2^23+m)*2^(E-1) : ℕ) : ℤ) := by
      rw [AsIf.Log2.val_pos s, value_fields (by omega), ← hE, ← hm]
    have he : e = (E:ℤ) - 127 := by
      have := d.exp
      unfold decode at this
      rw [u, cond_f, BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (127#32 : W).toInt = 127 from rfl, Int.bmod_def] at this
      split at this <;> omega
    have sg := AsIf.Log2.significand_val d.bound
    have p1 : 2^(E-1)*2^(276-E) = 2^126*2^149 := by rw [← pow_add, ← pow_add]; congr 1; omega
    have M := mul_exact (y := ((2^23+m : ℕ) : ℤ)*2^126) o.hi fS (by
        rw [vh, vS, ← Int.natCast_mul, Nat.mul_assoc, p1]; push_cast; ring)
      (fits_of (2^23+m) 126 (by rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by have := d.bound; omega) (by omega))
    have hs : fmul y.hi S = significand m :=
      word_eq M.1 sg.1 ((show val (fmul y.hi S) = _ from M.2).trans sg.2.symm) (by
        rw [show val (fmul y.hi S) = _ from M.2]; positivity)
    have small := o.small
    -- The low word.
    have LO : |real y.lo*2^(-e)| ≤ 1/2^24*(1 + (m:ℝ)/2^23) := by
      have inv : (2:ℝ)^(-e)*2^e = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
      have pe : (0:ℝ) < 2^e := by positivity
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(-e))]
      rw [AsIfReal.Log2.decoded_value d, abs_of_pos (by positivity : 0 < (1 + (m:ℝ)/2^23)*2^e)] at small
      calc |real y.lo| *2^(-e) ≤ 1/2^24*((1 + (m:ℝ)/2^23)*2^e)*2^(-e) := by gcongr
        _ = 1/2^24*(1 + (m:ℝ)/2^23)*(2^(-e)*2^e) := by ring
        _ = _ := by rw [inv, mul_one]
    have rS : real S = 2^(-e) := by
      unfold real
      rw [vS, he, div_eq_iff T.ne']
      push_cast
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1; omega
    have head := AsIfReal.Log2.decoded_value d
    have low : finite (fmul y.lo S) ∧ |real (fmul y.lo S)| ≤ 1/2^24*(1 + (m:ℝ)/2^23) ∧ |real (fmul y.lo S) - real y.lo*2^(-e)| ≤ 1/2^110 := by
      obtain ⟨n, t, en, n1, n2, t1⟩ := mantissa o.lo
      have t2 : t ≤ 252 := by
        by_contra g
        have big : 2^(23+253) ≤ (val y.lo).natAbs := by
          rw [en, pow_add]; exact Nat.mul_le_mul (n2.resolve_left (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
        have big : (2:ℝ)^(23+253) ≤ ((val y.lo).natAbs : ℝ) := by exact_mod_cast big
        have l : |real y.lo| ≤ 1 := by
          have := o.small
          rw [abs_of_pos (by linarith : 0 < real y.hi)] at this
          norm_num at this ⊢; linarith
        unfold real at l
        rw [abs_div, abs_int, abs_of_pos T, div_le_iff₀ T] at l
        norm_num at big l; linarith
      by_cases c : 127 ≤ t + 254 - E
      · -- The product is exact.
        obtain ⟨c', hc, cm⟩ : ∃ c' : ℤ, val y.lo = c'*2^t ∧ c'.natAbs = n := by
          have e' : ((n*2^t : ℕ) : ℤ) = (n:ℤ)*2^t := by push_cast; rfl
          rcases Int.natAbs_eq (val y.lo) with h | h
          · exact ⟨n, by rw [h, en, e'], Int.natAbs_natCast n⟩
          · exact ⟨-n, by rw [h, en, e']; ring, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
        have p2 : (2:ℤ)^t*2^(276-E) = 2^(t+127-E)*2^149 := by rw [← pow_add, ← pow_add]; congr 1; omega
        have Lo := mul_exact (y := c'*2^(t+127-E)) o.lo fS (by
            rw [hc, vS, Int.natCast_pow, mul_assoc]; push_cast; rw [p2]; ring)
          (fits_of n (t+127-E) (by rw [Int.natAbs_mul, cm, Int.natAbs_pow]; rfl) (by omega) (by omega))
        have eq : real (fmul y.lo S) = real y.lo*2^(-e) := by
          unfold real
          rw [show val (fmul y.lo S) = _ from Lo.2, hc, he]
          have k : (2:ℝ)^(t+127-E) = 2^t*2^(-((E:ℤ) - 127)) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
          push_cast; rw [k]; ring
        refine ⟨Lo.1, by rw [eq]; exact LO, ?_⟩
        rw [eq, _root_.sub_self, abs_zero]; positivity
      · -- The low word is tiny.
        have tiny : |real y.lo| ≤ 1/2^121 := by
          unfold real
          rw [abs_div, abs_int, abs_of_pos T, div_le_iff₀ T]
          have a : (val y.lo).natAbs ≤ 2^24*2^4 := by rw [en]; exact Nat.mul_le_mul n1.le (Nat.pow_le_pow_right (by decide) (by omega))
          have a : ((val y.lo).natAbs : ℝ) ≤ 2^24*2^4 := by exact_mod_cast a
          exact a.trans (by norm_num)
        have s1 : (2:ℝ)^(-e) ≤ 1 := by
          have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show -e ≤ 0 by omega)
          rwa [zpow_zero] at this
        have p : |real y.lo*real S| ≤ 1/2^121 := by
          rw [rS, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(-e))]
          calc |real y.lo| *2^(-e) ≤ 1/2^121*1 := by gcongr
            _ = _ := mul_one _
        obtain ⟨f, near⟩ := Softsign.mul_real o.lo fS (p.trans (by norm_num))
        have near : |real (fmul y.lo S) - real y.lo*real S| ≤ 1/2^120 := near.trans (by norm_num [-abs_nonneg] at p ⊢; linarith)
        refine ⟨f, ?_, by rw [← rS]; exact near.trans (by norm_num)⟩
        have a := abs_add_le (real (fmul y.lo S) - real y.lo*real S) (real y.lo*real S)
        rw [sub_add_cancel] at a
        have m0 : 0 ≤ (m:ℝ)/2^23 := by positivity
        refine (a.trans (add_le_add near p)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + (m:ℝ)/2^23) (by positivity)))
        norm_num
    refine ⟨e, m, d.bound, e1.1, e1.2, ?_, ?_, ?_, ?_, head, hexp⟩ <;> unfold sigOf <;> rw [u, cond_f, hw]
    · exact hs
    · exact low.1
    · exact low.2.1
    · exact low.2.2

/-- **`asif_lgamma_log_df_pos`** of a pair from 1 to 32. `e` is the binary exponent. -/
theorem log_real {y : DF} (o : Ok y) (y0 : 1 ≤ real y.hi) (y1 : real y.hi < 32) :
    ∃ e m, Split y e m ∧ finite (asif_lgamma_log_df_pos y).hi ∧ finite (asif_lgamma_log_df_pos y).lo ∧
      (1/2^8 ≤ |dv (asif_lgamma_log_df_pos y)| → Ok (asif_lgamma_log_df_pos y)) ∧
      |dv (asif_lgamma_log_df_pos y) - log (dv y)| ≤ (lossTop e : ℝ)/2^160 + 54/10/2^48 := by
  obtain ⟨e₀, m, P⟩ := split_of o y0 y1
  refine ⟨e₀, m, P, ?_⟩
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
  have wd := small_words e₀.toNat (by have := P.high; omega)
  rw [show (e₀.toNat : ℤ) = e₀ by have := P.low; omega] at wd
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
  have hl := P.small
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = real y.lo*2^(-e₀) - real (sigOf y).lo := ⟨_, rfl⟩
  have tθ : |θ| ≤ 1/2^110 := by rw [hθ, abs_sub_comm]; exact P.tail
  have hy : dv y = (1 + (m:ℝ)/2^23 + real (sigOf y).lo + θ)*2^e₀ := by
    unfold dv
    rw [P.head, hθ]; linear_combination (-(real y.lo))*inv
  clear hθ
  have ol : Ok ⟨significand m, (sigOf y).lo⟩ := ⟨fs, P.lo, by dsimp only; rw [rs, abs_of_pos (by linarith : 0 < 1 + (m:ℝ)/2^23)]; exact hl⟩
  generalize (sigOf y).lo = l at *
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := AsIf.Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range _ j65
  have tab := Log.table_near j65
  have nc := AsIf.Softplus.near_center m23
  have rest := fun {z : DF} (hz : LogTools.Inside [z.hi, z.lo] AsIf.Logf.small) => log_rest hz j65 P.low P.high wd.1 wd.2
  rw [Logf.centers_eq _ j65, Logf.ln2_eq] at rest
  generalize lossTop e₀ = gap at *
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
  obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol rs fc rc M1 M2 (by linarith) (by linarith) near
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
  have tI : |θ*((I:ℝ)/256)| ≤ 1/2^110 := by
    rw [abs_mul, abs_of_pos C0]; exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans tθ
  have X2 : 0.99 ≤ (X + real l + θ)*((I:ℝ)/256) := by
    have := (abs_le.mp tI).1
    rw [add_mul _ θ]; norm_num at this X1 ⊢; linarith
  have size : |dv z| ≤ 77/2^13 := by
    have a := abs_le.mp z5
    rw [abs_le]; norm_num at a n1 lb ⊢; constructor <;> linarith [a.1, a.2, n1.1, n1.2, lb.1, lb.2]
  obtain ⟨⟨S, w, eqS, fS, fw, wz, Sz⟩, fh, fl, nearR⟩ := rest (inside_small z1 z2 z3 z4)
  have U : (0:ℝ) < 2^160 := by positivity
  refine ⟨fh, fl, ?_, ?_⟩
  · intro big
    rw [eqS] at big ⊢
    refine fast_ok fS fw ?_ ?_ big
    · have := within_real wz
      rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at this
      push_cast at this
      norm_num [-abs_nonneg] at *; linarith
    · have := within_real Sz
      rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at this
      push_cast at this
      norm_num [-abs_nonneg] at *; linarith
  · -- The error.
    have near := within_real nearR
    rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, ← Softsign.real_rv,
      ← Softsign.real_rv, Rat.cast_add, Rat.cast_add, Invsoftplus.series_ln, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv,
      Rat.cast_natCast, ← le_div_iff₀ U, Rat.cast_div, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Rat.cast_intCast,
      Rat.cast_pow, Rat.cast_ofNat] at near
    change |dv _ - (Log.poly AsIf.Logf.coeffs (dv z) + _ + _)| ≤ _ at near
    generalize lnRest z j (ofInt (BitVec.ofInt 32 _)) = r at *
    have p := Logf.ln_poly_near size
    have two := Log.ln2_near
    have sh := Log.log_close (B := 0.99) (by norm_num) (show 0.99 ≤ 1 + dv z by norm_num at size ⊢; linarith [(abs_le.mp size).1])
      X2 (show |1 + dv z - (X + real l + θ)*((I:ℝ)/256)| ≤ 104/10/2^49 + 1/2^110 by
        rw [show 1 + dv z - (X + real l + θ)*((I:ℝ)/256) = dv z - ((X + real l)*((I:ℝ)/256) - 1) + -(θ*((I:ℝ)/256)) by ring]
        exact (abs_add_le _ _).trans (add_le_add z5 (by rw [abs_neg]; exact tI)))
    have D : 0 < X + real l + θ := by
      by_contra n
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) C0.le
      linarith
    have P2 : (0:ℝ) < 2^e₀ := by positivity
    have val : log (dv y) = log ((X + real l + θ)*((I:ℝ)/256)) + -log ((I:ℕ)/256) + e₀*log 2 := by
      rw [hy, log_mul D.ne' P2.ne', log_mul D.ne' C0.ne', log_zpow]; ring
    have el : |(e₀:ℝ)*(log 2 - Log.ln2/2^100)| ≤ 5*(1/2^99) := by
      rw [abs_mul]
      have a := P.low
      have b := P.high
      have : |(e₀:ℝ)| ≤ 5 := by
        have : |e₀| ≤ 5 := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      gcongr
    rw [val]
    generalize Log.lnTable.getD j 0 = t at *
    generalize Log.ln2 = L2 at *
    have a1 := abs_le.mp near
    have a2 := abs_le.mp p
    have a3 := abs_le.mp tab
    have a4 := abs_le.mp el
    have a5 := abs_le.mp sh
    have eqn : (e₀:ℝ)*((L2:ℝ)/2^100) = e₀*log 2 - e₀*(log 2 - L2/2^100) := by ring
    rw [eqn] at a1
    clear near p tab el sh val eqn hy
    rw [abs_le]
    constructor <;> norm_num at a2 a3 a4 a5 ⊢ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]


theorem loss_le {e : ℤ} (h0 : 0 ≤ e) : (lossTop e : ℝ)/2^160 ≤ (7.5*(e + 1) + 0.76)/2^48 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have a : lossTop (n:ℤ) = (n + 1)*(15*2^111) + 2^111 + 2^110 + 2^63 := by unfold lossTop AsIf.Cloglog.gapTop; rw [Int.toNat_natCast]
  have a : (lossTop (n:ℤ) : ℝ) = (n + 1)*(15*2^111) + 2^111 + 2^110 + 2^63 := by rw [a]; push_cast; ring
  rw [a, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; norm_num; linarith [show (0:ℝ) ≤ n by positivity]

/-- **The logarithm of a pair near `Z`**, from `2^-k` to `2^j`. -/
theorem ln_any {y : DF} {Z δ : ℝ} (R : Rel y Z δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 10^4) {k j n : ℕ} (k1 : k ≤ 60) (lo : 1.001/2^k ≤ Z) (hi : Z ≤ 0.999*2^j)
    (j5 : j ≤ 5) (kn : k + 1 ≤ n) (jn : j ≤ n) :
    finite (asif_lgamma_log_df_pos y).hi ∧ finite (asif_lgamma_log_df_pos y).lo ∧
      (1/2^8 ≤ |dv (asif_lgamma_log_df_pos y)| → Ok (asif_lgamma_log_df_pos y)) ∧
      |dv (asif_lgamma_log_df_pos y) - log Z| ≤ (7.5*n + 6.16 + 1.0001*δ)/2^48 := by
  have p : (0:ℝ) < 2^k := by positivity
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) lo
  obtain ⟨h1, h2⟩ := R.hi (δ1.trans (by norm_num))
  have er := R.err
  have s := R.ok.small
  rw [abs_of_pos Z0] at h1 h2 er
  obtain ⟨t, ht⟩ : ∃ t, t = δ/2^48 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1/2^34 := by rw [ht, div_le_iff₀ (by positivity)]; norm_num at δ1 ⊢; linarith
  rw [← ht] at er
  have tZ : t*Z ≤ 1/2^34*Z := by gcongr
  have hp : 0 < real y.hi := by
    by_contra n
    have n := not_lt.mp n
    rw [abs_of_nonpos n] at s
    have a := (abs_le.mp s).2
    have b := (abs_le.mp er).1
    unfold dv at b
    norm_num at tZ a b; linarith
  rw [abs_of_pos hp] at h1 h2
  have arg := (AsIfReal.Invsoftplus.log_rel Z0 t0 t1 er).2
  have e1 : 1.0001*t = 1.0001*δ/2^48 := by rw [ht]; ring
  rw [e1] at arg
  have tri := abs_sub_le (dv (asif_lgamma_log_df_pos y)) (log (dv y)) (log Z)
  have kn' : (k:ℝ) + 1 ≤ n := by exact_mod_cast kn
  have jn' : (j:ℝ) ≤ n := by exact_mod_cast jn
  have M1 (m : ℕ) : 1 ≤ 1 + (m:ℝ)/2^23 := by linarith [show (0:ℝ) ≤ (m:ℝ)/2^23 by positivity]
  by_cases one : real y.hi < 1
  · have low : 1/2^k < real y.hi := by
      have : (1.001:ℝ)/2^k = 1.001*(1/2^k) := by ring
      have q : (0:ℝ) < 1/2^k := by positivity
      rw [this] at lo
      norm_num at h1 lo q ⊢; linarith
    have T : (0:ℝ) < 2^149 := by positivity
    have normal : 2^23 ≤ y.hi.toNat := by
      by_contra n
      have a : value F.n y.hi.toNat ≤ value F.n (2^23) := value_le.mpr (by omega)
      rw [show value F.n (2^23) = 2^23 by decide +kernel] at a
      have a : (value F.n y.hi.toNat : ℝ) ≤ 2^23 := by exact_mod_cast a
      have b : (1:ℝ)/2^60 ≤ 1/2^k := one_div_le_one_div_of_le p (pow_le_pow_right₀ (by norm_num) k1)
      have c := b.trans low.le
      rw [real_value ((real_sign y.hi).1 hp), le_div_iff₀ T] at c
      generalize (value F.n y.hi.toNat : ℝ) = V at a c
      norm_num at a c; linarith
    obtain ⟨e, m, P, f1, f2, ok, near⟩ := AsIfReal.Invsoftplus.ln_real R.ok hp one (fun c => absurd c (by omega))
    refine ⟨f1, f2, ok, ?_⟩
    have hm : (m:ℝ) < 2^23 := by exact_mod_cast P.bound
    have M2 : 1 + (m:ℝ)/2^23 < 2 := by have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact hm
                                       linarith
    have ek : -(k:ℤ) ≤ e := by
      by_contra c
      have pw : (2:ℝ)^e ≤ 2^(-(k:ℤ) - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one, ← one_div] at pw
      have pe : (0:ℝ) < 2^e := by positivity
      have : (1 + (m:ℝ)/2^23)*2^e < 2*2^e := by gcongr
      rw [P.head] at low; linarith
    have ek : -(k:ℝ) ≤ e := by exact_mod_cast ek
    have tot := AsIfReal.Invsoftplus.total_le P.high
    have e2 : (7.5*(1 - (e:ℝ)) + 0.76)/2^48 ≤ (7.5*n + 0.76)/2^48 := by gcongr; linarith
    have near := near.trans (add_le_add (tot.trans e2) le_rfl)
    refine tri.trans ((add_le_add near arg).trans ?_)
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have one := not_lt.mp one
    have top : real y.hi < 2^j := by
      have q : (0:ℝ) < 2^j := by positivity
      norm_num at h2 hi ⊢; linarith
    have j32 : (2:ℝ)^j ≤ 32 := (pow_le_pow_right₀ (by norm_num) j5).trans (by norm_num)
    obtain ⟨e, m, P, f1, f2, ok, near⟩ := log_real R.ok one (by linarith)
    refine ⟨f1, f2, ok, ?_⟩
    have ej : e < j := by
      by_contra c
      have pw : (2:ℝ)^(j:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (not_lt.mp c)
      rw [zpow_natCast] at pw
      have : 1*(2:ℝ)^e ≤ (1 + (m:ℝ)/2^23)*2^e := by gcongr; exact M1 m
      rw [P.head] at top; linarith
    have ej : (e:ℝ) + 1 ≤ j := by exact_mod_cast (by omega : e + 1 ≤ j)
    have tot := loss_le P.low
    have e2 : (7.5*((e:ℝ) + 1) + 0.76)/2^48 ≤ (7.5*n + 0.76)/2^48 := by gcongr; linarith
    have near := near.trans (add_le_add (tot.trans e2) le_rfl)
    refine tri.trans ((add_le_add near arg).trans ?_)
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end AsIfReal.Cloglog
