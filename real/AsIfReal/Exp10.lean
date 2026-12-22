import AsIfReal.Exp
import AsIf.MathCore.Exp10Table

/-!
**The C function `as_if_exp10f_cr` rounds `10^x` correctly for every binary32 input.**

It uses the cells, the core and the rounding of `AsIfReal.Exp` at the exponent `log 10 * x`.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIf.Exp (power scaleOf word_at of_pointRange)
open AsIf.Exp10 (rate base hardWords product)

set_option maxRecDepth 10000

/-! The constants. -/

/-- `log 10 = 3 * log 2 - log (1 - 1/5)`. -/
theorem ln10_near : |log 10 - (base : ℝ)/2^100| ≤ 1/2^96 := by
  have h := abs_log_sub_add_sum_range_le (show |(1/5:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 48
  have split : log 10 = 3*log 2 - log (1 - 1/5) := by
    have a : log ((2:ℝ)^3) = 3*log 2 := by rw [log_pow]; norm_num
    rw [← a, ← log_div (by norm_num) (by norm_num)]
    norm_num
  have sum : |(∑ i ∈ Finset.range 48, (1/5:ℚ)^(i+1)/(i+1)) -
      ((2918873375210475425442079017697 : ℚ)/2^100 -
        3*(878668439483319573618263538048/2^100))| ≤ 1/2^99 := by decide +kernel
  have sum : |(∑ i ∈ Finset.range 48, (1/5:ℝ)^(i+1)/(i+1)) -
      ((2918873375210475425442079017697 : ℝ)/2^100 - 3*ln2)| ≤ 1/2^99 := by
    have := (Rat.cast_le (K := ℝ)).mpr sum
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at this
    exact this
  have b : (base : ℝ) = 2918873375210475425442079017697 := by unfold base; norm_num
  have two := ln2_near
  rw [abs_of_pos (show (0:ℝ) < 1/5 by norm_num)] at h
  have e : ((1:ℝ)/5)^(48+1)/(1-1/5) ≤ 1/2^99 := by norm_num
  have n : (1:ℝ)/2^96 = 8*(1/2^99) := by norm_num
  rw [b, n, split]
  generalize ∑ i ∈ Finset.range 48, (1/5:ℝ)^(i+1)/(i+1) = s at *
  generalize log (1 - 1/5 : ℝ) = l at *
  generalize (1:ℝ)/2^99 = u at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, sum.1, sum.2, two.1, two.2]

theorem ln10_bounds : 2.3025 < log 10 ∧ log 10 < 2.3026 := by
  have h := abs_le.mp ln10_near
  have b : (base : ℝ) = 2918873375210475425442079017697 := by unfold base; norm_num
  rw [b] at h
  have a1 : (2.3025:ℝ) < 2918873375210475425442079017697/2^100 - 1/2^96 := by norm_num
  have a2 : (2918873375210475425442079017697:ℝ)/2^100 + 1/2^96 < 2.3026 := by norm_num
  constructor <;> linarith [h.1, h.2]

/-- `log2 10` as the core multiplies by it. -/
theorem rate10_near : |log 10/log 2 - (rate:ℝ)/2^100| ≤ 1/2^90 := by
  have h := abs_le.mp ln2_near
  have t := abs_le.mp ln10_near
  obtain ⟨l1, l2⟩ := ln2_bounds
  have p : 0 < log 2 := by linarith
  have b : (base : ℝ) = 2918873375210475425442079017697 := by unfold base; norm_num
  have r : (rate : ℝ) = 4211044143398983473606445350867 := by unfold rate; norm_num
  rw [b] at t
  have e : log 10/log 2 - (rate:ℝ)/2^100 = (log 10 - log 2*((rate:ℝ)/2^100))/log 2 := by field_simp
  have q : (0:ℝ) ≤ (rate:ℝ)/2^100 := by positivity
  have m1 := mul_le_mul_of_nonneg_right (show log 2 ≤ ln2 + 1/2^99 by linarith) q
  have m2 := mul_le_mul_of_nonneg_right (show ln2 - 1/2^99 ≤ log 2 by linarith) q
  have n1 : 2918873375210475425442079017697/2^100 - 1/2^96 - (ln2 + 1/2^99)*((rate:ℝ)/2^100) ≥
      -(1/2^90*0.6931) := by rw [r]; unfold ln2; norm_num
  have n2 : 2918873375210475425442079017697/2^100 + 1/2^96 - (ln2 - 1/2^99)*((rate:ℝ)/2^100) ≤
      1/2^90*0.6931 := by rw [r]; unfold ln2; norm_num
  have m3 : (1:ℝ)/2^90*0.6931 ≤ 1/2^90*log 2 := by gcongr
  rw [e, abs_le, le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> linarith [t.1, t.2]

/-! The core. -/

theorem ten_pow (x : ℝ) : (10:ℝ)^x = exp (log 10*x) := rpow_def_of_pos (by norm_num) x

/-- The core for `2^-27 ≤ |x| ≤ 2^(e-1)`. -/
theorem computed10 {x : W} (fx : finite x) {e : ℕ} (big : 2^122 ≤ (val x).natAbs) (he : e ≤ 7)
    (size : (val x).natAbs ≤ 2^(148+e)) (h6 : |real x| ≤ 2^6) :
    Computed (log 10*real x) e (power (product x)) (scaleOf (product x)) := by
  have p := Exp10.core_words fx big he size
  have pk : (scaleOf (product x)).toInt.natAbs ≤ 512 := by
    obtain ⟨n, -, -, hn, hk, -⟩ := p.parts
    omega
  have top : (2:ℚ)^e ≤ 2^7 := by exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) he
  have near : |log 10*real x/log 2 - ((Real32.rv x*((rate:ℚ)/2^100) : ℚ) : ℝ)| ≤ 1/2^80 := by
    push_cast
    rw [real_rv, show log 10*real x/log 2 - real x*((rate:ℝ)/2^100) =
      real x*(log 10/log 2 - (rate:ℝ)/2^100) by ring, abs_mul]
    calc |real x| * |log 10/log 2 - (rate:ℝ)/2^100| ≤ 2^6*(1/2^90) := by
          gcongr; exact rate10_near
      _ ≤ _ := by norm_num
  have two : (2:ℝ)^(log 10*real x/log 2) = exp (log 10*real x) := by
    rw [rpow_def_of_pos (by norm_num)]
    congr 1
    have := ln2_bounds.1
    field_simp
  have r := power_real p (by positivity) (by
    calc (7*2^e/2^48 : ℚ) ≤ 7*2^7/2^48 := by gcongr
      _ ≤ _ := by norm_num) near
  rw [two] at r
  have c : (17:ℝ)/2^48 + 5/7*((7*2^e/2^48 : ℚ) : ℝ) = (17 + 5*2^e)/2^48 := by push_cast; ring
  rw [c] at r
  exact ⟨p.pair, pk, he, r.1, r.2.1, r.2.2⟩

/-- The exponent in the units of the point checks. -/
theorem scale10 {x : W} {g : ℕ} {s : ℤ} (hg : g ≤ 60) (h6 : |real x| ≤ 2^6) (e : real x = s/2^g) :
    |log 10*real x - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90 := by
  have split : (2:ℝ)^160 = 2^100*(2^(60-g)*2^g) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have a : (s:ℝ)*(base*2^(60-g) : ℕ)/2^160 = real x*((base:ℝ)/2^100) := by
    rw [e, split, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    generalize (2:ℝ)^100 = A
    field_simp
  rw [a, show log 10*real x - real x*((base:ℝ)/2^100) = real x*(log 10 - (base:ℝ)/2^100) by ring,
    abs_mul]
  calc |real x| * |log 10 - (base:ℝ)/2^100| ≤ 2^6*(1/2^96) := by gcongr; exact ln10_near
    _ = _ := by norm_num

/-- The exponent in the units of a run. -/
theorem step10 {x : W} {g t : ℕ} {s : ℤ} (hs : s.natAbs < 2^24) (h6 : |real x| ≤ 2^6) (e : real x = s/2^g)
    (ht : ((t*2^(20+g) : ℕ) - (base : ℤ)).natAbs ≤ 2^(19+g)) :
    |log 10*real x - t*s/2^80| ≤ 1.01/2^57 := by
  have G : (0:ℝ) < 2^g := by positivity
  have split : (2:ℝ)^100 = 2^80*2^20 := by norm_num
  have ht : |(t:ℝ)*2^(20+g) - base| ≤ 2^(19+g) := by
    have : ((((t*2^(20+g) : ℕ) - (base : ℤ)).natAbs : ℕ) : ℝ) ≤ ((2^(19+g) : ℕ) : ℝ) := by
      exact_mod_cast ht
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    push_cast at this
    exact this
  have a : (t:ℝ)*s/2^80 = real x*((t:ℝ)*2^(20+g)/2^100) := by
    rw [e, split, pow_add]
    generalize (2:ℝ)^80 = A
    field_simp
  have b : |(base:ℝ)/2^100 - (t:ℝ)*2^(20+g)/2^100| ≤ 2^g/2^81 := by
    rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), abs_sub_comm]
    calc _ ≤ (2:ℝ)^(19+g)/2^100 := by gcongr
      _ = _ := by rw [pow_add]; norm_num; ring
  have c : |real x| * (2^g/2^81) ≤ 1/2^57 := by
    have : |(s:ℝ)| ≤ 2^24 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hs.le
    rw [e, abs_div, abs_of_pos G]
    calc |(s:ℝ)|/2^g*(2^g/2^81) = |(s:ℝ)|/2^81 := by field_simp
      _ ≤ 2^24/2^81 := by gcongr
      _ = _ := by norm_num
  have d : |real x| * |log 10 - (base:ℝ)/2^100| ≤ 2^6*(1/2^96) := by gcongr; exact ln10_near
  have n : (1:ℝ)/2^57 + 2^6*(1/2^96) ≤ 1.01/2^57 := by norm_num
  rw [a, show log 10*real x - real x*((t:ℝ)*2^(20+g)/2^100) =
    real x*((base:ℝ)/2^100 - (t:ℝ)*2^(20+g)/2^100) + real x*(log 10 - (base:ℝ)/2^100) by ring]
  refine (abs_add_le _ _).trans (le_trans ?_ n)
  rw [abs_mul, abs_mul]
  have : |real x| * |(base:ℝ)/2^100 - (t:ℝ)*2^(20+g)/2^100| ≤ |real x| * (2^g/2^81) := by gcongr
  linarith

/-! The function. -/

/-- **`as_if_exp10f_cr` is correctly rounded.** For every finite input, zeros and subnormals
included, the result is the binary32 number nearest to `10^x`, ties to even, with gradual underflow
and with overflow to infinity. -/
theorem exp10f_correct {x : BitVec 32} (fx : finite x) :
    Nearest ((10:ℝ)^(real x)) (as_if_exp10f_cr x) := by
  have f := Exp.fields fx
  have l := abs_le.mp ln2_near
  have t := ln10_bounds
  have t' := abs_le.mp ln10_near
  have b : (base : ℝ) = 2918873375210475425442079017697 := by unfold base; norm_num
  rw [b] at t'
  have P : (0:ℝ) < 2^149 := by positivity
  have code := (val_code x).1
  have sign := val_signed x
  have lt := x.isLt
  rw [ten_pow]
  by_cases large : 0x421a209b ≤ x.toNat ∧ x.toNat ≤ 0x7f800000
  · rw [Exp10.of_large fx large]
    apply nearest_top
    have h : (0x9a209b*2^131 : ℤ) ≤ val x := by
      rw [ite_eq_right (by omega)] at sign
      rw [sign]
      have := value_le.mpr (show 0x421a209b ≤ x.toNat % 2^31 by omega)
      rw [show value F.n 0x421a209b = 0x9a209b*2^131 by decide +kernel] at this
      exact_mod_cast this
    have h : (0x9a209b*2^131 : ℝ) ≤ val x := by exact_mod_cast h
    have h : (0x9a209b/2^18 : ℝ) ≤ real x := by
      unfold real
      rw [le_div_iff₀ P]
      calc _ = (0x9a209b*2^131 : ℝ) := by norm_num
        _ ≤ _ := h
    have n : 128*(ln2 + 1/2^99) ≤ (2918873375210475425442079017697/2^100 - 1/2^96)*(0x9a209b/2^18) := by
      unfold ln2; norm_num
    have m : (2918873375210475425442079017697/2^100 - 1/2^96)*(0x9a209b/2^18) ≤ log 10*real x :=
      mul_le_mul (by linarith [t'.1]) h (by norm_num) (by linarith [t.1])
    calc (2:ℝ)^128 = exp (128*log 2) := by
          rw [show (128:ℝ)*log 2 = log 2*(128:ℕ) by push_cast; ring, exp_mul, exp_log (by norm_num),
            rpow_natCast]
      _ ≤ _ := exp_le_exp.mpr (by linarith [l.2])
  by_cases small : 0xc2349e35 < x.toNat ∧ x.toNat ≤ 0xff800000
  · rw [Exp10.of_small fx small]
    apply nearest_zero
    have h : val x ≤ -(0xb49e36*2^131 : ℤ) := by
      rw [ite_eq_left (by omega)] at sign
      rw [sign]
      have := value_le.mpr (show 0x42349e36 ≤ x.toNat % 2^31 by omega)
      rw [show value F.n 0x42349e36 = 0xb49e36*2^131 by decide +kernel] at this
      have : (0xb49e36*2^131 : ℤ) ≤ (value F.n (x.toNat % 2^31) : ℤ) := by exact_mod_cast this
      omega
    have h : (val x : ℝ) ≤ -(0xb49e36*2^131) := by exact_mod_cast h
    have h : 0xb49e36/2^18 ≤ -real x := by
      unfold real
      rw [← neg_div, le_div_iff₀ P]
      calc _ = (0xb49e36*2^131 : ℝ) := by norm_num
        _ ≤ _ := by linarith
    have n : 150*(ln2 + 1/2^99) ≤ (2918873375210475425442079017697/2^100 - 1/2^96)*(0xb49e36/2^18) := by
      unfold ln2; norm_num
    have m : (2918873375210475425442079017697/2^100 - 1/2^96)*(0xb49e36/2^18) ≤ log 10*(-real x) :=
      mul_le_mul (by linarith [t'.1]) h (by norm_num) (by linarith [t.1])
    calc exp (log 10*real x) ≤ exp (-(log 2*(150:ℕ))) :=
          exp_le_exp.mpr (by push_cast; linarith [l.2])
      _ = _ := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  by_cases tiny : x.toNat % 2^31 < 0x32000000
  · rw [Exp10.of_tiny tiny]
    have h : (val x).natAbs ≤ 2^122 := by
      rw [code, ← show value F.n 0x32000000 = 2^122 by decide +kernel]
      exact value_le.mpr (by omega)
    have h : |real x| ≤ 1/2^27 := by
      have : |(val x : ℝ)| ≤ 2^122 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
      unfold real
      rw [abs_div, abs_of_pos P, div_le_iff₀ P]
      calc _ ≤ (2:ℝ)^122 := this
        _ = _ := by norm_num
    have h : |log 10*real x| ≤ 1/2^25 := by
      rw [abs_mul, abs_of_pos (by linarith [t.1])]
      calc log 10*|real x| ≤ 2.3026*(1/2^27) := by gcongr; exact t.2.le
        _ ≤ _ := by norm_num
    exact nearest_one (exp_tiny h).1 (exp_tiny h).2
  obtain ⟨g, s, hg, sm, neg, s1, s2, e, w⟩ := word_at (x := x) (by omega) (by omega)
  have shape := real_shape (by omega) e
  have big : 2^122 ≤ (val x).natAbs := by
    rw [code, ← show value F.n 0x32000000 = 2^122 by decide +kernel]
    exact value_le.mpr (by omega)
  have h6 : |real x| ≤ 2^6 := by
    have : (val x).natAbs ≤ 2^155 := by
      rw [code, ← show value F.n 0x42800000 = 2^155 by decide +kernel]
      exact value_le.mpr (by omega)
    have : |(val x : ℝ)| ≤ 2^155 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
    unfold real
    rw [abs_div, abs_of_pos P, div_le_iff₀ P]
    calc _ ≤ (2:ℝ)^155 := this
      _ = _ := by norm_num
  have hX : |log 10*real x| ≤ 128 := by
    have : |real x| ≤ 46 := by
      have : (val x).natAbs ≤ 46*2^149 := by
        refine Nat.le_trans ?_ (show value F.n 0x42380000 ≤ 46*2^149 by decide +kernel)
        rw [code]
        exact value_le.mpr (by omega)
      have : |(val x : ℝ)| ≤ 46*2^149 := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
      unfold real
      rw [abs_div, abs_of_pos P, div_le_iff₀ P]; exact this
    rw [abs_mul, abs_of_pos (by linarith [t.1])]
    calc log 10*|real x| ≤ 2.3026*46 := by gcongr; exact t.2.le
      _ ≤ _ := by norm_num
  by_cases hard : x ∈ hardWords
  · refine nearest_of_hard hX (List.all_eq_true.mp Exp10.entries_ok x hard) fun g eg hg =>
      scale10 hg h6 ?_
    have h := of_decide_eq_true (List.all_eq_true.mp Exp10.hard_shapes x hard)
    rw [← eg] at h
    exact real_shape hg h
  rw [Exp10.ordinary fx (by omega) large small hard]
  obtain ⟨r, ok, swept, points, rg, rs, rr, lo, hi⟩ :=
    Exp10.locate (g := g) (s := s) (by omega) (by omega) s1 s2 (by omega) (by omega)
  have C := computed10 fx (e := Exp10.sizeOf g) big (by unfold Exp10.sizeOf; omega) (by
    rw [e, Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl]
    calc s.natAbs*2^(149-g) ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(24+(149-g)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold Exp10.sizeOf; omega)) h6
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := of_pointRange points soft (by omega)
    rw [show r.lo + ((s - r.lo).toNat : ℤ) = s by omega, rg] at p
    obtain ⟨c, cell, n, hk, pair⟩ := Exp10.point_sound w hard p
    exact C.of_point hX (scale10 (by omega) h6 shape) cell hk pair
  · exact C.of_clear hX (step10 s2 h6 shape rs) rr ok swept lo hi soft

/-- The remaining inputs: `exp10f(+inf) = +inf`, `exp10f(-inf) = +0`, and a NaN gives a NaN. -/
theorem exp10f_special : as_if_exp10f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_exp10f_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 →
      0x7f800000 < (as_if_exp10f_cr x).toNat % 2^31 := by
  refine ⟨Exp10.of_infinity.1, Exp10.of_infinity.2, fun x h => ?_⟩
  rw [Exp10.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
