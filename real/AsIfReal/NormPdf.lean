import AsIfReal.Normcdf
import AsIfReal.ExpNegSq
import AsIfReal.Pi
import AsIfReal.LogTools
import AsIf.MathCore.NormPdfAll

/-!
**The C function `as_if_norm_pdf_f_cr` rounds `exp (-x^2/2)/√(2π)` correctly for every binary32 input.**

The value is `exp X` with `X = -x^2/2 - log √(2π)`. The runs of `AsIf.MathCore.NormPdfAll` test `X`, with
`log √(2π)` rounded to `2^-80`, against the cells of the exponential.
-/

namespace AsIfReal.NormPdf
open AsIf AsIf.Exp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real Softsign
open AsIf.Exp2 (entry)
open AsIf.NormPdf (expo Far halfSq invS2p L160 L80)
open AsIfReal.Erf (Fit mul_fit mul_pair parts_of pair_word scaled_nearest ok_norm exp_parts small_rate mul_le_abs)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-! ### `log √(2π)` -/

/-- `-log (8π/25)`, in units of `2^-110`. -/
def V : ℤ := -6874085265235634506729271697427

/-- The series of `-log (1-x)` at `x = 1 - 8π/25`, at both ends of the bound on `π`. -/
theorem series_ends : ∀ s ∈ [(-1 : ℤ), 1], |(∑ i ∈ Finset.range 16,
    (1 - 8*((AsIf.Sincos.pi100 + s : ℤ) : ℚ)/(25*2^100))^(i+1)/(i+1)) - (V : ℚ)/2^110| ≤ 1/2^100 := by
  decide +kernel

theorem log_series {x s : ℝ} (h0 : |x| ≤ 1/128) (hs : |(∑ i ∈ Finset.range 16, x^(i+1)/(i+1)) - s| ≤ 1/2^100) :
    |log (1-x) + s| ≤ 1/2^99 := by
  have h := abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 16
  have e : |x|^(16+1)/(1-|x|) ≤ 1/2^100 := by
    calc |x|^(16+1)/(1-|x|) ≤ (1/128:ℝ)^(16+1)/(127/128) := by gcongr; linarith
      _ ≤ _ := by norm_num
  generalize ∑ i ∈ Finset.range 16, x^(i+1)/(i+1) = S at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, hs.1, hs.2]

/-- **`log √(2π)` to `2^-95`**, from `log 2`, `log (200/256)` and the bound on `π`. -/
theorem const_near : |log (√(2*π)) - (L160 : ℝ)/2^160| ≤ 1/2^95 := by
  have p := abs_le.mp pi_near
  have l2 := abs_le.mp Log.ln2_near
  have t := Log.table_near (j := 18) (by norm_num)
  rw [show AsIf.Log2.reciprocals.getD 18 0 = 200 by decide,
    show Log.lnTable.getD 18 0 = 312932325962286164443686730944 by decide] at t
  have t := abs_le.mp t
  have q : (piQ : ℝ) = (AsIf.Sincos.pi100 : ℝ)/2^100 := by unfold piQ; push_cast; ring
  rw [q] at p
  have cast (s : ℤ) (hs : s ∈ [(-1 : ℤ), 1]) : |(∑ i ∈ Finset.range 16,
      (1 - 8*((AsIf.Sincos.pi100 + s : ℤ) : ℝ)/(25*2^100))^(i+1)/(i+1)) - (V : ℝ)/2^110| ≤ 1/2^100 := by
    have := (Rat.cast_le (K := ℝ)).mpr (series_ends s hs)
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_intCast, Rat.cast_one, Rat.cast_ofNat] at this
    exact this
  have b1 := abs_le.mp (log_series (by norm_num [AsIf.Sincos.pi100, abs_le]) (cast (-1) (by simp)))
  have b2 := abs_le.mp (log_series (by norm_num [AsIf.Sincos.pi100, abs_le]) (cast 1 (by simp)))
  rw [sub_sub_cancel] at b1 b2
  have m1 : log (8*((AsIf.Sincos.pi100 + -1 : ℤ) : ℝ)/(25*2^100)) ≤ log (8*π/25) := by
    apply log_le_log (by norm_num [AsIf.Sincos.pi100])
    push_cast
    linarith
  have m2 : log (8*π/25) ≤ log (8*((AsIf.Sincos.pi100 + 1 : ℤ) : ℝ)/(25*2^100)) := by
    apply log_le_log (by positivity)
    push_cast
    linarith
  have split : log (√(2*π)) = (3*log 2 + log (((200:ℕ):ℝ)/256) + log (8*π/25))/2 := by
    rw [log_sqrt (by positivity)]
    have e : 2*π = 2^3*((((200:ℕ):ℝ)/256)*(8*π/25)) := by push_cast; ring
    rw [e, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
    push_cast; ring
  have n : (L160:ℝ)/2^160 = (3*(Log.ln2:ℝ) - 312932325962286164443686730944)/2^101 - (V:ℝ)/2^111 := by
    unfold Log.ln2 V L160; norm_num
  rw [split, n, abs_le]
  push_cast at t
  constructor <;> linarith [l2.1, l2.2, t.1, t.2, b1.1, b1.2, b2.1, b2.2]

theorem L80_near : |(L80:ℝ)/2^80 - (L160:ℝ)/2^160| ≤ 1/2^81 := by
  unfold L80 L160; rw [abs_le]; constructor <;> norm_num

/-! ### The pair `1/√(2π)` -/

theorem inv_ok : Ok invS2p :=
  ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel,
    by unfold real; exact natAbs_real (by decide +kernel)⟩

theorem inv_real : dv invS2p = 13386282/2^25 - 12762267/2^50 := by
  have h : val invS2p.hi = 13386282*2^124 := by decide +kernel
  have l : val invS2p.lo = -(12762267*2^99) := by decide +kernel
  unfold dv real
  rw [h, l]
  push_cast
  norm_num

theorem sqrt_range : 1 ≤ √(2*π) ∧ √(2*π) ≤ 4 := by
  have p3 := pi_gt_three
  have p4 := pi_le_four
  constructor
  · rw [show (1:ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  · rw [show (4:ℝ) = √(4^2) from (Real.sqrt_sq (by norm_num)).symm]; exact Real.sqrt_le_sqrt (by linarith)

theorem inv_near : |dv invS2p - 1/√(2*π)| ≤ (1/4)/2^48*(1/√(2*π)) := by
  rw [inv_real]
  have p := abs_le.mp pi_near
  have q : (piQ : ℝ) = (AsIf.Sincos.pi100 : ℝ)/2^100 := by unfold piQ; push_cast; ring
  rw [q] at p
  have s0 : 0 < √(2*π) := by positivity
  have ss : √(2*π)^2 = 2*π := sq_sqrt (by positivity)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 13386282/2^25 - 12762267/2^50 := ⟨_, rfl⟩
  rw [← hv]
  have v0 : 0 < v := by rw [hv]; norm_num
  have c1 : v^2*(2*((AsIf.Sincos.pi100:ℝ)/2^100 + 1/2^100)) ≤ (1+1/2^50)^2 := by
    rw [hv]; norm_num [AsIf.Sincos.pi100]
  have c2 : (1-1/2^50)^2 ≤ v^2*(2*((AsIf.Sincos.pi100:ℝ)/2^100 - 1/2^100)) := by
    rw [hv]; norm_num [AsIf.Sincos.pi100]
  have v2 : 0 ≤ v^2 := sq_nonneg v
  have d1 : v^2*(2*π) ≤ v^2*(2*((AsIf.Sincos.pi100:ℝ)/2^100 + 1/2^100)) :=
    mul_le_mul_of_nonneg_left (by linarith [p.2]) v2
  have d2 : v^2*(2*((AsIf.Sincos.pi100:ℝ)/2^100 - 1/2^100)) ≤ v^2*(2*π) :=
    mul_le_mul_of_nonneg_left (by linarith [p.1]) v2
  have sq : (v*√(2*π))^2 = v^2*(2*π) := by rw [mul_pow, ss]
  have w0 : 0 < v*√(2*π) := mul_pos v0 s0
  have a1 : v*√(2*π) ≤ 1 + 1/2^50 := by
    rw [← Real.sqrt_sq w0.le, ← Real.sqrt_sq (show (0:ℝ) ≤ 1 + 1/2^50 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have a2 : 1 - 1/2^50 ≤ v*√(2*π) := by
    rw [← Real.sqrt_sq w0.le, ← Real.sqrt_sq (show (0:ℝ) ≤ 1 - 1/2^50 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have e : v - 1/√(2*π) = (v*√(2*π) - 1)*(1/√(2*π)) := by field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/√(2*π))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [abs_le]; constructor <;> linarith

theorem inv_range : 1/2^10 ≤ 1/√(2*π) ∧ 1/√(2*π) ≤ 197/100 := by
  obtain ⟨s1, s2⟩ := sqrt_range
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- The density is the exponential of `X = -x^2/2 - log √(2π)`. -/
theorem density (t : ℝ) : 1/√(2*π)*exp (-(t^2/2)) = exp (-t^2/2 - log (√(2*π))) := by
  rw [exp_sub, exp_log (by positivity), neg_div]; ring

/-! ### The arithmetic -/

/-- `-a^2/2` is exact for `a ≥ 2^-14`. -/
theorem half_valid {a : W} {g m e : ℕ} (hg : g ≤ 37) (fa : finite a) (r : real a = m/2^g) (a0 : 1/2^14 ≤ real a)
    (e7 : e ≤ 7) (h : real a^2/2 ≤ 2^e*(1-1/2^24)) : Valid (halfSq a) e ∧ dv (halfSq a) = -(real a^2/2) := by
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) e7
  have a00 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have sq : 1/2^28 ≤ real a^2 := by nlinarith
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [← pow_two, abs_of_nonneg (by positivity)]; norm_num at *; linarith)
  obtain ⟨o, ev⟩ := Asin.prod_ok fa fa f2 (le_trans (by norm_num) a0) (le_trans (by norm_num) a0)
  unfold halfSq
  generalize asif_df_2prod a a = q at *
  have os := o.small
  have qp := parts_of o
  have d : dv q = real q.hi + real q.lo := rfl
  have sum : val q.hi + val q.lo = 2*((m:ℤ)^2*2^(148-2*g)) := by
    have d : ((val q.hi + val q.lo : ℤ) : ℝ) = 2*((m:ℝ)^2*2^(148-2*g)) := by
      have : dv q*2^149 = ((val q.hi + val q.lo : ℤ) : ℝ) := by unfold dv real; push_cast; field_simp
      rw [← this, ev, r, show (2:ℝ)^149 = 2*(2^(148-2*g)*(2^g*2^g)) by
        rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; omega]
      field_simp
    exact_mod_cast d
  rw [← pow_two] at ev
  have h0 : 1/2^30 ≤ real q.hi := by
    rw [show |dv q| = dv q from abs_of_pos (by rw [ev]; positivity), ev] at qp
    have l := abs_le.mp qp.2
    rw [ev] at d
    norm_num at *; linarith
  have E1 : 2 ∣ val q.hi := by
    refine Normcdf.even_big o.hi ?_
    have h : ((2^24 : ℤ) : ℝ) ≤ val q.hi := by
      unfold real at h0; rw [le_div_iff₀ (by positivity)] at h0
      push_cast; exact le_trans (by norm_num) h0
    have h : (2^24 : ℤ) ≤ val q.hi := by exact_mod_cast h
    omega
  have E2 : 2 ∣ val q.lo := by omega
  have c : cond true (fneg 0x3f000000#32) 0x3f000000#32 = fneg 0x3f000000#32 := rfl
  obtain ⟨f1, e1⟩ := Normcdf.half_exact true o.hi E1
  obtain ⟨f2, e2⟩ := Normcdf.half_exact true o.lo E2
  rw [c] at f1 e1 f2 e2
  generalize fmul (fneg 0x3f000000#32) q.hi = u at *
  generalize fmul (fneg 0x3f000000#32) q.lo = v at *
  simp only [Normcdf.half, Bool.cond_true] at e1 e2
  have n (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
  refine ⟨⟨f1, f2, ?_, e7, ?_⟩, ?_⟩
  · have s : |real v| ≤ 1/2^24 * |real u| := by
      rw [e1, e2, abs_mul, abs_mul]; norm_num [-abs_nonneg] at *; linarith
    dsimp only
    rw [n, n, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity)] at s
    rw [mul_comm]
    exact_mod_cast s
  · have s : |real u| ≤ 2^e := by
      have q0 : |real q.hi| = real q.hi := abs_of_pos (by linarith)
      rw [q0] at os
      have l := abs_le.mp os
      rw [e1, abs_mul, q0, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have k : real q.hi*(1-1/2^24) ≤ 2*2^e*(1-1/2^24) := by norm_num at *; linarith
      have k := le_of_mul_le_mul_right k (by norm_num)
      linarith
    dsimp only
    rw [n, div_le_iff₀ (by positivity), ← pow_add, add_comm] at s
    exact_mod_cast s
  · change real u + real v = _
    rw [e1, e2, ← ev, d]; ring

/-- The product with `v`, after the exponential, and the scaling. -/
theorem product {v a : DF} {e : ℕ} {y η : ℝ} (va : Valid a e) (ov : Ok v) (hv : |dv v - y| ≤ η/2^48*y)
    (_ : 0 ≤ η) (η1 : η ≤ 2^10) (y0 : 1/2^10 ≤ y) (y1 : y ≤ 197/100) :
    (∀ k : W, -2^30 ≤ k.toInt → k.toInt ≤ 2^30 → Nearest (dv (asif_df_mul (asif_exp_df_scaled a).1 v)*(2:ℝ)^k.toInt)
      (asif_mc_scale_df_pow2 (asif_df_mul (asif_exp_df_scaled a).1 v) k)) ∧
    |dv (asif_df_mul (asif_exp_df_scaled a).1 v)*(2:ℝ)^(asif_exp_df_scaled a).2.toInt - y*exp (dv a)| ≤
      (η+24+5*2^e)/2^48*(y*exp (dv a)) ∧ (asif_exp_df_scaled a).2.toInt.natAbs ≤ 512 := by
  have core := exp_parts va rfl
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) va.top
  have t0 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  generalize asif_exp_df_scaled a = r at *
  obtain ⟨w, k⟩ := r
  dsimp only at core ⊢
  obtain ⟨pw, k1, ew, g0, g1⟩ := core
  change |dv w - _| ≤ _ at ew
  have ow : Ok w := ok_norm pw
  obtain ⟨G, hG⟩ : ∃ G, G = exp (dv a)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  have xG : exp (dv a) = G*2^k.toInt := by
    rw [hG, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  rw [← hG] at ew g0 g1
  rw [xG]
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  generalize (2:ℝ)^e = t at *
  have ew' : |dv w - G| ≤ 1/2^20*G := ew.trans (small_rate (by norm_num at t7 ⊢; linarith) (by linarith))
  have wv := abs_le.mp ew'
  have vv := abs_le.mp (hv.trans (small_rate (η1.trans (by norm_num)) (le_trans (by norm_num) y0)))
  have G0 : 0 < G := by linarith
  have y00 : 0 < y := lt_of_lt_of_le (by norm_num) y0
  have v0 : 0 < dv v := by norm_num at *; linarith
  have w0 : 0 < dv w := by norm_num at *; linarith
  have pv := parts_of ov
  have pw' := parts_of ow
  rw [abs_of_pos v0] at pv
  rw [abs_of_pos w0] at pw'
  have hv1 : |real v.hi| ≤ (1+1/2^19)*y := by norm_num at *; linarith
  have hw1 : |real w.hi| ≤ (1+1/2^19)*G := by norm_num at *; linarith
  have hv2 : 1/2*y ≤ |real v.hi| := by
    have := ov.small
    have := abs_add_le (real v.hi) (real v.lo)
    change |dv v| ≤ _ at this
    rw [abs_of_pos v0] at this
    norm_num at *; linarith
  have hw2 : 1/2*G ≤ |real w.hi| := by
    have := ow.small
    have := abs_add_le (real w.hi) (real w.lo)
    change |dv w| ≤ _ at this
    rw [abs_of_pos w0] at this
    norm_num at *; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = y*G := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have Z1 : 98/100/2^10 ≤ Z := by
    rw [hZ]; calc (98:ℝ)/100/2^10 = 1/2^10*0.98 := by norm_num
      _ ≤ y*G := mul_le_mul y0 g0 (by norm_num) y00.le
  have Z2 : Z ≤ 398/100 := by
    rw [hZ]; calc y*G ≤ 197/100*2.02 := mul_le_mul y1 g1 G0.le (by norm_num)
      _ ≤ _ := by norm_num
  have P1 : |real w.hi| * |real v.hi| ≤ (1+1/2^17)*Z := by
    calc |real w.hi| * |real v.hi| ≤ ((1+1/2^19)*G)*((1+1/2^19)*y) :=
          mul_le_mul hw1 hv1 (abs_nonneg _) (by positivity)
      _ = (1+1/2^19)^2*Z := by rw [hZ]; ring
      _ ≤ _ := by gcongr; norm_num
  have P2 : 1/4*Z ≤ |real w.hi| * |real v.hi| := by
    calc 1/4*Z = (1/2*G)*(1/2*y) := by rw [hZ]; ring
      _ ≤ _ := mul_le_mul hw2 hv2 (by positivity) (abs_nonneg _)
  have l1 : (1:ℝ)/2^60 ≤ |real w.hi| * |real v.hi| := by norm_num [-abs_mul] at *; linarith
  have l2 : |real w.hi| * |real v.hi| ≤ (2:ℝ)^60 := by norm_num [-abs_mul] at *; linarith
  obtain ⟨-, em⟩ := mul_fit (AsIfReal.Erf.Ok.fit ow) (AsIfReal.Erf.Ok.fit ov) l1 l2
  obtain ⟨z, pr⟩ := mul_pair (AsIfReal.Erf.Ok.fit ow) (AsIfReal.Erf.Ok.fit ov) l1 l2 (by
    rw [abs_mul]; have : 0 ≤ |real w.hi| * |real v.hi| := by positivity
    linarith)
  have a1 : |(dv v - y)*dv w| ≤ (η+1/100)/2^48*Z := by
    have : |dv w| ≤ (1+1/2^20)*G := by rw [abs_of_pos w0]; linarith
    calc |(dv v - y)*dv w| ≤ η/2^48*y*((1+1/2^20)*G) := mul_le_abs hv this
      _ = (η+η/2^20)/2^48*Z := by rw [hZ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num at η1 ⊢; linarith)
          (by positivity)) Z0.le
  have a2 : |y*(dv w - G)| ≤ (17+5*t)/2^48*Z := by
    calc |y*(dv w - G)| ≤ y*((17+5*t)/2^48*G) := by
          rw [abs_mul, abs_of_pos y00]; exact mul_le_mul_of_nonneg_left ew y00.le
      _ = _ := by rw [hZ]; ring
  have a3 : |dv (asif_df_mul w v) - dv w*dv v| ≤ 607/100/2^48*Z := by
    refine em.trans ?_
    calc (6+1/2^4)/2^48*(|real w.hi| * |real v.hi|) ≤ (6+1/2^4)/2^48*((1+1/2^17)*Z) := by gcongr
      _ = (6+1/2^4)/2^48*(1+1/2^17)*Z := by ring
      _ ≤ _ := by gcongr; norm_num
  have err : |dv (asif_df_mul w v) - Z| ≤ (η+24+5*t)/2^48*Z := by
    have s1 := abs_add_le ((dv v - y)*dv w) (y*(dv w - G))
    have s2 := abs_add_le (dv (asif_df_mul w v) - dv w*dv v) ((dv v - y)*dv w + y*(dv w - G))
    rw [show dv (asif_df_mul w v) - dv w*dv v + ((dv v - y)*dv w + y*(dv w - G)) = dv (asif_df_mul w v) - Z by
      rw [hZ]; ring] at s2
    have split1 : (17+5*t)/2^48*Z = 17/2^48*Z + 5/2^48*(t*Z) := by ring
    have split2 : (η+24+5*t)/2^48*Z = 1/2^48*(η*Z) + 24/2^48*Z + 5/2^48*(t*Z) := by ring
    have split3 : (η+1/100)/2^48*Z = 1/2^48*(η*Z) + 1/100/2^48*Z := by ring
    rw [split1] at a2
    rw [split3] at a1
    rw [split2]
    generalize t*Z = tZ at *
    generalize η*Z = ηZ at *
    clear em hv ew ew' xG hG vv
    norm_num [-abs_mul] at *; linarith
  have crude : |dv (asif_df_mul w v) - Z| ≤ 1/2^20*Z :=
    err.trans (small_rate (by norm_num at t7 η1 ⊢; linarith) Z0.le)
  have cv := abs_le.mp crude
  have pair := pair_word pr (by norm_num at *; linarith)
  have big : 1/2^20 ≤ dv (asif_df_mul w v) := by norm_num at *; linarith
  have top : dv (asif_df_mul w v) ≤ 4 := by norm_num at *; linarith
  refine ⟨fun k l h => ?_, ?_, k1⟩
  · exact scaled_nearest pair (le_trans (by norm_num) big) top l h
  · rw [← mul_assoc, ← hZ, ← sub_mul, abs_mul, abs_of_pos K0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right err K0.le

/-! ### From the cells to the rounded result -/

/-- The error relative to the binade of cell `c`. -/
theorem near_cell {X q : ℝ} {r : DF} {k : W} (c : ℤ) (err : |dv r*(2:ℝ)^k.toInt - exp X| ≤ q*exp X) :
    |dv r*(2:ℝ)^(k.toInt - c/32) - fraction c X| ≤ q*fraction c X := by
  have s := exp_split c X
  have P : (0:ℝ) < 2^(-(c/32)) := by positivity
  have w : exp X*(2:ℝ)^(-(c/32)) = fraction c X := by
    rw [s, mul_comm, ← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
  have u : dv r*(2:ℝ)^k.toInt*(2:ℝ)^(-(c/32)) = dv r*(2:ℝ)^(k.toInt - c/32) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), sub_eq_add_neg]
  rw [← w, ← u, ← sub_mul, abs_mul, abs_of_pos P, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right err P.le

/-- If the computed value and the exact one lie between the same midpoints, the result is correct. -/
theorem nearest_of {X : ℝ} {e : ℕ} {r : DF} {k : W} (he : e ≤ 7) {c : ℤ}
    (inside : Inside (X - (2*c+1)*(log 2/64))) (N : Nearest (dv r*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 r k))
    (err : |dv r*(2:ℝ)^k.toInt - exp X| ≤ (1/4+24+5*2^e)/2^48*exp X)
    (sides : ∀ z : ℤ, z % 2 = 1 → SameSide (dv r*(2:ℝ)^(k.toInt - c/32)) (fraction c X) (z*half (c/32)) z) :
    Nearest (exp X) (asif_mc_scale_df_pow2 r k) := by
  have near := near_cell c err
  have range := fraction_range inside
  have t : ((1:ℝ)/4+24+5*2^e)/2^48 ≤ 1/2^38 := by
    have : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
    calc ((1:ℝ)/4+24+5*2^e)/2^48 ≤ (1/4+24+5*2^7)/2^48 := by gcongr
      _ ≤ _ := by norm_num
  have e1 : dv r*(2:ℝ)^k.toInt = 2^(c/32)*(dv r*(2:ℝ)^(k.toInt - c/32)) := by
    rw [mul_left_comm, ← zpow_add₀ (by norm_num)]; congr 2; ring
  rw [e1] at N
  rw [exp_split c X]
  generalize dv r*(2:ℝ)^(k.toInt - c/32) = U at *
  generalize fraction c X = w at *
  generalize ((1:ℝ)/4+24+5*2^e)/2^48 = q at *
  have : q*w ≤ 1/2^38*3 := by gcongr <;> linarith [range.1, range.2]
  have n1 : (1:ℝ) - 1/2^26 ≤ 1 - 1/2^28 - 1/2^38*3 := by norm_num
  have n2 : (2:ℝ)*(1 + 1/2^27) + 1/2^38*3 ≤ 2*(1 + 1/2^26) := by norm_num
  have a := abs_le.mp near
  exact nearest_of_sides N (by linarith [a.1, range.1]) (by linarith [a.2, range.2])
    (by linarith [range.1]) (by linarith [range.2]) sides

/-- **From a sweep**, with the margin of `AsIf.NormPdf.Far`. -/
theorem sides_far {c Y : ℤ} {e : ℕ} {X U : ℝ} (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56)
    (far : ∀ z : ℤ, z % 2 = 1 → entry (2*(c%32).toNat+1)*((104 + 21*2^e)*2^398) ≤
      ((entry (2*(c%32).toNat+1) : ℤ)*Poly.eval taylor Y - z*2^gapOf (c/32)).natAbs)
    (err : |U - fraction c X| ≤ (1/4 + 24 + 5*2^e)/2^48*fraction c X) (z : ℤ) (hz : z % 2 = 1) :
    SameSide U (fraction c X) (z*half (c/32)) z := by
  have Tn := taylor_near rfl hY
  have C := exp_close inside near (by norm_num)
  have both : |(Poly.eval taylor Y : ℝ)/2^448 - exp (X - (2*c+1)*(log 2/64))| ≤ 0.75/2^48 :=
    join_near Tn C (by norm_num)
  have F := fraction_near inside (by norm_num) both
  have far := far z hz
  have far : (entry (2*(c%32).toNat+1) : ℝ)*((104 + 21*2^e)*2^398) ≤
      |(entry (2*(c%32).toNat+1) : ℝ)*(Poly.eval taylor Y : ℝ) - z*2^gapOf (c/32)| := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2^398 := ⟨_, rfl⟩
    have cN : (N:ℝ) = 2^398 := by rw [hN, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hN] at far
    rw [← cN]
    have := (Nat.cast_le (α := ℝ)).mpr far
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    push_cast at this
    exact this
  obtain ⟨-, l2, l3⟩ := lead_near c
  rw [half_eq]
  generalize (Poly.eval taylor Y : ℝ) = P at *
  generalize fraction c X = W at *
  have sep : (entry (2*(c%32).toNat+1) : ℝ)/2^100*((104 + 21*2^e)/2^50) ≤
      |(entry (2*(c%32).toNat+1) : ℝ)/2^100*(P/2^448) - z*((2:ℝ)^gapOf (c/32)/2^548)| := by
    have S : (0:ℝ) < 2^548 := by positivity
    rw [show (entry (2*(c%32).toNat+1) : ℝ)/2^100*(P/2^448) - z*((2:ℝ)^gapOf (c/32)/2^548) =
      ((entry (2*(c%32).toNat+1) : ℝ)*P - z*2^gapOf (c/32))/2^548 by
        rw [pow_split (a := 100) (b := 448) (c := 548) rfl]; field_simp, abs_div, abs_of_pos S, le_div_iff₀ S]
    refine le_trans (le_of_eq ?_) far
    rw [show (2:ℝ)^548 = 2^100*(2^50*2^398) by rw [← pow_add, ← pow_add]]; field_simp
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = E at *
  generalize P/2^448 = T at *
  generalize (z:ℝ)*((2:ℝ)^gapOf (c/32)/2^548) = m at *
  have e0 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  generalize (2:ℝ)^e = p at *
  have E0 : 0 < E := by linarith
  have W1 : W ≤ 1.012*E := by
    have t : T ≤ 1.0112 := by
      have := (abs_le.mp both).2
      have := (exp_inside inside).2
      have n : (0.75:ℝ)/2^48 ≤ 0.0001 := by norm_num
      linarith
    have := (abs_le.mp F).2
    have n : (1.1:ℝ)*(0.75/2^48) ≤ 0.0008 := by norm_num
    have a := mul_le_mul_of_nonneg_left t E0.le
    have b := mul_le_mul_of_nonneg_left n E0.le
    linarith
  have err : |U - W| ≤ E*((24.56 + 5.06*p)/2^48) := by
    refine err.trans ?_
    calc (1/4 + 24 + 5*p)/2^48*W ≤ (1/4 + 24 + 5*p)/2^48*(1.012*E) := by gcongr
      _ = E*((24.25*1.012 + 5*1.012*p)/2^48) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have room : E*((24.56 + 5.06*p)/2^48) + E*(1.1*(0.75/2^48)) < E*((104 + 21*p)/2^50) := by
    rw [← mul_add]
    apply mul_lt_mul_of_pos_left _ E0
    have : (24.56 + 5.06*p)/2^48 + 1.1*(0.75/2^48) = (101.54 + 20.24*p)/2^50 := by norm_num; ring
    rw [this]; gcongr <;> norm_num
  have err := abs_le.mp err
  have F := abs_le.mp F
  rcases le_total 0 (E*T - m) with pos | neg
  · rw [abs_of_nonneg pos] at sep
    left; constructor <;> linarith [err.1, F.1]
  · rw [abs_of_nonpos neg] at sep
    right; left; constructor <;> linarith [err.2, F.2]

set_option exponentiation.threshold 400 in
/-- **An input that a sweep clears.** -/
theorem of_far {X : ℝ} {e : ℕ} {r : DF} {k : W} (he : e ≤ 7)
    (N : Nearest (dv r*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 r k))
    (err : |dv r*(2:ℝ)^k.toInt - exp X| ≤ (1/4+24+5*2^e)/2^48*exp X) (hX : |X| ≤ 128) {E m : ℕ}
    (hE : |X - (expo E m : ℝ)/2^80| ≤ 1/2^60) (far : Far e E m) : Nearest (exp X) (asif_mc_scale_df_pow2 r k) := by
  obtain ⟨c, c1, c2, far⟩ := far
  obtain ⟨L1, L2, L3⟩ := LN_near
  have l := ln2_bounds
  have Y : ((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80 = (expo E m : ℝ)/2^80 - (2*c+1)*((LN:ℝ)/2^80) := by
    push_cast; ring
  have size : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ (LN:ℝ)/2^80 := by
    have a : |expo E m - (2*c+1)*LN| ≤ (LN : ℤ) := by rw [abs_le]; constructor <;> linarith
    have a : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)| ≤ (LN : ℝ) := by exact_mod_cast a
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    gcongr
  have n1 : (1:ℝ)/2^80 ≤ 1/2^30 := by norm_num
  have n2 : (0.6932:ℝ)/64 + 1/2^30 ≤ 0.010832 := by norm_num
  have size' : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ 0.010832 := by linarith [l.2]
  have step : |X - (expo E m : ℝ)/2^80| ≤ 1.01/2^57 := hE.trans (by norm_num)
  have near := centre (c := c) hX step (by norm_num) L1 L2 (by rw [← Y]; linarith)
  rw [← Y] at near
  have near : |((expo E m - (2*c+1)*LN : ℤ) : ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56 :=
    near.trans (by norm_num)
  have inside : Inside (X - (2*c+1)*(log 2/64)) := by
    have n3 : (1:ℝ)/2^56 + 1/2^80 ≤ 1/2^29 := by norm_num
    unfold Inside
    rw [abs_le] at *
    constructor <;> linarith [near.1, near.2, size.1, size.2]
  exact nearest_of he inside N err (sides_far inside size' near far (near_cell c err))

/-- **A skipped input**, checked on its own. -/
theorem of_point {X : ℝ} {e : ℕ} {r : DF} {k : W} (he : e ≤ 7)
    (N : Nearest (dv r*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 r k))
    (err : |dv r*(2:ℝ)^k.toInt - exp X| ≤ (1/4+24+5*2^e)/2^48*exp X) (hX : |X| ≤ 128)
    {base g : ℕ} {s c n : ℤ} (scale : |X - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90)
    (cell : inCell (offset base g s c) = true) (hk : k.toInt = n/64)
    (ok : pairOk (precise base g s c) (c/32) n r.hi r.lo = true) : Nearest (exp X) (asif_mc_scale_df_pow2 r k) := by
  obtain ⟨inside, -, near⟩ := point_near hX scale cell
  have sides := sides_of_point near ok
  rw [← hk] at sides
  exact nearest_of he inside N err sides

/-! ### The inputs -/

theorem half_sq {a : W} {g m : ℕ} (ra : real a = m/2^g) (hg : 2*g ≤ 159) :
    real a^2/2 = ((m*m*2^(159-2*g) : ℕ) : ℝ)/2^160 := by
  rw [ra, show (2:ℝ)^160 = 2^(159-2*g)*(2*(2^g*2^g)) by
    rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega]
  push_cast; field_simp

theorem scaled_near {a : W} {g m : ℕ} (ra : real a = m/2^g) (hg : 2*g ≤ 159) :
    |(-real a^2/2 - log (√(2*π))) - (AsIf.NormPdf.scaled g m : ℝ)*((1*2^(60-60) : ℕ) : ℝ)/2^160| ≤ 1/2^90 := by
  have e : (AsIf.NormPdf.scaled g m : ℝ)*((1*2^(60-60) : ℕ) : ℝ)/2^160 = -(real a^2/2) - (L160:ℝ)/2^160 := by
    rw [half_sq ra hg]; unfold AsIf.NormPdf.scaled; push_cast; ring
  rw [e, show -real a^2/2 - log (√(2*π)) - (-(real a^2/2) - (L160:ℝ)/2^160) =
    -(log (√(2*π)) - (L160:ℝ)/2^160) by ring, abs_neg]
  exact const_near.trans (by norm_num)

theorem expo_near {a : W} {g m : ℕ} (ra : real a = m/2^g) (hg : 2*g ≤ 79) :
    |(-real a^2/2 - log (√(2*π))) - (expo (79-2*g) m : ℝ)/2^80| ≤ 1/2^60 := by
  have e : (expo (79-2*g) m : ℝ)/2^80 = -(real a^2/2) - (L80:ℝ)/2^80 := by
    rw [ra, show (2:ℝ)^80 = 2^(79-2*g)*(2*(2^g*2^g)) by
      rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega]
    unfold expo; push_cast; field_simp
  rw [e, show -real a^2/2 - log (√(2*π)) - (-(real a^2/2) - (L80:ℝ)/2^80) =
    -(log (√(2*π)) - (L160:ℝ)/2^160) + ((L80:ℝ)/2^80 - (L160:ℝ)/2^160) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have := const_near
  have := L80_near
  have n : (1:ℝ)/2^95 + 1/2^81 ≤ 1/2^60 := by norm_num
  linarith

/-- `|X| ≤ 128` for `a < 14.5`. -/
theorem size_of {a : W} (a0 : 0 ≤ real a) (a1 : real a < 29/2) : |-real a^2/2 - log (√(2*π))| ≤ 128 := by
  have cn := abs_le.mp const_near
  have l1 : (L160:ℝ)/2^160 ≤ 0.92 := by unfold L160; norm_num
  have l0 : 0 ≤ (L160:ℝ)/2^160 := by unfold L160; norm_num
  have s2 : real a^2 < 211 := by nlinarith
  have s0 := sq_nonneg (real a)
  rw [abs_le]; constructor <;> nlinarith

set_option maxRecDepth 100000 in
/-- A hard input: the table holds the right result. -/
theorem nearest_hard {a y : W} (ok : AsIf.NormPdf.hardOk a y = true) :
    Nearest (exp (-real a^2/2 - log (√(2*π)))) y := by
  unfold AsIf.NormPdf.hardOk at ok
  extract_lets g m s c P K at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, a1⟩, a2⟩, sq⟩, cell⟩, top⟩, pos⟩, k1⟩, k2⟩, lo⟩, hi⟩ := ok
  have ra := (ExpNegSq.word_pos (by omega) a2).1
  change real a = (m : ℝ)/2^g at ra
  have scale := scaled_near ra (by omega)
  change |_ - (s:ℝ)*_/2^160| ≤ _ at scale
  have hX : |-real a^2/2 - log (√(2*π))| ≤ 128 := by
    have cn := abs_le.mp const_near
    have l1 : (L160:ℝ)/2^160 ≤ 0.92 := by unfold L160; norm_num
    have l0 : 0 ≤ (L160:ℝ)/2^160 := by unfold L160; norm_num
    have q : ((m*m*2^(159-2*g) : ℕ) : ℝ) ≤ ((127*2^160 : ℕ) : ℝ) := by exact_mod_cast sq
    have h := half_sq ra (by omega)
    push_cast at q
    rw [← sub_nonneg] at q
    have e : real a^2/2 ≤ 127 := by
      rw [h, div_le_iff₀ (by positivity)]; push_cast; linarith
    have s0 := sq_nonneg (real a)
    rw [abs_le]; constructor <;> linarith
  have near : |(P:ℝ)/(3628800*2^1700) - fraction c (-real a^2/2 - log (√(2*π)))| ≤ 1/2^86 :=
    (point_near hX scale cell).2.2
  have near := abs_le.mp near
  have split (i : ℕ) : (((mid i : ℤ)*units (1550-K).toNat : ℤ) : ℝ) =
      cut i*(2:ℝ)^(-K)*(3628800*2^1700) := by
    have e : (2:ℝ)^(1550 - K).toNat = 2^1550*(2:ℝ)^(-K) :=
      split_power (by push_cast; ring) (by omega)
    unfold units cut
    push_cast
    rw [e, pow_split (a := 1550) (b := 150) (c := 1700) rfl]
    generalize (2:ℝ)^1550 = B
    field_simp
  have eD := margin_real
  have N0 : (0:ℝ) < 3628800*2^1700 := by positivity
  have eP : (P:ℝ) = (P:ℝ)/(3628800*2^1700)*(3628800*2^1700) := by field_simp
  have lo : (((mid (y.toNat-1) : ℤ)*units (1550-K).toNat : ℤ) : ℝ) + (units 1615 : ℤ) < (P:ℝ) := by
    exact_mod_cast lo
  have hi : (P:ℝ) + (units 1615 : ℤ) < (((mid y.toNat : ℤ)*units (1550-K).toNat : ℤ) : ℝ) := by
    exact_mod_cast hi
  rw [split, eD, eP, ← add_mul] at lo hi
  clear eP eD split
  generalize (P:ℝ)/(3628800*2^1700) = p at *
  generalize (3628800:ℝ)*2^1700 = N at *
  have lo := lt_of_mul_lt_mul_right lo N0.le
  have hi := lt_of_mul_lt_mul_right hi N0.le
  have n1 : (1:ℝ)/2^86 < 1/2^85 := by norm_num
  have two (i : ℕ) : cut i = 2^K*(cut i*(2:ℝ)^(-K)) := by
    rw [mul_left_comm, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have K0 : (0:ℝ) < 2^K := by positivity
  rw [exp_split c (-real a^2/2 - log (√(2*π)))]
  refine nearest_between top pos ?_ ?_
  · rw [two]; exact mul_lt_mul_of_pos_left (by linarith [near.1]) K0
  · rw [two y.toNat]; exact mul_lt_mul_of_pos_left (by linarith [near.2]) K0

/-- What the runs provide. -/
def Cover : Prop := ∀ g m : ℕ, 20 ≤ g → g ≤ 37 → 2^23 ≤ m → m < 2^24 → (g = 20 → m < 0xE80000) →
  AsIf.NormPdf.Located g m

/-- **An input of the arithmetic**, not in the table. -/
theorem nearest_main (loc : Cover) {a : W} (lo : 0x38800000 ≤ a.toNat) (hi : a.toNat < 0x41680000)
    (soft : a ∉ AsIf.NormPdf.hardWords) : Nearest (exp (-real a^2/2 - log (√(2*π)))) (AsIf.NormPdf.main a) := by
  obtain ⟨ra, wa⟩ := ExpNegSq.word_pos (a := a) (by omega) (by omega)
  have g1 : 20 ≤ 150 - a.toNat/2^23 := by omega
  have g2 : 150 - a.toNat/2^23 ≤ 37 := by omega
  have m1 : 2^23 ≤ 2^23 + a.toNat % 2^23 := by omega
  have m2 : 2^23 + a.toNat % 2^23 < 2^24 := by omega
  have top : 150 - a.toNat/2^23 = 20 → 2^23 + a.toNat % 2^23 < 0xE80000 := by omega
  have fa : finite a := by show a.toNat % F.sign < F.inf; rw [F_sign, F_inf]; omega
  generalize 150 - a.toNat/2^23 = g at ra wa g1 g2 top
  generalize 2^23 + a.toNat % 2^23 = m at ra wa m1 m2 top
  obtain ⟨r, sw, pts, rg, rlo, rhi, re, fit⟩ := loc g m g1 g2 m1 m2 top
  have a0 : 1/2^14 ≤ real a := by
    have : 2^g ≤ m*2^14 := by
      calc 2^g ≤ 2^37 := Nat.pow_le_pow_right (by norm_num) g2
        _ = 2^23*2^14 := by norm_num
        _ ≤ m*2^14 := Nat.mul_le_mul_right _ m1
    have : ((2^g : ℕ) : ℝ) ≤ ((m*2^14 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [ra, div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (2:ℝ)^14 = 16384 by norm_num]
    exact this
  have am : real a < 29/2 := by
    have : m*2 < 29*2^g := by
      rcases Nat.eq_or_lt_of_le g1 with e | e
      · subst e
        have := top rfl
        rw [show (2:ℕ)^20 = 1048576 by norm_num]
        omega
      · have : 2^21 ≤ 2^g := Nat.pow_le_pow_right (by norm_num) e
        generalize 2^g = G at *
        omega
    have : ((m*2 : ℕ) : ℝ) < ((29*2^g : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [ra, div_lt_iff₀ (by positivity)]
    linarith
  have sq : real a^2/2 ≤ 2^r.e*(1-1/2^24) := by
    have mm : m*m*16777216 ≤ 2^(r.e+2*g+1)*16777215 :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))) fit
    have q : ((m*m*16777216 : ℕ) : ℝ) ≤ ((2^(r.e+2*g+1)*16777215 : ℕ) : ℝ) := by exact_mod_cast mm
    have h2 : (2:ℝ)^(r.e+2*g+1) = 2^r.e*(2^g)^2*2 := by rw [pow_succ, pow_add, ← pow_mul, mul_comm g 2, pow_mul]
    push_cast at q
    rw [h2] at q
    rw [ra, div_pow, div_div, div_le_iff₀ (by positivity)]
    have p : (0:ℝ) < 2^r.e*(2^g)^2 := by positivity
    nlinarith
  have hv := half_valid g2 fa ra a0 re sq
  obtain ⟨N, err, kb⟩ := product hv.1 inv_ok inv_near (by norm_num) (by norm_num) inv_range.1 inv_range.2
  rw [hv.2, density] at err
  have N := N (asif_exp_df_scaled (halfSq a)).2 (by omega) (by omega)
  have hX := size_of (le_trans (by norm_num) a0) am
  unfold AsIf.NormPdf.main
  subst wa
  by_cases sk : m - r.lo ∈ r.skip
  · have p := AsIf.NormPdf.of_points pts sk (by omega)
    rw [show r.lo + (m - r.lo) = m by omega, rg] at p
    obtain ⟨c, cell, n, hk, ok⟩ := AsIf.NormPdf.point_sound soft p
    exact of_point re N err hX (scaled_near ra (by omega)) cell hk ok
  · have far := AsIf.NormPdf.far sw rlo rhi sk
    rw [rg] at far
    exact of_far re N err hX (expo_near ra (by omega)) far

/-- `exp (-x^2/2)/√(2π)` for every finite `x`, given the runs. -/
theorem correct_of (loc : Cover) {x : BitVec 32} (fx : finite x) :
    Nearest (exp (-(real x)^2/2)/√(2*π)) (as_if_norm_pdf_f_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have mt := AsIf.Atan.mag_toNat x
  have ma : real (AsIf.Atan.mag x) = |real x| := ExpNegSq.mag_real x
  have sq : (real x)^2 = (real (AsIf.Atan.mag x))^2 := by rw [ma, sq_abs]
  have P : (0:ℝ) < 2^149 := by positivity
  have av : |real x| = ((value F.n (x.toNat % 2^31) : ℕ) : ℝ)/2^149 := by
    unfold real
    rw [abs_div, abs_of_pos P, ← (val_code x).1, ← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  have ed : exp (-(real x)^2/2)/√(2*π) = 1/√(2*π)*exp (-((real x)^2/2)) := by rw [neg_div]; ring
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x38800000 with a | a
  · rw [AsIf.NormPdf.eq_tiny a]
    have v : value F.n (x.toNat % 2^31) < 2^135 := by
      have := value_strict a
      rwa [show value F.n 0x38800000 = 2^135 by decide +kernel] at this
    have v : ((value F.n (x.toNat % 2^31) : ℕ) : ℝ) < 2^135 := by exact_mod_cast v
    have b : |real x| < 1/2^14 := by
      rw [av, div_lt_iff₀ P]
      calc _ < (2:ℝ)^135 := v
        _ = _ := by norm_num
    have t : (real x)^2/2 ≤ 1/2^29 := by
      rw [← sq_abs (real x)]
      have z := abs_nonneg (real x)
      nlinarith
    have t0 : 0 ≤ (real x)^2/2 := by positivity
    have E1 : 1 - 1/2^29 ≤ exp (-((real x)^2/2)) := by linarith [add_one_le_exp (-((real x)^2/2))]
    have E2 : exp (-((real x)^2/2)) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    have c := abs_le.mp inv_near
    rw [inv_real] at c
    rw [ed]
    obtain ⟨C, hC⟩ : ∃ C, C = 1/√(2*π) := ⟨_, rfl⟩
    rw [← hC] at c ⊢
    have C0 : 0 < C := by rw [hC]; positivity
    have u1 := mul_le_mul_of_nonneg_left E1 C0.le
    have u2 := mul_le_mul_of_nonneg_left E2 C0.le
    have m1 : cut ((0x3ecc422a#32 : W).toNat - 1) = 26772563/2^26 := by
      unfold cut
      rw [show mid ((0x3ecc422a#32 : W).toNat - 1) = 26772563*2^124 by decide +kernel]
      push_cast; norm_num
    have m2 : cut (0x3ecc422a#32 : W).toNat = 26772565/2^26 := by
      unfold cut
      rw [show mid (0x3ecc422a#32 : W).toNat = 26772565*2^124 by decide +kernel]
      push_cast; norm_num
    refine nearest_between (by decide) (by decide) ?_ ?_
    · rw [m1]; norm_num at c u1 ⊢; nlinarith [c.1, c.2]
    · rw [m2]; norm_num at c u2 ⊢; nlinarith [c.1, c.2]
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x41680000 with b | b
  · rw [ed, sq, density]
    rcases AsIf.NormPdf.eq_main a b with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · rw [r]
      have ok := List.all_eq_true.mp AsIf.NormPdf.hard_ok l hl
      rw [← e] at ok
      exact nearest_hard ok
    · rw [r]
      exact nearest_main loc (by rw [mt]; exact a) (by rw [mt]; exact b) (AsIf.NormPdf.soft_mag n)
  · rw [AsIf.NormPdf.eq_zero b f.le]
    apply nearest_zero
    have v : 15204352*2^129 ≤ value F.n (x.toNat % 2^31) := by
      have := value_le.mpr b
      rwa [show value F.n 0x41680000 = 15204352*2^129 by decide +kernel] at this
    have v : ((15204352*2^129 : ℕ) : ℝ) ≤ ((value F.n (x.toNat % 2^31) : ℕ) : ℝ) := by exact_mod_cast v
    have big : 29/2 ≤ |real x| := by
      rw [av, le_div_iff₀ P]
      calc (29/2 : ℝ)*2^149 = ((15204352*2^129 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := v
    have l := abs_le.mp ln2_near
    have n : 150*(ln2 + 1/2^99) ≤ (29/2:ℝ)^2/2 := by unfold ln2; norm_num
    have s2 : (29/2 : ℝ)^2 ≤ (real x)^2 := by
      rw [← sq_abs (real x)]; exact pow_le_pow_left₀ (by positivity) big 2
    calc exp (-(real x)^2/2)/√(2*π) ≤ exp (-(real x)^2/2) :=
          div_le_self (exp_pos _).le sqrt_range.1
      _ ≤ exp (-(log 2*(150:ℕ))) := exp_le_exp.mpr (by push_cast; linarith [l.2])
      _ = _ := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]

end AsIfReal.NormPdf

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane Real

/-- **`as_if_norm_pdf_f_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to `e^(-x^2/2)/√(2π)`, ties to even, with gradual underflow. -/
theorem norm_pdf_f_correct {x : BitVec 32} (fx : finite x) :
    Nearest (exp (-(real x)^2/2)/√(2*π)) (as_if_norm_pdf_f_cr x) :=
  NormPdf.correct_of (fun _ _ g1 g2 m1 m2 top => AsIf.NormPdf.locate g1 g2 m1 m2 top) fx

/-- The remaining inputs of `as_if_norm_pdf_f_cr`: both infinities give `+0`, and a NaN gives a NaN. -/
theorem norm_pdf_f_special : as_if_norm_pdf_f_cr 0x7f800000#32 = 0#32 ∧
    as_if_norm_pdf_f_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_norm_pdf_f_cr x).toNat % 2^31 := by
  refine ⟨AsIf.NormPdf.eq_zero (by decide) (by decide), AsIf.NormPdf.eq_zero (by decide) (by decide),
    fun x h => ?_⟩
  rw [AsIf.NormPdf.eq_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
