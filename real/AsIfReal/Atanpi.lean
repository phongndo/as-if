import AsIfReal.Atan
import AsIfReal.Hypot1
import AsIf.MathCore.AtanpiAll
import AsIf.MathCore.AtanpiTiny
import AsIf.MathCore.TanpiNear

/-!
`atanpif` is correctly rounded. The arctangent is the double-word core of `atanf`. This file adds
the product with `1/π`, the subtraction from `1/2`, and the inputs below `2^-25`.
-/

namespace AsIfReal.Atanpi
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Atanpi Real
open AsIfReal.Atan AsIfReal.Softsign
open AsIf.Atan (top bot mag sign core inverse codeOf inside exactAt mag_toNat)
open AsIf.Cauchy (Far far_normal right_of_far)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The constant -/

theorem inv_const : Const invPi (1/π) := by
  have p0 := pi_pos
  have p3 := pi_gt_three
  have h := abs_le.mp halfPi_near
  rw [U_real] at h
  have n : ((2:ℤ)^328 - invPi*(2*AsIf.Atan.halfPi)).natAbs ≤ 2^210 := by decide +kernel
  have n : |(2:ℝ)^328 - invPi*(2*AsIf.Atan.halfPi)| ≤ 2^210 := by
    have : ((|(2:ℤ)^328 - invPi*(2*AsIf.Atan.halfPi)| : ℤ) : ℝ) ≤ ((2^210 : ℕ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast n
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by norm_num)))
    rw [Int.cast_abs]; congr 1; push_cast; norm_num
  have K1 : (invPi : ℝ) ≤ 2^200 := by
    have : invPi ≤ 2^200 := by decide +kernel
    exact_mod_cast this
  have K0 : (0:ℝ) ≤ invPi := Nat.cast_nonneg _
  refine ⟨by positivity, by rw [div_le_one p0]; linarith, ?_, by decide +kernel⟩
  generalize (invPi : ℝ) = K at *
  generalize (AsIf.Atan.halfPi : ℝ) = H at *
  have e : 1/π*2^200 - K = (2^200 - K*π)/π := by field_simp
  rw [e, abs_div, abs_of_pos p0, show 1/π*(2:ℝ)^94 = 2^94/π by ring]
  gcongr
  have n := abs_le.mp n
  have a : |K*(2*(H/2^128) - π)| ≤ 2^200*(2/2^128) := by
    rw [abs_mul, abs_of_nonneg K0]
    gcongr
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have a := abs_le.mp a
  have e2 : K*(2*(H/2^128)) = K*(2*H)/2^128 := by ring
  have b1 : -(2^210/2^128) ≤ 2^200 - K*(2*(H/2^128)) := by
    rw [e2, show (2:ℝ)^200 = 2^328/2^128 by norm_num, ← sub_div, ← neg_div]; gcongr; exact n.1
  have b2 : 2^200 - K*(2*(H/2^128)) ≤ 2^210/2^128 := by
    rw [e2, show (2:ℝ)^200 = 2^328/2^128 by norm_num, ← sub_div]; gcongr; exact n.2
  rw [mul_sub] at a
  norm_num at a b1 b2 ⊢
  rw [abs_le]; constructor <;> linarith [a.1, a.2]

theorem inv_size : 0.3183 < 1/π ∧ 1/π < 0.31831 := by
  have p0 := pi_pos
  constructor
  · rw [lt_div_iff₀ p0]; linarith [pi_lt_d6]
  · rw [div_lt_iff₀ p0]; linarith [pi_gt_d6]

theorem inv_ok : Ok invPair := by
  refine ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩
  unfold real
  exact natAbs_real (by decide +kernel)

theorem inv_hi : 0.3183 ≤ real invPair.hi ∧ real invPair.hi ≤ 0.31831 := by
  have v : val invPair.hi = 10680707*2^124 := by decide +kernel
  unfold real; rw [v]; push_cast; constructor <;> norm_num

theorem inv_pair : |dv invPair - 1/π| ≤ 1/10/2^49 := by
  have h := inv_const.near
  have s := inv_size
  have n : ((val invPair.hi + val invPair.lo)*2^51 - invPi).natAbs ≤ 2^151/11 := by decide +kernel
  have n : |((val invPair.hi + val invPair.lo : ℤ) : ℝ)*2^51 - invPi| ≤ 2^151/11 := by
    have : ((|(val invPair.hi + val invPair.lo)*2^51 - invPi| : ℤ) : ℝ) ≤ ((2^151/11 : ℕ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast n
    have := this.trans Nat.cast_div_le
    rw [Int.cast_abs, Int.cast_sub, Int.cast_mul] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; norm_num
    · norm_num
  have e : dv invPair = ((val invPair.hi + val invPair.lo : ℤ) : ℝ)*2^51/2^200 := by
    unfold dv real; push_cast; rw [show (2:ℝ)^200 = 2^149*2^51 by norm_num]; field_simp
  rw [e]
  generalize ((val invPair.hi + val invPair.lo : ℤ) : ℝ) = V at *
  generalize (invPi : ℝ) = K at *
  generalize 1/π = q at *
  have h := abs_le.mp h
  have n := abs_le.mp n
  obtain ⟨h1, h2⟩ := h
  obtain ⟨n1, n2⟩ := n
  rw [abs_le]
  norm_num at h1 h2 n1 n2 ⊢
  constructor <;> linarith

/-! ### Words -/

theorem value_inj {i j : ℕ} (h : value F.n i = value F.n j) : i = j :=
  Nat.le_antisymm (value_le.mp h.le) (value_le.mp h.ge)

/-- A pair with the value `x` is normalized. -/
theorem normal_of_pair {x : ℤ} {r : DF} (p : Alg.Pair x r) (x0 : 0 < x) (h0 : 0 < val r.hi) :
    fadd r.hi r.lo = r.hi := by
  have c := (LogTools.sum_code p.hi p.lo (by rw [p.sum]; omega)).1
  rw [p.sum, ite_eq_right (by omega), Nat.add_zero] at c
  have m := p.near.mag
  have s := val_signed r.hi
  have pos : ¬ 2^31 ≤ r.hi.toNat := by
    intro h; rw [ite_eq_left h] at s; omega
  rw [ite_eq_right pos, Nat.mod_eq_of_lt (by omega)] at s
  refine BitVec.eq_of_toNat_eq ?_
  rw [c]
  apply value_inj
  rw [m, s, Int.natAbs_natCast]

theorem ok_low {r : DF} (h : Ok r) : 2^24*(val r.lo).natAbs ≤ (val r.hi).natAbs := by
  have s := h.small
  unfold real at s
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int, abs_int] at s
  have : (2:ℝ)^24*((val r.lo).natAbs : ℝ) ≤ (val r.hi).natAbs := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at s
    linarith
  exact_mod_cast this

theorem ok_of_normal {r : DF} (f1 : finite r.hi) (f2 : finite r.lo) (n : fadd r.hi r.lo = r.hi) : Ok r := by
  refine ⟨f1, f2, ?_⟩
  unfold real
  exact natAbs_real (AsIf.Tanpi.low_of f1 f2 n)

/-! ### The product with `1/π` -/

/-- The product of a pair that is close to `y` with the stored `1/π`. -/
theorem pi_step {C : DF} {y e : ℝ} (ok : Ok C) (y0 : 1/2^30 ≤ y) (y2 : y ≤ 2) (near : |realPair C - y| ≤ e)
    (small : e ≤ y/2^10) : Ok (asif_df_mul C invPair) ∧
      |dv (asif_df_mul C invPair) - 1/π*y| ≤ 0.31831*e + 3.93/2^49*y ∧ 0 < real (asif_df_mul C invPair).hi ∧
      real (asif_df_mul C invPair).hi ≤ 0.32*y := by
  obtain ⟨s1, s2⟩ := inv_size
  obtain ⟨h1, h2⟩ := inv_hi
  have p := inv_pair
  obtain ⟨n1, n2⟩ := abs_le.mp near
  have cl := ok.small
  have e1 : realPair C = real C.hi + real C.lo := rfl
  rw [e1] at n1 n2
  have pos : 0 < real C.hi := by
    by_contra c
    rw [abs_of_nonpos (not_lt.mp c)] at cl
    obtain ⟨-, c2⟩ := abs_le.mp cl
    linarith
  rw [abs_of_pos pos] at cl
  obtain ⟨c1, c2⟩ := abs_le.mp cl
  have hi : real C.hi ≤ 1.001*y := by linarith
  have lo : 0.998*y ≤ real C.hi := by linarith
  have m : |real C.hi*real invPair.hi| = real C.hi*real invPair.hi := abs_of_pos (mul_pos pos (by linarith))
  have m1 : real C.hi*real invPair.hi ≤ 1.001*y*0.31831 := by gcongr
  have m2 : 0.998*y*0.3183 ≤ real C.hi*real invPair.hi := by gcongr
  obtain ⟨o, d⟩ := Hypot1.df_mul_real ok.hi ok.lo inv_ok.hi inv_ok.lo
    (by rw [abs_of_pos pos]; refine cl.trans ?_; linarith)
    (inv_ok.small.trans (by gcongr; norm_num)) (by rw [m]; linarith) (by rw [m]; linarith)
  rw [m] at d
  generalize asif_df_mul C invPair = P at *
  have e2 : dv C = realPair C := rfl
  have e0 : 0 ≤ e := le_trans (abs_nonneg _) near
  have a1 : |dv C*(dv invPair - 1/π)| ≤ 1.001*y*(1/10/2^49) := by
    rw [abs_mul]
    gcongr
    rw [e2, e1, abs_le]
    constructor <;> linarith
  have a2 : |1/π*(realPair C - y)| ≤ 0.31831*e := by
    rw [abs_mul, abs_of_pos (by positivity)]
    gcongr
  have total : |dv P - 1/π*y| ≤ 0.31831*e + 3.93/2^49*y := by
    have t : dv P - 1/π*y = (dv P - dv C*dv invPair) + dv C*(dv invPair - 1/π) + 1/π*(realPair C - y) := by
      rw [e2]; ring
    rw [t]
    refine (abs_add_three _ _ _).trans ?_
    have d' : (6/2^48 + 1/2^64)*(real C.hi*real invPair.hi) ≤ (6/2^48 + 1/2^64)*(1.001*y*0.31831) := by gcongr
    linarith
  have pl := o.small
  obtain ⟨t1, t2⟩ := abs_le.mp total
  have e3 : dv P = real P.hi + real P.lo := rfl
  rw [e3] at t1 t2
  have y1 : 0.3183*y ≤ 1/π*y := by gcongr
  have y3 : 1/π*y ≤ 0.31831*y := by gcongr
  have pp : 0 < real P.hi := by
    by_contra c
    rw [abs_of_nonpos (not_lt.mp c)] at pl
    obtain ⟨-, c2⟩ := abs_le.mp pl
    linarith
  refine ⟨o, total, pp, ?_⟩
  rw [abs_of_pos pp] at pl
  obtain ⟨pl1, pl2⟩ := abs_le.mp pl
  linarith

theorem arctan_half {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : r/2 ≤ arctan r ∧ arctan r ≤ r := by
  have up := (abs_le.mp (arctan_lipschitz r 0)).2
  rw [arctan_zero, _root_.sub_zero, _root_.sub_zero, abs_of_nonneg r0] at up
  refine ⟨?_, up⟩
  rcases r1.lt_or_eq with c | c
  · have a := (abs_le.mp (arctan_series_pos r0 c 1)).1
    have one : ser 1 (r^2) = 1 := by unfold ser; simp
    rw [one, mul_one] at a
    have : r^(2*1+1)/(2*((1:ℕ):ℝ)+1) ≤ r/3 := by
      calc r^(2*1+1)/(2*((1:ℕ):ℝ)+1) = r*r^2/3 := by push_cast; ring
        _ ≤ r*1^2/3 := by gcongr
        _ = _ := by ring
    linarith
  · rw [c, arctan_one]; linarith [pi_gt_three]

/-- The error of the double word that is rounded. -/
noncomputable def piErr (x : ℝ) : ℝ := if x ≤ 1/16 then 18*x/2^49 else if x ≤ 1 then (4+11*x)/2^49 else
  if x < 32 then (4+27/x)/2^49 else 33/x/2^49

/-- `1/2 - p`, rounded once. -/
theorem flip_code {p : DF} (ok : Ok p) (p0 : 0 < real p.hi) (p1 : real p.hi ≤ 0.35) :
    ∃ T : ℕ, 0 < T ∧ (flip p).toNat = round F 1 T ∧ (T:ℝ)/2^149 = 1/2 - dv p := by
  have hv : val 0x3f000000#32 = 2^148 := by decide +kernel
  have hf : finite 0x3f000000#32 := by unfold finite; decide +kernel
  have hr : real 0x3f000000#32 = 1/2 := by unfold real; rw [hv]; push_cast; norm_num
  have low := ok_low ok
  have H0 : 0 < val p.hi := by
    unfold real at p0
    have := pos_of_mul_pos_left (by rw [div_eq_mul_inv] at p0; exact p0) (by positivity : (0:ℝ) ≤ (2^149)⁻¹)
    exact_mod_cast this
  have H1 : val p.hi ≤ 3*2^146 := by
    unfold real at p1
    rw [div_le_iff₀ (by positivity)] at p1
    have : (val p.hi : ℝ) ≤ 3*2^146 := p1.trans (by norm_num)
    exact_mod_cast this
  have fn := finite_neg ok.hi
  have q := two_pair hf fn (by
    change _ + |real (fneg p.hi)| ≤ _
    rw [real_neg, abs_neg, abs_of_pos p0, hr, abs_of_pos (by norm_num)]
    refine (add_le_add_right p1 _).trans ?_
    norm_num)
  rw [neg_val, hv] at q
  change Alg.Pair _ (asif_df_2sum 0x3f000000#32 (fneg p.hi)) at q
  have sm := q.small
  have ss := q.sum
  have r := LogTools.rto_sum q.hi q.lo (finite_neg ok.lo) (by rw [neg_val]; omega) (by omega) (by omega)
  change _ ∧ (flip p).toNat = _ ∧ _ at r
  rw [neg_val, ss] at r
  obtain ⟨-, code, -⟩ := r
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (T:ℤ) = 2^148 + -val p.hi + -val p.lo :=
    ⟨(2^148 + -val p.hi + -val p.lo).toNat, by omega⟩
  rw [← hT, ite_eq_right (by omega), Nat.add_zero, Int.natAbs_natCast] at code
  refine ⟨T, by omega, code, ?_⟩
  have hT : (T:ℝ) = 2^148 + -(val p.hi:ℝ) + -(val p.lo:ℝ) := by exact_mod_cast hT
  rw [hT]; unfold dv real
  rw [show (1:ℝ)/2 = 2^148/2^149 by norm_num]; ring

/-- **The result is one rounding of a double word** that is close to `arctan x/π`. -/
theorem main_rounded {a : W} (fa : finite a) (lo : 1/2^25 ≤ real a) (hi : real a ≤ 2^25) :
    ∃ T : ℕ, 0 < T ∧ (AsIf.Atanpi.main a).toNat = round F 1 T ∧
      |(T:ℝ)/2^149 - 1/π*arctan (real a)| ≤ piErr (real a) := by
  obtain ⟨o1, o2, o3, o4, ov⟩ := one_word
  have cmp : AsIf.MathCore.flt 0x3f800000#32 a = true ↔ 1 < real a := by
    rw [AsIf.MathCore.flt_iff o1 fa, ov]
    unfold real
    rw [lt_div_iff₀ (by positivity), one_mul]
    constructor <;> intro h <;> exact_mod_cast h
  unfold AsIf.Atanpi.main AsIf.Atanpi.ratio piErr
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  by_cases big : 1 < real a
  · rw [cmp.mpr big, Bool.cond_true, Bool.cond_true, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    obtain ⟨f1, f2, near, tl⟩ := inverse_near fa big (hi.trans (by norm_num))
    generalize inverse a = t at *
    have inv : arctan (1/real a) = π/2 - arctan (real a) := by rw [one_div]; exact arctan_inv_of_pos x0
    obtain ⟨i, hi'⟩ : ∃ i, i = 1/real a := ⟨_, rfl⟩
    have i1 : i ≤ 1 := by rw [hi', div_le_one x0]; exact big.le
    have i0 : 1/2^25 ≤ i := by rw [hi']; gcongr
    have d25 : 25/2^48/real a = 25/2^48*i := by rw [hi']; ring
    have d27 : (4+27/real a)/2^49 = (4+27*i)/2^49 := by rw [hi']; ring
    have d33 : 33/real a/2^49 = 33*i/2^49 := by rw [hi']; ring
    rw [← hi', d25] at near
    rw [← hi'] at inv
    obtain ⟨n1, n2⟩ := abs_le.mp near
    obtain ⟨l1, l2⟩ := abs_le.mp tl
    unfold realPair at n1 n2
    have t1 : 0.999*i ≤ real t.hi := by linarith
    have t2 : real t.hi ≤ (1+1/2^21)*i := by linarith
    obtain ⟨g1, g2, g3, c⟩ := core_near f1 f2 (by linarith) (by linarith) tl
    obtain ⟨y1, y2⟩ := arctan_half (show 0 ≤ i by linarith) i1
    have lip := (arctan_lipschitz (realPair t) i).trans near
    have near' : |realPair (core t) - arctan i| ≤ coreErr (real t.hi) + 25/2^48*i :=
      (abs_sub_le _ (arctan (realPair t)) _).trans (add_le_add c lip)
    have ce := coreErr_le (x := real t.hi)
    obtain ⟨ok, d, p0, p1⟩ := pi_step (ok_of_normal g1 g2 g3) (by linarith) (by linarith) near' (by linarith)
    obtain ⟨T, T0, code, val⟩ := flip_code ok p0 (by linarith)
    refine ⟨T, T0, code, ?_⟩
    have pp := pi_pos
    have e : 1/2 - dv (asif_df_mul (core t) invPair) - 1/π*arctan (real a) =
        -(dv (asif_df_mul (core t) invPair) - 1/π*arctan i) := by
      rw [inv]; field_simp; ring
    rw [val, e, abs_neg]
    refine d.trans ?_
    rw [d27, d33]
    split
    · linarith
    · rename_i h32
      have i32 : i ≤ 1/32 := by rw [hi']; gcongr; exact not_lt.mp h32
      have ce : coreErr (real t.hi) = 41/2^49*real t.hi := by
        unfold coreErr; exact ite_eq_left (by linarith)
      rw [ce]; linarith
  · have c : AsIf.MathCore.flt 0x3f800000#32 a = false := Bool.eq_false_iff.mpr fun h => big (cmp.mp h)
    have x1 : real a ≤ 1 := not_lt.mp big
    rw [c, Bool.cond_false, Bool.cond_false]
    obtain ⟨g1, g2, g3, near⟩ := core_near (t := ⟨a, 0#32⟩) fa o2 (le_trans (by norm_num) lo) (x1.trans (by norm_num))
      (by change |real 0#32| ≤ _; rw [o4, abs_zero]; positivity)
    have e : realPair ⟨a, 0#32⟩ = real a := by unfold realPair; rw [o4, add_zero]
    rw [e] at near
    change |_| ≤ coreErr (real a) at near
    obtain ⟨y1, y2⟩ := arctan_half x0.le x1
    have ce := coreErr_le (x := real a)
    obtain ⟨ok, d, p0, p1⟩ := pi_step (ok_of_normal g1 g2 g3) (by linarith) (by linarith) near (by linarith)
    generalize asif_df_mul (core ⟨a, 0#32⟩) invPair = P at *
    have low := ok_low ok
    have H0 : 0 < val P.hi := by
      unfold real at p0
      have := pos_of_mul_pos_left (by rw [div_eq_mul_inv] at p0; exact p0) (by positivity : (0:ℝ) ≤ (2^149)⁻¹)
      exact_mod_cast this
    have code := (LogTools.sum_code ok.hi ok.lo (by omega)).1
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T:ℤ) = val P.hi + val P.lo := ⟨(val P.hi + val P.lo).toNat, by omega⟩
    rw [← hT, ite_eq_right (by omega), Nat.add_zero, Int.natAbs_natCast] at code
    refine ⟨T, by omega, code, ?_⟩
    have hT : (T:ℝ)/2^149 = dv P := by
      have : (T:ℝ) = val P.hi + val P.lo := by exact_mod_cast hT
      rw [this]; unfold dv real; ring
    rw [hT]
    refine d.trans ?_
    split
    · rename_i h16
      have ce : coreErr (real a) = 41/2^49*real a := by unfold coreErr; exact ite_eq_left h16
      rw [ce]; linarith
    · linarith

/-- The error in units of `2^-200`. -/
theorem err_bound {b m lo hi : ℕ} {x : ℝ} (hx : x = m*2^b/2^150) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (lo0 : 0 < lo)
    (l : lo ≤ m) (h : m < hi) : piErr x*2^200 ≤ AsIf.Atanpi.errAt b lo hi := by
  have mR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have mR' : (m:ℝ) + 1 ≤ 2^24 := by exact_mod_cast m2
  have hR : (m:ℝ) ≤ hi := by exact_mod_cast h.le
  have lR : (lo:ℝ) ≤ m := by exact_mod_cast l
  have l0 : (0:ℝ) < lo := by exact_mod_cast lo0
  have m0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) mR
  have x0 : 0 < x := by rw [hx]; positivity
  have upper {c : ℕ} (h : b ≤ c) : x < 2^24*2^c/2^150 := by
    have p : (2:ℝ)^b ≤ 2^c := pow_le_pow_right₀ (by norm_num) h
    rw [hx, div_lt_div_iff_of_pos_right (by positivity)]
    calc (m:ℝ)*2^b ≤ m*2^c := by gcongr
      _ < _ := by gcongr; linarith
  have lower {c : ℕ} (h : c ≤ b) : 2^23*2^c/2^150 ≤ x := by
    have p : (2:ℝ)^c ≤ 2^b := pow_le_pow_right₀ (by norm_num) h
    rw [hx]; gcongr
  have quot (c : ℕ) : c/x*2^151 ≤ ((c*2^301/(2^b*lo) : ℕ) : ℝ) + 1 := by
    have q := (div_lt_next (c*2^301) (show 0 < 2^b*lo by positivity)).le
    refine le_trans ?_ q
    calc c/x*2^151 = c*2^301/(2^b*(m:ℝ)) := by
          rw [hx, show (2:ℝ)^301 = 2^150*2^151 by norm_num]; field_simp
      _ ≤ c*2^301/(2^b*(lo:ℝ)) := by gcongr
      _ = _ := by push_cast; norm_num
  unfold AsIf.Atanpi.errAt piErr
  rcases Nat.lt_or_ge b 123 with c | c
  · have x1 := upper (show b ≤ 122 by omega)
    rw [Nat.blt_eq.mpr c, Bool.cond_true, ite_eq_left (x1.le.trans (by norm_num)), hx]
    calc 18*(m*2^b/2^150)/2^49*2^200 = 18*(m:ℝ)*2^(b+1) := by rw [pow_succ]; norm_num; ring
      _ ≤ 18*hi*2^(b+1) := by gcongr
      _ = _ := by push_cast; rfl
  rw [show Nat.blt b 123 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false]
  rcases Nat.lt_or_ge b 127 with c | c
  · have x1 : x ≤ 1 := (upper (show b ≤ 126 by omega)).le.trans (by norm_num)
    rw [Nat.blt_eq.mpr c, Bool.cond_true]
    have : (if x ≤ 1/16 then 18*x/2^49 else if x ≤ 1 then (4+11*x)/2^49 else
        if x < 32 then (4+27/x)/2^49 else 33/x/2^49) ≤ (4+11*x)/2^49 := by
      split
      · gcongr; linarith
      · exact le_rfl
    calc _ ≤ (4+11*x)/2^49*2^200 := by gcongr
      _ = 4*2^151 + 11*(m:ℝ)*2^(b+1) := by rw [hx, pow_succ]; norm_num; ring
      _ ≤ 4*2^151 + 11*hi*2^(b+1) := by gcongr
      _ = _ := by push_cast; norm_num
  rw [show Nat.blt b 127 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false]
  have x1 : 1 ≤ x := le_trans (by norm_num) (lower c)
  rcases Nat.lt_or_ge b 132 with d | d
  · have x2 : x < 32 := (upper (show b ≤ 131 by omega)).trans_le (by norm_num)
    rw [Nat.blt_eq.mpr d, Bool.cond_true, ite_eq_right (by linarith)]
    have : (if x ≤ 1 then (4+11*x)/2^49 else if x < 32 then (4+27/x)/2^49 else 33/x/2^49) ≤ (4+27/x)/2^49 := by
      split
      · rename_i y
        rw [le_antisymm y x1]; norm_num
      · exact le_rfl
    have q := quot 27
    calc _ ≤ (4+27/x)/2^49*2^200 := by gcongr
      _ = 4*2^151 + (27:ℕ)/x*2^151 := by norm_num; ring
      _ ≤ 4*2^151 + (((27*2^301/(2^b*lo) : ℕ) : ℝ) + 1) := by gcongr
      _ = _ := by rw [Nat.cast_add, Nat.cast_add]; norm_num; ring
  · have x2 : 32 ≤ x := le_trans (by norm_num) (lower d)
    rw [show Nat.blt b 132 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega, Bool.cond_false,
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have q := quot 33
    calc _ = (33:ℕ)/x*2^151 := by norm_num; ring
      _ ≤ ((33*2^301/(2^b*lo) : ℕ) : ℝ) + 1 := q
      _ = _ := by rw [Nat.cast_add]; norm_num

/-! ### From the error to the rounded result -/

/-- `nearest_sum` for any single rounding of a multiple `T` of `2^-149`. -/
theorem nearest_rounded {y : BitVec 32} {T : ℕ} (code : y.toNat = round F 1 T) {v : ℝ} (v0 : 0 ≤ v)
    {h D e : ℕ} (h150 : h ≤ 150) (small : 4*D ≤ 2^(200-h)) (near : |(T:ℝ)/2^149 - v| * 2^200 ≤ (e:ℝ))
    (room : e + 2^120 + 2^100 ≤ D) (low : (2:ℝ)^24*2^(200-h) ≤ v*2^200 + 2^120 + 2^98)
    (high : v*2^200 ≤ (2:ℝ)^25*2^(200-h))
    (odd : ∀ z : ℤ, z % 2 = 1 → (D:ℝ) ≤ |v*2^200 - z*2^(200-h)|) : Nearest v y := by
  obtain ⟨t, ht⟩ : ∃ t, t = v*2^200 := ⟨_, rfl⟩
  rw [← ht] at low high odd
  have t0 : 0 ≤ t := by rw [ht]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌊t⌋₊ := ⟨_, rfl⟩
  have p1 : (P:ℝ) ≤ t := by rw [hP]; exact Nat.floor_le t0
  have p2 : t < P + 1 := by rw [hP]; exact Nat.lt_floor_add_one t
  have far : Far 0 (D-1) (P:ℤ) := by
    refine far_normal (a := h) (by omega) (by omega) ?_ ?_ fun z hz => ?_
    · have l : 2^24*2^(200-h) < P + 1 + 2^120 + 2^98 := by
        have : (2:ℝ)^24*2^(200-h) < P + 1 + 2^120 + 2^98 := by linarith
        exact_mod_cast this
      generalize 2^24*2^(200-h) = G at *
      omega
    · have : (P:ℝ) ≤ 2^25*2^(200-h) := p1.trans high
      exact_mod_cast this
    · have a := abs_sub_le t (P:ℝ) (z*2^(200-h))
      have b : |t - P| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have c : (D:ℝ) - 1 ≤ |(P:ℝ) - z*2^(200-h)| := by linarith [odd z hz]
      have c : (D:ℤ) - 1 ≤ |(P:ℤ) - z*((2^(200-h) : ℕ) : ℤ)| := by exact_mod_cast c
      rw [Int.abs_eq_natAbs] at c
      omega
  have n : |(T:ℝ)*2^51 - t| ≤ (e:ℝ) := by
    refine le_trans (le_of_eq ?_) near
    rw [ht, show (T:ℝ)*2^51 - v*2^200 = ((T:ℝ)/2^149 - v)*2^200 by
      rw [show (2:ℝ)^200 = 2^149*2^51 by norm_num]; field_simp, abs_mul,
      abs_of_pos (show (0:ℝ) < 2^200 by positivity)]
  have n' := abs_le.mp n
  have r1 : (T:ℤ)*2^51 ≤ (P:ℤ) + e + 1 := by
    have : (T:ℝ)*2^51 ≤ P + e + 1 := by linarith [n'.2]
    exact_mod_cast this
  have r2 : (P:ℤ) ≤ (T:ℤ)*2^51 + e + 1 := by
    have : (P:ℝ) ≤ T*2^51 + e + 1 := by linarith [n'.1]
    exact_mod_cast this
  have right := right_of_far (s := 0) (E := e+1) (V := T) far (by rw [code, Nat.pow_zero]) (by omega) (by omega)
  refine nearest_of_right right ?_
  simp only [pow_zero, mul_one, Nat.mul_zero, Nat.add_zero, Int.cast_natCast]
  rw [← ht, abs_le]
  constructor <;> linarith [show (1:ℝ) ≤ 2^120 by norm_num]

/-- The main branch, for every input that is not in the table of the function. -/
theorem main_nearest {a : W} (fa : finite a) (lo : 0x33000000 ≤ a.toNat) (hi : a.toNat < 0x4c000000)
    (tab : a.toNat ∉ table.map Prod.fst) : Nearest (1/π*arctan (real a)) (AsIf.Atanpi.main a) := by
  obtain ⟨b, hb⟩ : ∃ b, b = a.toNat/2^23 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + a.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨r1, r2⟩ := real_code hb hm (by omega) (by omega)
  have code : codeOf b m = a.toNat := by unfold codeOf; omega
  have b1 : 102 ≤ b := by omega
  have b2 : b < 152 := by omega
  have m1 : 2^23 ≤ m := by omega
  have m2 : m < 2^24 := by omega
  have ex := exact_near' inv_const b (show 0 < m by omega)
  rw [← r1] at ex
  -- The error of the double word.
  have mR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have mR' : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have x1 : 1/2^25 ≤ real a := by
    have p : (2:ℝ)^102 ≤ 2^b := by gcongr; norm_num
    rw [r2]
    calc (1:ℝ)/2^25 = 2^23*2^102/2^150 := by norm_num
      _ ≤ _ := by gcongr
  have x2 : real a ≤ 2^25 := by
    have p : (2:ℝ)^b ≤ 2^151 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [r2]
    calc (m:ℝ)*2^b/2^150 ≤ 2^24*2^151/2^150 := by gcongr
      _ = _ := by norm_num
  obtain ⟨T, -, word, near⟩ := main_rounded fa x1 x2
  have v0 : 0 ≤ 1/π*arctan (real a) :=
    mul_nonneg inv_const.pos.le (arctan_nonneg.mpr (le_trans (by positivity) x1))
  -- The run of this input.
  obtain ⟨u, hu, ub, ul, uh⟩ := run_of b1 b2 m1 m2
  have ok := List.all_eq_true.mp runs_ok u hu
  rw [Bool.and_eq_true, Nat.ble_eq, ub] at ok
  obtain ⟨ok, room⟩ := ok
  have ok' := ok
  simp only [AsIf.Atan.Run.ok, Bool.and_eq_true, Nat.ble_eq] at ok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, k2⟩, k3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, k12⟩, -⟩, -⟩, k15⟩, k16⟩, k17⟩ := ok'
  rw [ub] at k16 k17
  have lo0 : 0 < u.lo := by omega
  have mono {i j : ℕ} (h : i ≤ j) :
      1/π*arctan (((top b*i : ℕ) : ℝ)/bot b) ≤ 1/π*arctan (((top b*j : ℕ) : ℝ)/bot b) := by
    refine mul_le_mul_of_nonneg_left (arctan_mono ?_) inv_const.pos.le; gcongr
  have low : (2:ℝ)^24*2^(200-u.h) ≤ 1/π*arctan (real a)*2^200 + 2^120 + 2^98 := by
    have e := abs_le.mp (exact_near' inv_const b lo0)
    have k : (2:ℝ)^24*2^(200-u.h) ≤ AsIf.Atan.exact invPi b u.lo + 2^120 := by exact_mod_cast k16
    have := mul_le_mul_of_nonneg_right (mono ul) (show (0:ℝ) ≤ 2^200 by positivity)
    rw [← r1] at this
    linarith [e.1, show (2:ℝ)^97 ≤ 2^98 by norm_num]
  have high : 1/π*arctan (real a)*2^200 ≤ (2:ℝ)^25*2^(200-u.h) := by
    have e := abs_le.mp (exact_near' inv_const b (show 0 < u.hi-1 by omega))
    have k : (AsIf.Atan.exact invPi b (u.hi-1) : ℝ) + 2^110 ≤ 2^25*2^(200-u.h) := by exact_mod_cast k17
    have := mul_le_mul_of_nonneg_right (mono (show m ≤ u.hi-1 by omega)) (show (0:ℝ) ≤ 2^200 by positivity)
    rw [← r1] at this
    linarith [e.2, show (2:ℝ)^97 ≤ 2^110 by norm_num]
  by_cases hl : m ∈ u.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp points_ok u hu) m hl
    rw [ub, code, Nat.ble_eq.mpr ul, Nat.blt_eq.mpr uh, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, Bool.or_eq_true] at p
    rcases p with (p | p) | p
    · unfold pointFar at p
      rw [ub, Nat.ble_eq] at p
      have g (z : ℤ) (hz : z % 2 = 1) := Cauchy.gap_le (AsIf.Atan.exact invPi b m) (2^(200-u.h)) hz
      have q : 4*Cauchy.gap (AsIf.Atan.exact invPi b m) (2^(200-u.h)) ≤ 2^(200-u.h) := by
        unfold Cauchy.gap; omega
      generalize Cauchy.gap (AsIf.Atan.exact invPi b m) (2^(200-u.h)) = G at *
      have s : (2:ℕ)^97 + 2^120 + 2^100 ≤ 2^121 := by norm_num
      refine nearest_rounded (D := G - 2^97) (e := AsIf.Atanpi.errAt b m (m+1)) word v0 (h := u.h) k15 (by omega) ?_
        (by omega) low high fun z hz => ?_
      · exact (mul_le_mul_of_nonneg_right near (by positivity)).trans
          (err_bound r2 m1 m2 (by omega) le_rfl (Nat.lt_succ_self m))
      · have c : (G:ℝ) ≤ |(AsIf.Atan.exact invPi b m : ℝ) - z*2^(200-u.h)| := by
          have : (G:ℤ) ≤ |((AsIf.Atan.exact invPi b m : ℕ) : ℤ) - z*((2^(200-u.h) : ℕ) : ℤ)| := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast g z hz
          exact_mod_cast this
        have t := abs_sub_le (AsIf.Atan.exact invPi b m : ℝ) (1/π*arctan (real a)*2^200) (z*2^(200-u.h))
        have ex' := ex
        rw [abs_sub_comm] at ex'
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
    · exact absurd (List.contains_iff_mem.mp p) tab
    · obtain ⟨l, hl, p⟩ := List.any_eq_true.mp p
      have r := List.all_eq_true.mp (hard_ok l hl) _ (List.contains_iff_mem.mp p)
      simp only [runOk, Sweep.forceNat_eq, mainF_eq] at r
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, exactAt, ← hb, ← hm] at r
      exact nearest_inside r ex
  · have cl := binade_run hu (by rw [ub]; exact binades_clear b (List.mem_range'_1.mpr (by omega)))
    have marg := run_margin inv_const ok cl ul uh hl
    rw [ub, ← r1] at marg
    exact nearest_rounded (D := u.margin) (e := AsIf.Atanpi.errAt b u.lo u.hi) word v0 k15 k12
      ((mul_le_mul_of_nonneg_right near (by positivity)).trans (err_bound r2 m1 m2 lo0 ul uh))
      (by have s : (2:ℕ)^120 + 2^100 ≤ 2^121 := by norm_num
          omega) low high marg

/-! ### Inputs below `2^-25` -/

/-- The stored product, in units of `2^-224`. -/
theorem product_spec {M : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) :
    finite (scaled M).hi ∧ finite (scaled M).lo ∧
      fadd (scaled M).hi (scaled M).lo = (scaled M).hi ∧
      ((val (scaled M).hi + val (scaled M).lo)*2^75 - (rate*M : ℕ)).natAbs < 2^177 := by
  obtain ⟨fq, vq⟩ := AsIf.Sincos.val_one (x := BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) (M := M)
    (by rw [BitVec.toNat_ofNat]; omega) m1 m2
  unfold scaled
  generalize BitVec.ofNat 32 (0x3f800000 + (M - 2^23)) = q at *
  have mR : (2:ℝ)^23 ≤ M := by exact_mod_cast m1
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have rq : real q = M/2^23 := by
    unfold real
    rw [vq, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    field_simp
  have q1 : 1 ≤ real q := by rw [rq, le_div_iff₀ (by positivity)]; linarith
  have q2 : real q ≤ 2 := by rw [rq, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨h1, h2⟩ := inv_hi
  have m : |real invPair.hi*real q| = real invPair.hi*real q := abs_of_pos (by positivity)
  have b1 : 0.3183*1 ≤ real invPair.hi*real q := by gcongr
  have b2 : real invPair.hi*real q ≤ 0.31831*2 := by gcongr
  obtain ⟨⟨x, pair⟩, d1, d2⟩ := mulf_real inv_ok fq (by rw [m]; linarith) (by rw [m]; linarith)
  rw [m] at d1 d2
  generalize asif_df_mul_f invPair q = P at *
  have H : 0 < real P.hi := by linarith [(abs_le.mp d1).1]
  have H0 : 0 < val P.hi := by
    unfold real at H
    have := pos_of_mul_pos_left (by rw [div_eq_mul_inv] at H; exact H) (by positivity : (0:ℝ) ≤ (2^149)⁻¹)
    exact_mod_cast this
  have sm := pair.small
  have ss := pair.sum
  refine ⟨pair.hi, pair.lo, normal_of_pair pair (by omega) H0, ?_⟩
  -- The three errors: the product, the stored constant, and `invPi`.
  obtain ⟨e1, e2⟩ := abs_le.mp d2
  have a2 : |(dv invPair - 1/π)*real q| ≤ 1/10/2^49*2 := by
    rw [abs_mul, abs_of_pos (show 0 < real q by linarith)]; gcongr; exact inv_pair
  obtain ⟨g1, g2⟩ := abs_le.mp a2
  have a3 : |(1/π*2^200 - invPi)*(M*2)| ≤ 2^94*(2^24*2) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ M*2 by positivity)]
    gcongr
    refine inv_const.near.trans ?_
    calc 1/π*(2:ℝ)^94 ≤ 1*2^94 := by gcongr; exact inv_const.one
      _ = _ := one_mul _
  obtain ⟨k1, k2⟩ := abs_le.mp a3
  have sum : dv P*2^224 = ((val P.hi + val P.lo : ℤ) : ℝ)*2^75 := by
    unfold dv real; push_cast; rw [show (2:ℝ)^224 = 2^149*2^75 by norm_num]; field_simp
  have rat : ((rate*M : ℕ) : ℝ) = invPi*(M*2) := by unfold rate; push_cast; ring
  have mq : 1/π*2^200*(M*2) = 1/π*real q*2^224 := by
    rw [rq, show (2:ℝ)^224 = 2^23*(2^200*2) by norm_num]; field_simp
  rw [sub_mul, mq, ← rat] at k1 k2
  rw [sub_mul] at g1 g2
  have fin : |((val P.hi + val P.lo : ℤ) : ℝ)*2^75 - ((rate*M : ℕ) : ℝ)| < 2^177 := by
    rw [← sum, abs_lt]
    generalize ((rate*M : ℕ) : ℝ) = R at *
    generalize dv P = A at *
    generalize dv invPair*real q = B at *
    generalize 1/π*real q = C at *
    generalize real invPair.hi*real q = D at *
    constructor <;> linarith
  have fin : |(val P.hi + val P.lo)*2^75 - ((rate*M : ℕ) : ℤ)| < 2^177 := by exact_mod_cast fin
  rw [Int.abs_eq_natAbs] at fin
  exact_mod_cast fin

/-- `arctan x/π` for `x = M/2^(23+K)`, in units of `2^-224`. -/
theorem tiny_near {M K : ℕ} (m1 : 2^23 ≤ M) (m2 : M < 2^24) (k26 : 26 ≤ K) :
    |1/π*arctan ((M:ℝ)/2^(23+K))*2^K*2^224 - ((rate*M : ℕ) : ℝ)| ≤ (roomOf M : ℝ) - 1 := by
  have mR' : (M:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨x, hx⟩ : ∃ x, x = (M:ℝ)/2^(23+K) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ M/2^49 := by
    rw [hx]; gcongr
    · norm_num
    · omega
  have x2 : x ≤ 1/2^25 := x1.trans (by
    calc (M:ℝ)/2^49 ≤ 2^24/2^49 := by gcongr
      _ = _ := by norm_num)
  have s := arctan_series_pos x0.le (x2.trans_lt (by norm_num)) 1
  have one : ser 1 (x^2) = 1 := by unfold ser; simp
  rw [one, mul_one] at s
  have p := inv_const.pos
  have sz := inv_size
  have xK : x*2^K*2^224 = M*2^201 := by
    rw [hx, pow_add, show (2:ℝ)^224 = 2^23*2^201 by norm_num]; field_simp
  -- The cubic term.
  have cube : |1/π*(arctan x - x)*2^K*2^224| ≤ 0.31831*((M:ℝ)^3*2^103/3) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos p, abs_of_pos (show (0:ℝ) < 2^K by positivity),
      abs_of_pos (show (0:ℝ) < 2^224 by positivity)]
    calc 1/π * |arctan x - x| *2^K*2^224 ≤ 0.31831*(x^(2*1+1)/(2*((1:ℕ):ℝ)+1))*2^K*2^224 := by
          gcongr; exact sz.2.le
      _ = 0.31831*((x*2^K*2^224)*x^2/3) := by push_cast; ring
      _ ≤ 0.31831*((x*2^K*2^224)*(M/2^49)^2/3) := by gcongr
      _ = _ := by rw [xK, show (2:ℝ)^201 = 2^98*2^103 by norm_num]; field_simp
  have a3 : |(1/π*2^200 - invPi)*(M*2)| ≤ 2^94*(2^24*2) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ M*2 by positivity)]
    gcongr
    refine inv_const.near.trans ?_
    calc 1/π*(2:ℝ)^94 ≤ 1*2^94 := by gcongr; exact inv_const.one
      _ = _ := one_mul _
  have rat : ((rate*M : ℕ) : ℝ) = invPi*(M*2) := by unfold rate; push_cast; ring
  have e : 1/π*arctan x*2^K*2^224 - ((rate*M : ℕ) : ℝ) =
      1/π*(arctan x - x)*2^K*2^224 + (1/π*2^200 - invPi)*(M*2) := by
    rw [rat]
    linear_combination (1/π)*xK
  rw [← hx, e]
  refine (abs_add_le _ _).trans ((add_le_add cube a3).trans ?_)
  unfold roomOf cross
  split
  · rename_i c
    have c : (M:ℝ) ≤ 13176795 := by exact_mod_cast c.le
    have : (M:ℝ)^3 ≤ 13176795^3 := by gcongr
    push_cast; norm_num at this ⊢; linarith
  · have : (M:ℝ)^3 ≤ (2^24)^3 := by gcongr
    push_cast; norm_num at this ⊢; linarith

theorem tiny_nearest {a : W} (n0 : 0 < a.toNat) (h : a.toNat < 0x33000000) :
    Nearest (1/π*arctan (real a)) (AsIf.Atanpi.tinyOf a) := by
  obtain ⟨M, K, m1, m2, k26, k149, q, k, v⟩ := AsIf.Sincos.split_spec n0 h
  have r : real a = (M:ℝ)/2^(23+K) := by
    rw [real_of_code (by omega), div_eq_div_iff (by positivity) (by positivity), pow_add,
      show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    have v' : (value F.n a.toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    linear_combination (2:ℝ)^23*v'
  have e : asif_df_mul_f invPair (AsIf.Sincos.splitOf a).1 = scaled M := by
    unfold scaled
    rw [← q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨p1, p2, p3, p4⟩ := product_spec m1 m2
  have near := tiny_near m1 m2 k26
  rw [← r] at near
  unfold AsIf.Atanpi.tinyOf
  rw [e]
  obtain ⟨t, ht⟩ : ∃ t, t = 1/π*arctan (real a)*2^K*2^224 := ⟨_, rfl⟩
  rw [← ht] at near
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = ⌊t⌋ := ⟨_, rfl⟩
  have f1 : (P:ℝ) ≤ t := by rw [hP]; exact Int.floor_le t
  have f2 : t < P + 1 := by rw [hP]; exact Int.lt_floor_add_one t
  obtain ⟨n1, n2⟩ := abs_le.mp near
  have hp : (P - (rate*M : ℕ)).natAbs ≤ roomOf M := by
    have : |(P:ℝ) - ((rate*M : ℕ) : ℝ)| ≤ roomOf M := by rw [abs_le]; constructor <;> linarith
    have : |P - ((rate*M : ℕ) : ℤ)| ≤ (roomOf M : ℤ) := by exact_mod_cast this
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have all : ∃ u ∈ tinies, u.m0 ≤ M ∧ M < u.m1 ∧ (if u.low then 151 ≤ K + u.a else K + u.a ≤ 150) := by
    unfold tinies
    simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false]
    simp only [reduceIte, Bool.false_eq_true]
    omega
  obtain ⟨u, hu, lo, hi, kind⟩ := all
  have right := tiny_right hu lo hi p1 p2 p3 k k149 p4 hp kind
  refine nearest_of_right right ?_
  rw [show 200+8*3 = 224 by norm_num, show 120+8*3 = 144 by norm_num, pow_zero, mul_one, mul_one]
  rw [← ht, abs_le]
  constructor <;> linarith [show (1:ℝ) ≤ 2^144 by norm_num]

/-! ### Large inputs and the table -/

theorem half_cuts : cut ((0x3f000000#32 : BitVec 32).toNat - 1) = 33554431/2^26 ∧
    cut (0x3f000000#32 : BitVec 32).toNat = 16777217/2^25 := by
  unfold cut
  rw [show mid ((0x3f000000#32 : BitVec 32).toNat - 1) = 33554431*2^124 by decide +kernel,
    show mid (0x3f000000#32 : BitVec 32).toNat = 16777217*2^125 by decide +kernel]
  push_cast
  constructor <;> norm_num

/-- Large inputs give `1/2`. -/
theorem large_nearest {x : ℝ} (h : 2^25 ≤ x) : Nearest (1/π*arctan x) 0x3f000000#32 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h
  have i := arctan_inv_of_pos x0
  have l := (abs_le.mp (arctan_lipschitz x⁻¹ 0)).2
  have s : |x⁻¹ - 0| ≤ 1/2^25 := by
    rw [_root_.sub_zero, abs_of_nonneg (by positivity), ← one_div]; gcongr
  rw [arctan_zero, _root_.sub_zero] at l
  have at0 : 0 < arctan x⁻¹ := arctan_pos.mpr (by positivity)
  have sz := inv_size
  have e : 1/π*arctan x = 1/2 - 1/π*arctan x⁻¹ := by
    have := pi_pos
    rw [i]; field_simp; ring
  have b1 : 0 < 1/π*arctan x⁻¹ := mul_pos inv_const.pos at0
  have b2 : 1/π*arctan x⁻¹ ≤ 0.31831*(1/2^25) := by
    gcongr
    · exact sz.2.le
    · exact l.trans s
  rw [e]
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [half_cuts.1]; linarith
  · rw [half_cuts.2]; linarith

theorem half_nearest : Nearest (1/2) 0x3f000000#32 := by
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [half_cuts.1]; norm_num
  · rw [half_cuts.2]; norm_num

/-- An entry of the table. -/
theorem table_nearest {l : List (BitVec 32)} (hl : l ∈ ASIF_HARD_ATANPI) :
    Nearest (1/π*arctan (real (at1 l 0#32))) (at1 l 1#32) := by
  have t := List.all_eq_true.mp table_ok _ (List.mem_map_of_mem hl)
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at t
  obtain ⟨⟨t, lo⟩, hi⟩ := t
  have r := (real_code (a := at1 l 0#32) rfl rfl (by omega) (by omega)).1
  have ex := exact_near' inv_const ((at1 l 0#32).toNat/2^23) (show 0 < 2^23 + (at1 l 0#32).toNat%2^23 by omega)
  rw [← r] at ex
  exact nearest_inside t ex

/-- The result for `|x|`, and its sign. -/
theorem parts {x : BitVec 32} (f : x.toNat % 2^31 < 0x7f800000) (z : x.toNat % 2^31 ≠ 0) :
    ∃ y, Nearest (1/π*arctan (real (mag x))) y ∧ as_if_atanpif_cr x = sign x ||| y := by
  have m := mag_toNat x
  have fm : finite (mag x) := by unfold finite; rw [F_sign, F_inf, m]; omega
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x4c000000 with t | t
  · rcases eq_next (by omega) t with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · exact ⟨_, e ▸ table_nearest hl, r⟩
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x33000000 with s | s
    · exact ⟨_, tiny_nearest (by omega) (by omega), r.trans (next_tiny s)⟩
    · refine ⟨_, main_nearest fm (by omega) (by omega) fun c => n ?_, r.trans (next_main s)⟩
      unfold table at c
      rw [List.map_map] at c
      obtain ⟨l, hl, e⟩ := List.mem_map.mp c
      exact List.mem_map.mpr ⟨l, hl, BitVec.eq_of_toNat_eq e⟩
  · refine ⟨_, large_nearest ?_, eq_large t f.le⟩
    have v := value_le.mpr t
    rw [show value F.n 0x4c000000 = 2^174 by decide +kernel, ← m] at v
    have v : (2:ℝ)^174 ≤ value F.n (mag x).toNat := by exact_mod_cast v
    rw [real_of_code (by omega)]
    calc (2:ℝ)^25 = 2^174/2^149 := by norm_num
      _ ≤ _ := by gcongr

end AsIfReal.Atanpi

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

/-- **Every finite input.** A zero is returned with its sign. -/
theorem atanpif_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_atanpif_cr x = x) ∨ Rounds (arctan (real x)/π) (as_if_atanpif_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := real_sign x
  by_cases z : x.toNat % 2^31 = 0
  · refine .inl ⟨?_, AsIf.Atanpi.eq_zero z⟩
    rw [m, z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div] at rm
    rw [sg, rm]; simp
  · right
    obtain ⟨y, n, e⟩ := Atanpi.parts f z
    have pos : 0 < 1/π*arctan (real (AsIf.Atan.mag x)) := by
      refine mul_pos Atanpi.inv_const.pos (arctan_pos.mpr ?_)
      have : 0 < value F.n (AsIf.Atan.mag x).toNat := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fun c => by
        have := (value_le (i := (AsIf.Atan.mag x).toNat) (j := 0)).mp c; omega)
      rw [rm]; positivity
    have r := rounds_flip pos n (AsIf.Sincos.neg? x)
    rw [e, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x,
      AsIf.Sincos.or_sign (by have := n.1; omega), sg]
    split at r <;> rename_i c
    · rwa [ite_eq_left c, arctan_neg, div_eq_mul_one_div, mul_comm, mul_neg]
    · rwa [ite_eq_right c, div_eq_mul_one_div, mul_comm]

/-- The infinities give `1/2`, the limit, with their sign. -/
theorem atanpif_infinity : as_if_atanpif_cr 0x7f800000#32 = 0x3f000000#32 ∧
    as_if_atanpif_cr 0xff800000#32 = 0xbf000000#32 ∧ Nearest (1/2) 0x3f000000#32 :=
  ⟨by decide +kernel, by decide +kernel, Atanpi.half_nearest⟩

/-- A NaN gives the default NaN. -/
theorem atanpif_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_atanpif_cr x = 0x7fc00000#32 := by
  rw [AsIf.Atanpi.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

end AsIfReal
