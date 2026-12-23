import AsIfReal.Erfcf
import AsIf.MathCore.NormcdfAll
import AsIf.MathCore.RsqrtTools

/-!
**The C function `as_if_normcdff_cr` rounds the distribution function of the normal distribution correctly for every
binary32 input.** Mathlib has no name for it, so it is the integral here, and `Normcdf.normcdf_erfc` relates it to `erfc`.
-/

set_option autoImplicit false

namespace AsIfReal
open Real MeasureTheory Set

/-- The distribution function of the standard normal distribution. -/
noncomputable def normcdf (x : ℝ) : ℝ := (√(2*π))⁻¹ * ∫ t in Iic x, exp (-t^2/2)

namespace Normcdf

theorem two_pos' : 0 < √2 := sqrt_pos.mpr (by norm_num)
theorem two_sq : √2^2 = 2 := sq_sqrt (by norm_num)
theorem two_low : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
theorem two_high : √2 ≤ 1.41422 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem normcdf_erfc (x : ℝ) : normcdf x = 1/2*erfc (-(x/√2)) := by
  have s2 := two_pos'
  have a := integral_comp_neg_Iic x fun t : ℝ => exp (-t^2/2)
  simp only [neg_sq] at a
  have b := integral_comp_mul_left_Ioi (fun t : ℝ => exp (-t^2)) (-x) (inv_pos.mpr s2)
  have c (t : ℝ) : -((√2)⁻¹*t)^2 = -t^2/2 := by rw [mul_pow, inv_pow, two_sq]; ring
  simp only [c, inv_inv, smul_eq_mul] at b
  rw [normcdf, a, b, Erf.erfc_eq, sqrt_mul (by norm_num), show (√2)⁻¹*(-x) = -(x/√2) by ring]
  have p : 0 < √π := sqrt_pos.mpr pi_pos
  generalize (∫ t in Ioi (-(x/√2)), exp (-t^2)) = J
  fractions

end Normcdf
end AsIfReal

namespace AsIfReal.Normcdf
open AsIf AsIf.Ncdf AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Poly Real Softsign AsIfReal.Erf
open AsIf.Erf (Test Band Piece chain chain_spec horner headT segT segNo reach head_ok seg_ok seg_length seg_spec kappa
  wordOf centers headGap segGap inside)
open AsIfReal.Erff (code_real wordOf_eq segGap' seg_room)
open AsIfReal.Erfcf (erf_half erf_three erfc_small word_cuts)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The two sides -/

noncomputable def root : ℝ := 1/√(2*π)

/-- `Φ(-a)` or `Φ(a)`. -/
noncomputable def side (neg : Bool) (a : ℝ) : ℝ := cond neg (tailAt 1 root a) (1 - tailAt 1 root a)

theorem tail_half (a : ℝ) : tailAt 1 root a = 1/2*erfc (a/√2) := by
  have s2 := two_pos'
  have p : 0 < √π := sqrt_pos.mpr pi_pos
  have h : √(((1:ℕ):ℝ)/2) = (√2)⁻¹ := by rw [Nat.cast_one, one_div, sqrt_inv]
  have e : -(((1:ℕ):ℝ)*a^2)/2 = -(a/√2)^2 := by rw [div_pow, two_sq]; push_cast; ring
  rw [tailAt, mills, h, root, sqrt_mul (by norm_num), erfc_eq_erfcx, show (√2)⁻¹*a = a/√2 by ring, e]
  generalize erfcx (a/√2) = E
  generalize exp (-(a/√2)^2) = X
  field_simp

theorem normcdf_side (neg : Bool) (a : ℝ) : normcdf (cond neg (-a) a) = side neg a := by
  cases neg
  · rw [Bool.cond_false, side, Bool.cond_false, normcdf_erfc, erfc_neg, tail_half]; ring
  · rw [Bool.cond_true, side, Bool.cond_true, normcdf_erfc, tail_half, show -(-a/√2) = a/√2 by ring]

noncomputable def half (neg : Bool) : ℝ := cond neg (-(1/2)) (1/2)

theorem half_abs (neg : Bool) : |half neg| = 1/2 := by cases neg <;> norm_num [half]

theorem side_erf (neg : Bool) (a : ℝ) : side neg a = 1/2 + half neg*erf (a/√2) := by
  cases neg <;> simp only [side, half, Bool.cond_true, Bool.cond_false, tail_half, erfc] <;> ring

theorem root_pos : 0 ≤ root := by unfold root; positivity

theorem root_near : |root - rootInv/2^98| ≤ 1/2^97 := by
  have p := pi_pos
  have s8 : root^2*8 = (2/√π)^2 := by
    rw [root, div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt p.le]; field_simp; norm_num
  have k := abs_le.mp kappa_near
  have u : (kappa+2)^2 ≤ 8*(rootInv+2)^2 := by decide +kernel
  have l : 8*(rootInv-2)^2 ≤ (kappa-2)^2 := by decide +kernel
  have k2 : 2 ≤ kappa := by decide +kernel
  have r2 : 2 ≤ rootInv := by decide +kernel
  have F0 := factor_pos.le
  have R0 := root_pos
  generalize 2/√π = F at *
  generalize root = R at *
  generalize kappa = κ at *
  generalize rootInv = ρ at *
  have u : ((κ:ℝ)+2)^2 ≤ 8*((ρ:ℝ)+2)^2 := by exact_mod_cast u
  have l : 8*((ρ:ℝ)-2)^2 ≤ ((κ:ℝ)-2)^2 := by
    have : ((8*(ρ-2)^2 : ℕ) : ℝ) ≤ (((κ-2)^2 : ℕ) : ℝ) := by exact_mod_cast l
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub r2, Nat.cast_sub k2] at this
    exact_mod_cast this
  have k2 : (2:ℝ) ≤ κ := by exact_mod_cast k2
  have r2 : (2:ℝ) ≤ ρ := by exact_mod_cast r2
  have P : (0:ℝ) < 2^98 := by positivity
  have e : (1:ℝ)/2^97 = 2/2^98 := by norm_num
  rw [e] at k ⊢
  have f1 : F*2^98 ≤ κ+2 := by
    have : F ≤ (κ+2)/2^98 := by rw [add_div]; linarith
    rwa [le_div_iff₀ P] at this
  have f2 : κ-2 ≤ F*2^98 := by
    have : (κ-2)/2^98 ≤ F := by rw [sub_div]; linarith
    rwa [div_le_iff₀ P] at this
  have g1 : (F*2^98)^2 ≤ (κ+2)^2 := pow_le_pow_left₀ (by positivity) f1 2
  have g2 : (κ-2)^2 ≤ (F*2^98)^2 := pow_le_pow_left₀ (by linarith) f2 2
  have s : (F*2^98)^2 = 8*(R*2^98)^2 := by rw [mul_pow, ← s8]; ring
  rw [s] at g1 g2
  have h1 : R*2^98 ≤ ρ+2 := le_of_sq_le_sq (by linarith) (by linarith)
  have h2 : ρ-2 ≤ R*2^98 := le_of_sq_le_sq (by linarith) (by positivity)
  rw [← div_le_iff₀ P, sub_div] at h2
  rw [← le_div_iff₀ P, add_div] at h1
  rw [abs_le]; constructor <;> linarith

theorem root_two : root ≤ 2 := by
  have h := (abs_le.mp root_near).2
  have k : (rootInv:ℝ)/2^98 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by decide +kernel : rootInv ≤ 1*2^98)
  norm_num at *; linarith

theorem tail_anti : Antitone (tailAt 1 root) := fun _ _ h => mul_le_mul_of_nonneg_left (antitone_tail (by norm_num) h) root_pos

theorem tail_pos (a : ℝ) : 0 < tailAt 1 root a := by
  rw [tail_half]; have := erfc_pos (a/√2); positivity

/-! ### Patches with an absolute bound -/

/-- The polynomial of a patch. -/
theorem side_line {neg : Bool} {i g m : ℕ} (hi : i ≤ limOf 1) (hg : 5 ≤ g) (m1 : i*2^(g-5) ≤ m+2^(g-5))
    (m2 : m ≤ (i+1)*2^(g-5)) :
    |side neg ((m:ℝ)/2^g) - (eval (sideLine neg 1 rootInv i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ)/2^(sideScale 1 i g)| ≤
      (((2^(tailScale g-77) : ℕ) : ℤ) : ℝ)/2^(sideScale 1 i g) := by
  have h := line_value (.inl rfl) root_near root_pos root_two hi hg m1 m2
  change _ ≤ _/2^(sideScale 1 i g) at h
  rw [show tailScale g+(gaussAt 1 i).2 = sideScale 1 i g from rfl] at h
  cases neg with
  | true => exact h
  | false =>
    have e : ((eval (sideLine false 1 rootInv i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℤ) : ℝ) =
        2^(sideScale 1 i g) - (eval (tailLine 1 rootInv i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℤ) := by
      rw [← ev_int, ← ev_int, sideLine, sideOf, Bool.cond_false, ev_plus, ev_scaled, ev, ev]
      push_cast; ring
    rw [e, side, Bool.cond_false]
    generalize (eval (tailLine 1 rootInv i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ) = S at *
    generalize sideScale 1 i g = U at *
    have P : (0:ℝ) < 2^U := by positivity
    rw [sub_div, div_self P.ne', show 1 - tailAt 1 root ((m:ℝ)/2^g) - (1 - S/2^U) = -(tailAt 1 root ((m:ℝ)/2^g) - S/2^U) by ring,
      abs_neg]
    exact h

theorem line_small (i g : ℕ) : (((2^(tailScale g-77) : ℕ) : ℤ) : ℝ)/2^(sideScale 1 i g) ≤ 1/2^77 := by
  have e : sideScale 1 i g = (tailScale g-77)+77+(gaussAt 1 i).2 := by unfold sideScale tailScale; omega
  have one : (1:ℝ) ≤ 2^(gaussAt 1 i).2 := one_le_pow₀ (by norm_num)
  rw [e, pow_add, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have P : (0:ℝ) < 2^(tailScale g-77)*2^77 := by positivity
  nlinarith

theorem side_mono {neg : Bool} {x y z : ℝ} (h : x ≤ y) (h' : y ≤ z) :
    (side neg x ≤ side neg y ∧ side neg y ≤ side neg z) ∨ (side neg z ≤ side neg y ∧ side neg y ≤ side neg x) := by
  have a := tail_anti h
  have b := tail_anti h'
  cases neg
  · left; simp only [side, Bool.cond_false]; constructor <;> linarith
  · right; simp only [side, Bool.cond_true]; exact ⟨b, a⟩

/-- **The inputs of a patch.** -/
theorem side_nearest {neg : Bool} {sl fl g : ℕ} (g5 : 5 ≤ g) {tk : Test} (ts : tk.Sound) {p : Patch}
    (ok : p.sideClear tk neg 1 rootInv sl fl g = true)
    (i1 : p.i ≤ limOf 1) {hard : List W} {code : W → (W → Bool) → Bool} (runs : p.sideRuns neg 1 rootInv g hard code = true)
    {m : ℕ} (m1 : p.first ≤ m) (m2 : m < p.last) (soft : wordOf g m ∉ hard) {y : W}
    (sound : ∀ k : W → Bool, code (wordOf g m) k = true → k y = true) {V : ℝ}
    (hV : |V - side neg ((m:ℝ)/2^g)| + 1/2^77 ≤ (sl*((m:ℝ)/2^g) + fl)/2^60) (N : Nearest V y) :
    Nearest (side neg ((m:ℝ)/2^g)) y := by
  obtain ⟨p1, p2, cover, ok⟩ := Patch.sideClear_spec ts ok
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  by_cases skip : m ∈ u.band.skip
  · exact inside_nearest (sound _ (Patch.sideRuns_spec runs hu skip uh soft)) (side_line i1 g5 (by omega) (by omega))
  have P : (0:ℝ) < 2^g := by positivity
  have near (k : ℕ) (k1 : u.band.lo ≤ k) (k2 : k < u.band.lo+u.band.n) :
      |ev (sideLine neg 1 rootInv p.i g) (((k:ℤ)-((p.i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(sideScale 1 p.i g) - side neg ((k:ℝ)/2^g)| ≤
        1/2^77 := by
    rw [ev_int, abs_sub_comm]
    exact (side_line i1 g5 (by omega) (by omega)).trans (line_small _ _)
  have N : Nearest ((2:ℝ)^(0:ℤ)*V) y := by simpa using N
  suffices h : Nearest ((2:ℝ)^(0:ℤ)*side neg ((m:ℝ)/2^g)) y by simpa using h
  refine fine_nearest ok (f := fun k => side neg ((k:ℝ)/2^g)) near (e2 := (sl*((m:ℝ)/2^g) + fl)/2^60 - 1/2^77) ?_ ul uh skip ?_
    (by linarith) N
  · rw [ug, add_sub_cancel]
    push_cast
    have e : ((sl:ℝ)*(u.band.lo+u.band.n) + fl*2^g)/2^(60+g) = (sl*(((u.band.lo:ℝ)+u.band.n)/2^g) + fl)/2^60 := by
      rw [pow_add]; field_simp
    have le : (m:ℝ) ≤ (u.band.lo:ℝ)+u.band.n := by exact_mod_cast uh.le
    rw [e]; gcongr
  · have a : (u.band.lo:ℝ)/2^g ≤ (m:ℝ)/2^g := by
      have : (u.band.lo:ℝ) ≤ m := by exact_mod_cast ul
      gcongr
    have b : (m:ℝ)/2^g ≤ (u.band.last:ℝ)/2^g := by
      have : (m:ℝ) ≤ u.band.last := by exact_mod_cast (by unfold Band.last; omega : m ≤ u.band.last)
      gcongr
    exact side_mono a b

theorem sideAt_nearest {neg : Bool} {i g m : ℕ} {y : W} (h : sideAt neg 1 rootInv i g m y = true) (hi : i ≤ limOf 1)
    (hg : 5 ≤ g) : Nearest (side neg ((m:ℝ)/2^g)) y := by
  obtain ⟨m1, m2, h⟩ := sideAt_spec h
  exact inside_nearest h (side_line hi hg m1 m2)

/-! ### The quotient by `√2` -/

/-- `1/√2` as a pair. -/
def inv2 : DF := ⟨0x3f3504f3#32, 0x324fe77a#32⟩

theorem inv2_near : Ok inv2 ∧ |dv inv2*√2 - 1| ≤ 153/1000/2^48 ∧ 0.7071 ≤ real inv2.hi ∧ real inv2.hi ≤ 0.70711 := by
  have h : real 0x3f3504f3#32 = 0xb504f3/2^24 := by
    unfold real; rw [show val 0x3f3504f3#32 = 0xb504f3*2^125 by decide +kernel]; push_cast; norm_num
  have l : real 0x324fe77a#32 = 0xcfe77a/2^50 := by
    unfold real; rw [show val 0x324fe77a#32 = 0xcfe77a*2^99 by decide +kernel]; push_cast; norm_num
  have d : dv inv2 = 0xb504f3/2^24 + 0xcfe77a/2^50 := by unfold dv inv2; rw [h, l]
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, ?_, ?_, ?_⟩
  · unfold inv2; rw [h, l]; norm_num
  · have u : √2 ≤ (1+153/1000/2^48)/(0xb504f3/2^24 + 0xcfe77a/2^50) := sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    have v : (1-153/1000/2^48)/(0xb504f3/2^24 + 0xcfe77a/2^50) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    rw [le_div_iff₀ (by positivity)] at u
    rw [div_le_iff₀ (by positivity)] at v
    rw [d, abs_le]; constructor <;> linarith
  · unfold inv2; rw [h]; norm_num
  · unfold inv2; rw [h]; norm_num

theorem arg_near {a : W} (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 2^24) :
    Ok (arg a) ∧ |dv (arg a) - real a/√2| ≤ 217/100/2^48*(real a/√2) := by
  obtain ⟨o, near, h0, h1⟩ := inv2_near
  have s2 := two_pos'
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have hp : 0 < real inv2.hi := by linarith
  have p : |real inv2.hi*real a| = real inv2.hi*real a := abs_of_pos (by positivity)
  have p0 : 1/2*real a ≤ real inv2.hi*real a := by gcongr; linarith
  have p1 : real inv2.hi*real a ≤ 1*real a := by gcongr; linarith
  obtain ⟨⟨z, pz⟩, -, e⟩ := mulf_real o fa (by rw [p]; norm_num at *; linarith) (by rw [p]; norm_num at *; linarith)
  rw [p] at e
  refine ⟨(ok_of_pair pz).1, ?_⟩
  change |dv (arg a) - _| ≤ _ at e
  obtain ⟨Y, hY⟩ : ∃ Y, Y = real a/√2 := ⟨_, rfl⟩
  have aY : real a = √2*Y := by rw [hY]; field_simp
  rw [← hY]
  rw [aY] at e pos
  have Y0 : 0 < Y := by rw [hY]; rw [← aY] at pos; positivity
  have k : real inv2.hi*√2 ≤ 1.0001 := by
    calc real inv2.hi*√2 ≤ 0.70711*1.41422 := mul_le_mul h1 two_high s2.le (by norm_num)
      _ ≤ _ := by norm_num
  have k : real inv2.hi*(√2*Y) ≤ 1.0001*Y := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right k Y0.le
  have n : |(dv inv2*√2 - 1)*Y| ≤ 153/1000/2^48*Y := by
    rw [abs_mul, abs_of_pos Y0]; exact mul_le_mul_of_nonneg_right near Y0.le
  have t := abs_add_le (dv (arg a) - dv inv2*(√2*Y)) ((dv inv2*√2 - 1)*Y)
  rw [show dv (arg a) - dv inv2*(√2*Y) + (dv inv2*√2 - 1)*Y = dv (arg a) - Y by ring] at t
  norm_num [-abs_mul] at *; linarith

/-- The high word, compared with twice the quotient. -/
theorem arg_high {a : W} (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 2^24) :
    (1-3/2^24)*(√2*real a) ≤ 2*real (arg a).hi ∧ 2*real (arg a).hi ≤ (1+3/2^24)*(√2*real a) ∧
    (1-1/2^40)*(√2*real a) ≤ 2*dv (arg a) ∧ 2*dv (arg a) ≤ (1+1/2^40)*(√2*real a) := by
  obtain ⟨o, e⟩ := arg_near fa lo hi
  have s2 := two_pos'
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have q : real a/√2 = √2*real a/2 := by
    rw [div_eq_div_iff s2.ne' (by norm_num)]; linear_combination (-real a)*two_sq
  rw [q] at e
  have P0 : 0 < √2*real a := by positivity
  generalize √2*real a = P at *
  have e := abs_le.mp e
  have d0 : 0 < dv (arg a) := by norm_num at *; linarith
  have pp := parts_of o
  rw [abs_of_pos d0] at pp
  have l := abs_le.mp pp.2
  have d : dv (arg a) = real (arg a).hi + real (arg a).lo := rfl
  generalize real (arg a).hi = H at *
  generalize real (arg a).lo = L at *
  rw [d] at e pp l ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith

theorem lt_side {x y : ℝ} (y0 : 0 ≤ y) (h : 2*x^2 < y^2) : √2*x < y := by
  refine lt_of_pow_lt_pow_left₀ 2 y0 ?_
  rw [mul_pow, two_sq]; exact h
theorem le_side {x y : ℝ} (y0 : 0 ≤ y) (h : 2*x^2 ≤ y^2) : √2*x ≤ y := by
  refine le_of_sq_le_sq ?_ y0
  rw [mul_pow, two_sq]; exact h
theorem side_lt {x y : ℝ} (x0 : 0 ≤ x) (h : y^2 < 2*x^2) : y < √2*x := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, two_sq]; exact h
theorem side_le {x y : ℝ} (x0 : 0 ≤ x) (h : y^2 ≤ 2*x^2) : y ≤ √2*x := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, two_sq]; exact h

/-- The words for which the branches are chosen. -/
structure Mid (a : W) : Prop where
  lo : 0x32800000 ≤ a.toNat
  hi : a.toNat < 0x4169999a

theorem Mid.fin {a : W} (h : Mid a) : finite a := by
  have := h.hi
  unfold finite; rw [F_sign, F_inf]; omega

theorem Mid.real_eq {a : W} (h : Mid a) : real a*2^149 = value F.n a.toNat := by
  rw [Atan.real_of_code (by have := h.hi; omega)]; field_simp

theorem Mid.size {a : W} (h : Mid a) : 1/2^26 ≤ real a ∧ real a < 14.61 := by
  have l : value F.n 0x32800000 ≤ value F.n a.toNat := value_le.mpr h.lo
  have u : value F.n a.toNat < value F.n 0x4169999a := Nat.lt_of_not_le fun c => by
    have := value_le.mp c; have := h.hi; omega
  rw [show value F.n 0x32800000 = 2^123 by decide +kernel] at l
  rw [show value F.n 0x4169999a = 0xe9999a*2^129 by decide +kernel] at u
  have l : ((2^123 : ℕ) : ℝ) ≤ value F.n a.toNat := by exact_mod_cast l
  have u : (value F.n a.toNat : ℝ) < ((0xe9999a*2^129 : ℕ) : ℝ) := by exact_mod_cast u
  rw [← h.real_eq] at l u
  push_cast at l u
  constructor <;> norm_num at * <;> linarith

theorem Mid.high {a : W} (h : Mid a) :
    (1-3/2^24)*(√2*real a) ≤ 2*real (arg a).hi ∧ 2*real (arg a).hi ≤ (1+3/2^24)*(√2*real a) ∧
    (1-1/2^40)*(√2*real a) ≤ 2*dv (arg a) ∧ 2*dv (arg a) ≤ (1+1/2^40)*(√2*real a) := by
  obtain ⟨s0, s1⟩ := h.size
  exact arg_high h.fin (le_trans (by norm_num) s0) (s1.le.trans (by norm_num))

theorem Mid.near {a : W} (h : Mid a) : Ok (arg a) ∧ |dv (arg a) - real a/√2| ≤ 217/100/2^48*(real a/√2) := by
  obtain ⟨s0, s1⟩ := h.size
  exact arg_near h.fin (le_trans (by norm_num) s0) (s1.le.trans (by norm_num))

theorem val_half {w : W} {n : ℕ} : val w < ((n*2^148 : ℕ) : ℤ) ↔ 2*real w < n := by
  have e : 2*real w = (val w : ℝ)/2^148 := by unfold real; rw [show (2:ℝ)^149 = 2*2^148 by norm_num]; field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- The high word of the quotient is compared with `k/2` like the input with `crossWord k`. -/
theorem cross {a : W} (ha : Mid a) {k : ℕ} (hk : k < 8) :
    flt (arg a).hi (halfWord (k+1)) = decide (a.toNat < crossWord (k+1)) := by
  have w : crossWord (k+1) < 2^31 ∧ 5 ≤ crossWord (k+1) := by interval_cases k <;> decide
  by_cases c : crossWord (k+1) ≤ a.toNat+4 ∧ a.toNat < crossWord (k+1)+4
  · have h := cross_near k hk (a.toNat+4-crossWord (k+1)) (by omega)
    have e : BitVec.ofNat 32 (crossWord (k+1) + (a.toNat+4-crossWord (k+1)) - 4) = a := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; have := a.isLt; omega
    rw [e] at h
    rw [h]
    exact decide_eq_decide.mpr (by omega)
  obtain ⟨h1, h2, -, -⟩ := ha.high
  obtain ⟨fw, vw⟩ := half_words k hk
  have fh := ha.near.1.hi
  have r := ha.real_eq
  have r0 : 0 ≤ √2*(value F.n a.toNat : ℝ) := by positivity
  have s2 := two_pos'
  rw [Bool.eq_iff_iff, flt_iff fh fw, vw, decide_eq_true_eq, val_half]
  obtain ⟨f1, f2⟩ := cross_far k hk
  have rr : √2*real a*2^149 = √2*(value F.n a.toNat : ℝ) := by rw [← r]; ring
  rcases Nat.lt_or_ge a.toNat (crossWord (k+1)) with l | l
  · refine ⟨fun _ => l, fun _ => ?_⟩
    have v : value F.n a.toNat ≤ value F.n (crossWord (k+1) - 5) := value_le.mpr (by omega)
    generalize value F.n (crossWord (k+1) - 5) = V at *
    have v : √2*(value F.n a.toNat : ℝ) ≤ √2*V := mul_le_mul_of_nonneg_left (by exact_mod_cast v) s2.le
    have f1 : 2*((V:ℝ)*(2^24+3))^2 < (((k:ℝ)+1)*2^149*2^24)^2 := by exact_mod_cast f1
    have s := lt_side (by positivity) f1
    rw [← rr] at v
    generalize √2*real a = P at *
    have s : √2*(V:ℝ)*(2^24+3) < ((k:ℝ)+1)*2^149*2^24 := by linarith
    generalize √2*(V:ℝ) = Q at *
    push_cast
    norm_num at *; linarith
  · refine ⟨fun h => ?_, fun h => absurd h (by omega)⟩
    exfalso
    have v : value F.n (crossWord (k+1) + 4) ≤ value F.n a.toNat := value_le.mpr (by omega)
    generalize value F.n (crossWord (k+1) + 4) = V at *
    have v : √2*(V:ℝ) ≤ √2*(value F.n a.toNat : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast v) s2.le
    have f2 : (((k:ℝ)+1)*2^149*2^24)^2 < 2*((V:ℝ)*(2^24-3))^2 := by
      have e : ((2^24-3 : ℕ) : ℝ) = 2^24-3 := by norm_num
      rw [← e]; exact_mod_cast f2
    have s := side_lt (by have : (0:ℝ) ≤ 2^24-3 := by norm_num
                          positivity) f2
    rw [← rr] at v
    generalize √2*real a = P at *
    have s : ((k:ℝ)+1)*2^149*2^24 < √2*(V:ℝ)*(2^24-3) := by linarith
    generalize √2*(V:ℝ) = Q at *
    push_cast at h
    norm_num at *; linarith

/-- The pair is on the same side of `k/2` as the high word, except at the four words of `specials`. -/
theorem exact_below {a : W} (ha : Mid a) {k : ℕ} (hk : k < 8) (h : a.toNat < crossWord (k+1)) : 2*dv (arg a) ≤ k+1 := by
  obtain ⟨-, -, -, h4⟩ := ha.high
  have r := ha.real_eq
  have s2 := two_pos'
  have rr : √2*real a*2^149 = √2*(value F.n a.toNat : ℝ) := by rw [← r]; ring
  have f := (cross_exact k hk).1
  have v : value F.n a.toNat ≤ value F.n (crossWord (k+1) - 1) := value_le.mpr (by omega)
  generalize value F.n (crossWord (k+1) - 1) = V at *
  have v : √2*(value F.n a.toNat : ℝ) ≤ √2*V := mul_le_mul_of_nonneg_left (by exact_mod_cast v) s2.le
  have f : 2*((V:ℝ)*(2^40+1))^2 ≤ (((k:ℝ)+1)*2^149*2^40)^2 := by exact_mod_cast f
  have s := le_side (by positivity) f
  rw [← rr] at v
  generalize √2*real a = P at *
  have s : √2*(V:ℝ)*(2^40+1) ≤ ((k:ℝ)+1)*2^149*2^40 := by linarith
  generalize √2*(V:ℝ) = Q at *
  norm_num at *; linarith

theorem exact_above {a : W} (ha : Mid a) {k : ℕ} (hk : k < 7) (h : crossWord (k+1) ≤ a.toNat) (ns : a.toNat ∉ specials) :
    (k:ℝ)+1 ≤ 2*dv (arg a) ∧ (k:ℝ)+1 ≤ √2*real a := by
  obtain ⟨-, -, h3, -⟩ := ha.high
  have r := ha.real_eq
  have s2 := two_pos'
  have rr : √2*real a*2^149 = √2*(value F.n a.toNat : ℝ) := by rw [← r]; ring
  obtain ⟨-, f1, f2⟩ := cross_exact k (by omega)
  have f : ((k+1)*2^149*2^40)^2 ≤ 2*(value F.n a.toNat*(2^40-1))^2 := by
    rcases Nat.lt_or_ge (crossWord (k+1)) a.toNat with l | l
    · refine f1.trans ?_
      have v : value F.n (crossWord (k+1) + 1) ≤ value F.n a.toNat := value_le.mpr (by omega)
      gcongr
    · have e : a.toNat = crossWord (k+1) := Nat.le_antisymm l h
      rw [e] at ns ⊢
      rcases f2 with f | f | f
      · exact absurd f ns
      · exact absurd f hk.ne
      · exact f
  generalize (value F.n a.toNat) = V at *
  have f : (((k:ℝ)+1)*2^149*2^40)^2 ≤ 2*((V:ℝ)*(2^40-1))^2 := by
    have e : ((2^40-1 : ℕ) : ℝ) = 2^40-1 := by norm_num
    rw [← e]; exact_mod_cast f
  have s := side_le (by have : (0:ℝ) ≤ 2^40-1 := by norm_num
                        positivity) f
  have s : ((k:ℝ)+1)*2^149*2^40 ≤ √2*(V:ℝ)*(2^40-1) := by linarith
  rw [← rr] at s
  have P0 : 0 ≤ √2*real a := by have := ha.size.1; have : 0 ≤ real a := le_trans (by positivity) this
                                positivity
  generalize √2*real a = P at *
  constructor <;> norm_num at * <;> linarith

/-! ### The last steps of both polynomials -/

theorem factor_val (neg : Bool) : finite (cond neg (fneg 0x3f000000#32) 0x3f000000#32) ∧
    val (cond neg (fneg 0x3f000000#32) 0x3f000000#32) = cond neg (-1) 1*2^148 ∧
    real (cond neg (fneg 0x3f000000#32) 0x3f000000#32) = half neg := by
  have v : ∀ neg : Bool, finite (cond neg (fneg 0x3f000000#32) 0x3f000000#32) ∧
      val (cond neg (fneg 0x3f000000#32) 0x3f000000#32) = cond neg (-1) 1*2^148 := by
    intro neg; cases neg <;> exact ⟨by unfold finite; decide +kernel, by decide +kernel⟩
  refine ⟨(v neg).1, (v neg).2, ?_⟩
  unfold real
  rw [(v neg).2]
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false, half] <;> push_cast <;> norm_num

/-- Halving an even number of units is exact. -/
theorem half_exact (neg : Bool) {w : W} (fw : finite w) (h : 2 ∣ val w) :
    finite (fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) w) ∧
      real (fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) w) = half neg*real w := by
  obtain ⟨fc, vc, rc⟩ := factor_val neg
  obtain ⟨y, hy⟩ := h
  have sy : (cond neg (-1) 1*y).natAbs = y.natAbs := by cases neg <;> simp
  have fit : AsIf.EFT.Fits F (cond neg (-1) 1*y) := by
    obtain ⟨m, e, eq, hm, -, he⟩ := mantissa fw
    have yy : (val w).natAbs = 2*y.natAbs := by rw [hy, Int.natAbs_mul]; rfl
    rcases Nat.eq_zero_or_pos e with rfl | e0
    · exact fits_of (m/2) 0 (by rw [sy, Nat.pow_zero, Nat.mul_one]; rw [Nat.pow_zero, Nat.mul_one] at eq; omega) (by omega) (by omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e0
      refine fits_of m d ?_ hm.le (by omega)
      have k : m*2^(0+1+d) = 2*(m*2^d) := by rw [show 0+1+d = d+1 by omega, Nat.pow_succ 2 d]; ring
      rw [k] at eq; clear k
      rw [sy]
      generalize m*2^d = q at eq ⊢
      omega
  obtain ⟨f, v⟩ := mul_exact fc fw (y := cond neg (-1) 1*y) (by rw [vc, hy]; ring) fit
  refine ⟨f, ?_⟩
  rw [← rc]
  generalize cond neg (fneg 0x3f000000#32) 0x3f000000#32 = c at *
  have v : val (fmul c w) = cond neg (-1) 1*y := v
  unfold real
  rw [v, vc, hy]
  push_cast
  rw [show (2:ℝ)^149 = 2*2^148 by norm_num]
  field_simp; norm_num

/-- Otherwise the word is tiny. -/
theorem half_near (neg : Bool) {w : W} (fw : finite w) :
    finite (fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) w) ∧
      |real (fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) w) - half neg*real w| ≤ 1/2^140 := by
  by_cases h : 2 ∣ val w
  · obtain ⟨f, e⟩ := half_exact neg fw h
    refine ⟨f, ?_⟩
    rw [e, _root_.sub_self, abs_zero]; positivity
  obtain ⟨fc, -, rc⟩ := factor_val neg
  have small : (val w).natAbs ≤ 2^24 := by
    obtain ⟨m, e, eq, hm, -, -⟩ := mantissa fw
    rcases Nat.eq_zero_or_pos e with rfl | e0
    · rw [Nat.pow_zero, Nat.mul_one] at eq; omega
    · exfalso
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e0
      have k : m*2^(0+1+d) = 2*(m*2^d) := by rw [show 0+1+d = d+1 by omega, Nat.pow_succ 2 d]; ring
      rw [k] at eq; clear k
      generalize m*2^d = q at eq
      apply h; omega
  have rw' : |real w| ≤ 1/2^125 := by
    have s : ((val w).natAbs : ℝ) ≤ 2^24 := by exact_mod_cast small
    unfold real
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int, div_le_iff₀ (by positivity)]
    exact s.trans (by norm_num)
  have p : |half neg*real w| ≤ 1/2^126 := by
    rw [abs_mul, half_abs]
    calc 1/2 * |real w| ≤ 1/2*(1/2^125) := by gcongr
      _ = _ := by norm_num
  rw [← rc] at p ⊢
  obtain ⟨f, e⟩ := mul_real fc fw (p.trans (by norm_num))
  refine ⟨f, e.trans ?_⟩
  norm_num [-abs_mul] at *; linarith

theorem halve_eq (neg : Bool) (r : DF) : halve neg r = ⟨fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) r.hi,
    fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) r.lo⟩ := by cases neg <;> rfl

/-- One rounding of `1/2 ± r/2`. -/
theorem around_nearest (neg : Bool) {r : DF} (f : Fit 2 r) (top : neg = true → dv r ≤ 0.98) (low : neg = false → -(1/10) ≤ dv r) :
    ∃ V, Nearest V (around (halve neg r)) ∧ |V - (1/2 + half neg*dv r)| ≤ 1/2^139 := by
  obtain ⟨f1, e1⟩ := half_near neg f.hi
  obtain ⟨f2, e2⟩ := half_near neg f.lo
  have b1 := f.big
  have b2 := f.small
  rw [halve_eq]
  unfold around
  dsimp only
  generalize fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) r.hi = h at *
  generalize fmul (cond neg (fneg 0x3f000000#32) 0x3f000000#32) r.lo = l at *
  have d : dv r = real r.hi + real r.lo := rfl
  have r2 : real 0x3f000000#32 = 1/2 := by
    unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; norm_num
  have g1 := abs_le.mp e1
  have g2 := abs_le.mp e2
  have B1 := abs_le.mp b1
  have B2 := abs_le.mp b2
  -- The sizes, for both signs.
  have H : |real h| ≤ 1.01 ∧ |real l| ≤ 1/2^23 ∧ 1/200 ≤ 1/2 + real h := by
    cases neg
    · have low := low rfl
      simp only [half, Bool.cond_false] at g1 g2
      rw [abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num at * <;> linarith
    · have top := top rfl
      simp only [half, Bool.cond_true] at g1 g2
      rw [abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num at * <;> linarith
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨os, es⟩ := two_real (a := 0x3f000000#32) (b := h) (by unfold finite; decide +kernel) f1 (by
    rw [r2, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num at *; linarith)
  rw [r2] at es
  generalize asif_df_2sum 0x3f000000#32 h = s at *
  have sp := parts_of os
  have de : dv s = real s.hi + real s.lo := rfl
  have pos : 0 < dv s := by rw [es]; linarith
  rw [abs_of_pos pos] at sp
  have sl := abs_le.mp sp.2
  have L := abs_le.mp h2
  have hb := abs_le.mp h1
  have s0 : 1/250 ≤ real s.hi := by norm_num at *; linarith
  refine ⟨real s.hi + real s.lo + real l, rto_nearest os.hi os.lo f2 ?_ ?_ ?_, ?_⟩
  · have : real s.hi ≤ |real s.hi| := le_abs_self _
    norm_num [-abs_nonneg] at *; linarith
  · rw [abs_of_pos (by linarith)]; norm_num at *; linarith
  · norm_num at *; linarith
  · rw [show real s.hi + real s.lo + real l - (1/2 + half neg*dv r) =
      (real h - half neg*real r.hi) + (real l - half neg*real r.lo) by rw [← de, es, d]; ring]
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by norm_num)))

/-- The error function changes slowly. -/
theorem erf_lip {x y m : ℝ} (m0 : 0 ≤ m) (hx : m ≤ x) (hy : m ≤ y) : |erf x - erf y| ≤ 1.15*exp (-m^2) * |x-y| := by
  have h := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le (f := erf) (f' := fun t => 2/√π*exp (-t^2))
    (C := 1.15*exp (-m^2)) (fun t _ => (hasDerivAt_erf t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos factor_pos (exp_pos _))]
      exact mul_le_mul factor_le (exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ m0 ht 2))) (exp_pos _).le (by norm_num))
    (show y ∈ Set.Ici m from hy) (show x ∈ Set.Ici m from hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- `x*e^(-x^2) ≤ 1/2`. -/
theorem bell_half (x : ℝ) : x*exp (-x^2) ≤ 1/2 := by
  have a := add_one_le_exp (x^2)
  have b : x ≤ 1/2*exp (x^2) := by nlinarith [sq_nonneg (x-1)]
  calc x*exp (-x^2) ≤ 1/2*exp (x^2)*exp (-x^2) := mul_le_mul_of_nonneg_right b (exp_pos _).le
    _ = 1/2 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-! ### Below `√2/2` -/

/-- The polynomial of small arguments, for a pair near `y`. -/
theorem head_value {t : DF} {y : ℝ} (o : Ok t) (near : |dv t - y| ≤ 217/100/2^48*y) (y0 : 1/2^27 ≤ y) (t1 : dv t ≤ 1/2) :
    Fit 1 (headErf t) ∧ |dv (headErf t) - erf y| ≤ 64200/2^60*y ∧ dv (headErf t) ≤ 0.98 ∧ -(1/10) ≤ dv (headErf t) ∧
      Fit (1231/1000*y) (headErf t) := by
  obtain ⟨X, hX⟩ : ∃ X, X = dv t := ⟨_, rfl⟩
  have ny := abs_le.mp near
  rw [← hX] at near ny t1
  have X0 : 1/2^28 ≤ X := by norm_num at *; linarith
  have Xy : X ≤ (1+1/2^40)*y := by norm_num at *; linarith
  have xp : 0 < X := lt_of_lt_of_le (by positivity) X0
  obtain ⟨A, hA⟩ : ∃ A, A = X*(1+1/2^22) := ⟨_, rfl⟩
  have A0 : 1/2^28 ≤ A := by rw [hA]; norm_num at *; linarith
  have A1 : A ≤ 1/2*(1+1/2^22) := by rw [hA]; gcongr
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  have ft : Fit A t := Fit.of_ok (B := X) o (by rw [← hX, abs_of_pos xp]) (le_of_eq hA.symm) xp.le
  -- The square.
  have q0 : 1/2^60 ≤ A*A := by
    calc (1:ℝ)/2^60 ≤ 1/2^28*(1/2^28) := by norm_num
      _ ≤ _ := by gcongr
  have q1 : A*A ≤ 2501/10000 := by
    calc A*A ≤ (1/2*(1+1/2^22))*(1/2*(1+1/2^22)) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨fq, eq⟩ := mul_fit ft ft q0 (q1.trans (by norm_num))
  rw [← hX] at eq
  unfold headErf
  generalize asif_df_mul t t = w at *
  have fq : Fit (251/1000) w := fq.mono (by norm_num at *; linarith)
  have sq : 0 ≤ X^2 := sq_nonneg X
  have sq1 : X^2 ≤ 1/4 := by nlinarith
  have H := horner_near (f := fun p => asif_df_mul p w) (x := X^2) (Q := 251/1000) (m := 49/4) (l := headT)
    (by rw [abs_of_nonneg sq]; push_cast; linarith [show (1:ℝ)/4 ≤ 251/1000*(1+1/2^20) by norm_num])
    (fun {r B} F l u => by
      push_cast at l u ⊢
      obtain ⟨G, e⟩ := mul_fit F fq l u
      refine ⟨G, ?_⟩
      have B0 : 0 ≤ B := by linarith [show (0:ℝ) < 1/2^60 by positivity]
      have t := abs_add_le (dv (asif_df_mul r w) - dv r*dv w) (dv r*(dv w - X*X))
      rw [show dv (asif_df_mul r w) - dv r*dv w + dv r*(dv w - X*X) = dv (asif_df_mul r w) - dv r*X^2 by ring] at t
      have eq : |dv w - X*X| ≤ (6+1/2^4)/2^48*(2501/10000) := eq.trans (by gcongr)
      have k := mul_le_abs F.size.1 eq
      norm_num [-abs_mul] at *; linarith) (by unfold headT; decide) head_reach2.1
  obtain ⟨F, e⟩ := H
  obtain ⟨-, r1, r2, r3⟩ := head_reach2
  have r1 : ((reach (251/1000) (49/4) headT).2.1 : ℝ) ≤ 12304/10000 := ((Rat.cast_le (K := ℝ)).mpr r1).trans_eq (by norm_num)
  have r2 : (1:ℝ) ≤ ((reach (251/1000) (49/4) headT).2.1 : ℝ) := by exact_mod_cast r2
  have r3 : ((reach (251/1000) (49/4) headT).2.2 : ℝ) ≤ 22075/2^60 := ((Rat.cast_le (K := ℝ)).mpr r3).trans_eq (by norm_num)
  generalize ((reach (251/1000) (49/4) headT).2.1 : ℝ) = S at *
  generalize ((reach (251/1000) (49/4) headT).2.2 : ℝ) = E at *
  have h1 := head_near head_ok xp.le t1
  generalize horner (fun p => asif_df_mul p w) headT = h at *
  generalize Erf.poly headT (X^2) = P at *
  have SA : S*A ≤ 12304/10000*A := by gcongr
  have AS : A ≤ S*A := le_mul_of_one_le_left Ap.le r2
  obtain ⟨G, g⟩ := mul_fit F ft (by linarith [show (1:ℝ)/2^60 ≤ 1/2^28 by norm_num]) (by norm_num at *; linarith)
  rw [← hX] at g
  have sz := G.size.1
  have a : |dv (asif_df_mul h t) - X*P| ≤ (6+1/2^4)/2^48*(12304/10000*A) + 22075/2^60*X := by
    have t2 := abs_add_le (dv (asif_df_mul h t) - dv h*X) ((dv h - P)*X)
    rw [show dv (asif_df_mul h t) - dv h*X + (dv h - P)*X = dv (asif_df_mul h t) - X*P by ring] at t2
    have k : |(dv h - P)*X| ≤ 22075/2^60*X := by
      rw [abs_mul, abs_of_pos xp]; exact mul_le_mul_of_nonneg_right (e.trans r3) xp.le
    have g : |dv (asif_df_mul h t) - dv h*X| ≤ (6+1/2^4)/2^48*(12304/10000*A) := g.trans (by gcongr)
    linarith
  have h1 : |X*P - erf X| ≤ X*(1189/2^60) := h1.trans (by
    refine mul_le_mul_of_nonneg_left ?_ xp.le
    unfold headGap; norm_num)
  have h2 : |erf X - erf y| ≤ 1.15*(217/100/2^48*y) := by
    have l := erf_lip (m := 0) le_rfl xp.le (le_trans (by positivity) y0)
    rw [show -(0:ℝ)^2 = 0 by ring, exp_zero, mul_one] at l
    exact l.trans (mul_le_mul_of_nonneg_left near (by norm_num))
  have t1' := abs_add_le (dv (asif_df_mul h t) - X*P) (X*P - erf X)
  have t2' := abs_add_le (dv (asif_df_mul h t) - X*P + (X*P - erf X)) (erf X - erf y)
  rw [show dv (asif_df_mul h t) - X*P + (X*P - erf X) + (erf X - erf y) = dv (asif_df_mul h t) - erf y by ring] at t2'
  have sz := abs_le.mp sz
  have E0 : 0 ≤ erf X := (erf_pos xp).le
  have n0 := neg_abs_le (dv (asif_df_mul h t) - X*P + (X*P - erf X))
  have big : S*A*(1+1/2^19) ≤ 1231/1000*y := by rw [hA] at SA ⊢; norm_num at *; linarith
  refine ⟨G.mono (by norm_num at *; linarith), ?_, by norm_num at *; linarith, by norm_num at *; linarith, G.mono big⟩
  rw [hA] at a
  norm_num [-abs_mul] at *; linarith

theorem Mid.quot {a : W} (h : Mid a) : 1/2^27 ≤ real a/√2 ∧ real a/√2 ≤ 0.70712*real a ∧ real a/√2 = √2*real a/2 := by
  obtain ⟨s0, -⟩ := h.size
  have s2 := two_pos'
  have q : real a/√2 = √2*real a/2 := by
    rw [div_eq_div_iff s2.ne' (by norm_num)]; linear_combination (-real a)*two_sq
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) s0
  have l : 1.4142*real a ≤ √2*real a := mul_le_mul_of_nonneg_right two_low pos.le
  have u : √2*real a ≤ 1.41422*real a := mul_le_mul_of_nonneg_right two_high pos.le
  refine ⟨?_, ?_, q⟩ <;> rw [q] <;> norm_num at * <;> linarith

theorem head_out {a : W} (ha : Mid a) (neg : Bool) (h : a.toNat < 0x3f3504f3) :
    ∃ V, Nearest V (around (halve neg (headErf (arg a)))) ∧
      |V - side neg (real a)| + 1/2^77 ≤ 24100*real a/2^60 := by
  obtain ⟨o, near⟩ := ha.near
  obtain ⟨y0, y1, -⟩ := ha.quot
  have t1 := exact_below ha (k := 0) (by norm_num) h
  push_cast at t1
  obtain ⟨F, e, r1, r2, -⟩ := head_value o near y0 (by linarith)
  obtain ⟨V, N, hV⟩ := around_nearest neg (F.mono (by norm_num)) (fun _ => r1) (fun _ => r2)
  refine ⟨V, N, ?_⟩
  rw [side_erf]
  have t := abs_add_le (V - (1/2 + half neg*dv (headErf (arg a)))) (half neg*(dv (headErf (arg a)) - erf (real a/√2)))
  rw [show V - (1/2 + half neg*dv (headErf (arg a))) + half neg*(dv (headErf (arg a)) - erf (real a/√2)) =
    V - (1/2 + half neg*erf (real a/√2)) by ring, abs_mul, half_abs] at t
  have s := ha.size.1
  norm_num [-abs_mul] at *; linarith

/-! ### The segments -/

theorem seg_room2 : ∀ s ≤ 6, segErr2.getD s 0 + segGap'.getD s 0 ≤ 33000 := by decide +kernel

theorem seg_split {s : ℕ} (hs : s ≤ 6) : ∃ c d l, segT s = c::d::l := by interval_cases s <;> exact ⟨_, _, _, rfl⟩

theorem seg_value {t : DF} {y : ℝ} {s : ℕ} (hs : s ≤ 6) (o : Ok t) (near : |dv t - y| ≤ 217/100/2^48*y)
    (h0 : (s:ℝ)+1 ≤ 2*real t.hi) (h1 : 2*real t.hi < s+2) (x0 : (s:ℝ)+1 ≤ 2*dv t) (x1 : 2*dv t ≤ s+2) :
    Fit 2 (segErf t) ∧ |dv (segErf t) - erf (dv t)| ≤ 33000/2^60 ∧ |dv (segErf t) - erf y| ≤ 38600/2^60 ∧ Ok (segErf t) := by
  have sn : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have s6 : (s:ℝ) ≤ 6 := by exact_mod_cast hs
  -- The segment.
  have v (z : W) : (val z : ℝ) = 2*real z*2^148 := by unfold real; rw [show (2:ℝ)^149 = 2*2^148 by norm_num]; field_simp
  have v0 : ((s:ℤ)+1)*2^148 ≤ val t.hi := by
    have : ((s:ℝ)+1)*2^148 ≤ val t.hi := by rw [v]; gcongr
    exact_mod_cast this
  have v1 : val t.hi < ((s:ℤ)+2)*2^148 := by
    have : (val t.hi : ℝ) < ((s:ℝ)+2)*2^148 := by rw [v]; gcongr
    exact_mod_cast this
  obtain ⟨n, -, -⟩ := seg_spec hs o.hi v0 v1
  have c := List.all_eq_true.mp centers s (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
  obtain ⟨fc, vc⟩ := c
  unfold segErf
  rw [n, rowErf_eq hs]
  have rc : real (fneg (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) = -((2*s+3)/4) := by
    rw [real_neg]; unfold real; rw [vc]; push_cast; rw [show (2:ℝ)^149 = 4*2^147 by norm_num]; field_simp; norm_num
  have fq : finite (fneg (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) := finite_neg fc
  generalize fneg (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)) = q at *
  -- The argument.
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (s+2)/2 := ⟨_, rfl⟩
  have hp : 0 < real t.hi := by linarith
  obtain ⟨Fu, eu⟩ := addf_any (B := B) (D := 1/4) (q := q) o fq (by rw [abs_of_pos hp, hB]; linarith) (by rw [hB]; linarith)
    (by rw [rc, abs_le]; constructor <;> linarith) (by rw [hB]; linarith) (by rw [rc, abs_neg, abs_of_pos (by positivity)]; linarith)
  rw [rc] at eu
  have Fu : Fit (251/1000) (asif_df_add_f t q) := Fu.mono (by rw [hB]; norm_num; linarith)
  generalize asif_df_add_f t q = u at *
  obtain ⟨X, hX⟩ : ∃ X, X = dv t := ⟨_, rfl⟩
  rw [← hX] at near x0 x1 eu ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = X - (2*s+3)/4 := ⟨_, rfl⟩
  have z1 : |z| ≤ 1/4 := by rw [hz, abs_le]; constructor <;> linarith
  rw [show X + -((2*s+3)/4) = z by rw [hz]; ring] at eu
  have xz : (2*(s:ℝ)+3)/4 + z = X := by rw [hz]; ring
  have rel : ((segRel s : ℚ) : ℝ) = 49/8 + 81/10*B := by unfold segRel; rw [hB]; push_cast; ring
  obtain ⟨r1, r2, r3⟩ := seg_reach2 s hs
  have len := seg_length s hs
  have ne : segT s ≠ [] := by intro e; rw [e] at len; cases len
  have B1 : 1 ≤ B := by rw [hB]; linarith
  have near0 : |z| ≤ ((251/1000 : ℚ) : ℝ)*(1+1/2^20) := by push_cast; norm_num at *; linarith
  have step : ∀ {r : DF} {A : ℝ}, Fit A r → 1/2^60 ≤ A*((251/1000 : ℚ) : ℝ) → A*((251/1000 : ℚ) : ℝ) ≤ 2^60 →
      Fit (A*((251/1000 : ℚ) : ℝ)*(1+1/2^19)) (asif_df_mul r u) ∧
        |dv (asif_df_mul r u) - dv r*z| ≤ ((segRel s : ℚ) : ℝ)/2^48*(A*((251/1000 : ℚ) : ℝ)) :=
    fun {r A} F l h => by
      push_cast at l h ⊢
      obtain ⟨G, e⟩ := mul_fit F Fu l h
      refine ⟨G, ?_⟩
      have A0 : 0 ≤ A := by linarith [show (0:ℝ) < 1/2^60 by positivity]
      have t := abs_add_le (dv (asif_df_mul r u) - dv r*dv u) (dv r*(dv u - z))
      rw [show dv (asif_df_mul r u) - dv r*dv u + dv r*(dv u - z) = dv (asif_df_mul r u) - dv r*z by ring] at t
      have k := mul_le_abs F.size.1 eu
      rw [rel]
      have AB : A ≤ A*B := le_mul_of_one_le_right A0 B1
      have k : |dv r*(dv u - z)| ≤ (1+1/2^23)*((2+1/2^10)/2^48)*(A*B) := k.trans (le_of_eq (by ring))
      have g : (49/8+81/10*B)/2^48*(A*(251/1000)) = 49/8/2^48*(251/1000)*A + 81/10/2^48*(251/1000)*(A*B) := by ring
      rw [g]
      generalize A*B = AB at *
      norm_num [-abs_mul] at *; linarith
  obtain ⟨F, e⟩ := horner_near (f := fun p => asif_df_mul p u) near0 step ne r1
  have r2 : ((reach (251/1000) (segRel s) (segT s)).2.1 : ℝ) ≤ 2 := by exact_mod_cast r2
  have r3 : ((reach (251/1000) (segRel s) (segT s)).2.2 : ℝ) ≤ (segErr2.getD s 0 : ℕ)/2^60 :=
    ((Rat.cast_le (K := ℝ)).mpr r3).trans_eq (by norm_num)
  have g := seg_near (seg_ok s hs) hs len z1
  rw [xz] at g
  have w1 := (seg_room s hs).1
  have w2 := seg_room2 s hs
  have w1 : ((segGap.getD s 0 : ℕ) : ℝ) + 2^36 ≤ (segGap'.getD s 0 : ℕ)*2^68 := by exact_mod_cast w1
  have w2 : ((segErr2.getD s 0 : ℕ) : ℝ) + (segGap'.getD s 0 : ℕ) ≤ 33000 := by exact_mod_cast w2
  have g : |Erf.poly (segT s) z - erf X| ≤ (segGap'.getD s 0 : ℕ)/2^60 := by
    refine g.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (((segGap.getD s 0 : ℕ) : ℝ) + 2^36)*2^60 ≤ ((segGap'.getD s 0 : ℕ)*2^68)*2^60 := by gcongr
      _ = _ := by ring
  have first : |dv (horner (fun p => asif_df_mul p u) (segT s)) - erf X| ≤ 33000/2^60 := by
    have t := abs_add_le (dv (horner (fun p => asif_df_mul p u) (segT s)) - Erf.poly (segT s) z) (Erf.poly (segT s) z - erf X)
    rw [show dv (horner (fun p => asif_df_mul p u) (segT s)) - Erf.poly (segT s) z + (Erf.poly (segT s) z - erf X) =
      dv (horner (fun p => asif_df_mul p u) (segT s)) - erf X by ring] at t
    have : (((segErr2.getD s 0 : ℕ) : ℝ) + (segGap'.getD s 0 : ℕ))/2^60 ≤ 33000/2^60 := by gcongr
    rw [add_div] at this
    linarith
  have pair : Ok (horner (fun p => asif_df_mul p u) (segT s)) := by
    have low : 1/2^8 ≤ |Erf.poly (segT s) z| := by
      have a := erf_half
      have b : erf (1/2) ≤ erf X := erf_strictMono.monotone (by linarith)
      have g := (abs_le.mp g).1
      have k : ((segGap'.getD s 0 : ℕ) : ℝ)/2^60 ≤ 33000/2^60 := by
        have : (0:ℝ) ≤ (segErr2.getD s 0 : ℕ) := Nat.cast_nonneg _
        gcongr; linarith
      rw [abs_of_pos (by norm_num at *; linarith)]; norm_num at *; linarith
    have r3 : ((reach (251/1000) (segRel s) (segT s)).2.2 : ℝ) ≤ 1/2^10 := by
      have : (0:ℝ) ≤ (segGap'.getD s 0 : ℕ) := Nat.cast_nonneg _
      have k : ((segErr2.getD s 0 : ℕ) : ℝ)/2^60 ≤ 33000/2^60 := by gcongr; linarith
      refine (r3.trans k).trans (by norm_num)
    obtain ⟨c, d, l, e⟩ := seg_split hs
    rw [e] at r1 r2 r3 low ⊢
    obtain ⟨_, h⟩ := horner_norm (f := fun p => asif_df_mul p u) near0 step (by unfold segRel; positivity) r1 r2 r3 low
    exact (ok_of_pair h).1
  refine ⟨F.mono r2, first, ?_, pair⟩
  -- The argument of the error function is not exact.
  have ny := abs_le.mp near
  have yp : 0 < y := by norm_num at *; linarith
  have xp : 0 < X := by linarith
  have l := erf_lip (x := X) (y := y) (m := (1-1/2^40)*y) (by have : (0:ℝ) ≤ 1-1/2^40 := by norm_num
                                                              positivity) (by norm_num at *; linarith) (by norm_num at *; linarith)
  have b := bell_half ((1-1/2^40)*y)
  have E0 := exp_pos (-((1-1/2^40)*y)^2)
  generalize exp (-((1-1/2^40)*y)^2) = E at *
  have l : |erf X - erf y| ≤ 5500/2^60 := by
    refine l.trans ?_
    calc 1.15*E * |X-y| ≤ 1.15*E*(217/100/2^48*y) := by gcongr
      _ = 1.15*(217/100/2^48)/(1-1/2^40)*((1-1/2^40)*y*E) := by field_simp
      _ ≤ 1.15*(217/100/2^48)/(1-1/2^40)*(1/2) := by
        refine mul_le_mul_of_nonneg_left b ?_
        norm_num
      _ ≤ _ := by norm_num
  have t := abs_add_le (dv (horner (fun p => asif_df_mul p u) (segT s)) - erf X) (erf X - erf y)
  rw [show dv (horner (fun p => asif_df_mul p u) (segT s)) - erf X + (erf X - erf y) =
    dv (horner (fun p => asif_df_mul p u) (segT s)) - erf y by ring] at t
  refine t.trans ((add_le_add first l).trans (by norm_num))

theorem not_special {a : W} (h : a.toNat ∉ specials) {k : ℕ} (hk : k < 7) (ha : Mid a) (c : crossWord (k+1) ≤ a.toNat) :
    (k:ℝ)+1 ≤ 2*dv (arg a) := (exact_above ha hk c h).1

theorem seg_out {a : W} (ha : Mid a) {neg : Bool} {s : ℕ} (hs : s ≤ 6) (hn : neg = true → s ≤ 1) (h0 : crossWord (s+1) ≤ a.toNat)
    (h1 : a.toNat < crossWord (s+2)) (ns : a.toNat ∉ specials) :
    ∃ V, Nearest V (around (halve neg (segErf (arg a)))) ∧ |V - side neg (real a)| + 1/2^77 ≤ 20000/2^60 := by
  obtain ⟨o, near⟩ := ha.near
  have x0 := not_special ns (k := s) (by omega) ha h0
  have x1 := exact_below ha (k := s+1) (by omega) h1
  have c0 := cross ha (k := s) (by omega)
  have c1 := cross ha (k := s+1) (by omega)
  rw [decide_eq_false (by omega), Bool.eq_false_iff, ne_eq, flt_iff o.hi (half_words s (by omega)).1, (half_words s (by omega)).2,
    val_half, not_lt] at c0
  rw [decide_eq_true h1, flt_iff o.hi (half_words (s+1) (by omega)).1, (half_words (s+1) (by omega)).2, val_half] at c1
  push_cast at c0 c1 x1
  obtain ⟨F, e0, e, -⟩ := seg_value hs o near c0 (by linarith) x0 (by linarith)
  have sn : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have ep : 0 ≤ erf (dv (arg a)) := by
    rw [← erf_zero]; exact erf_strictMono.monotone (by linarith)
  have e0 := abs_le.mp e0
  obtain ⟨V, N, hV⟩ := around_nearest neg F (fun h => by
    have s1 : (s:ℝ) ≤ 1 := by exact_mod_cast hn h
    have m : erf (dv (arg a)) ≤ erf (3/2) := erf_strictMono.monotone (by linarith)
    have := erf_three
    norm_num at *; linarith) (fun _ => by norm_num at *; linarith)
  refine ⟨V, N, ?_⟩
  rw [side_erf]
  have t := abs_add_le (V - (1/2 + half neg*dv (segErf (arg a)))) (half neg*(dv (segErf (arg a)) - erf (real a/√2)))
  rw [show V - (1/2 + half neg*dv (segErf (arg a))) + half neg*(dv (segErf (arg a)) - erf (real a/√2)) =
    V - (1/2 + half neg*erf (real a/√2)) by ring, abs_mul, half_abs] at t
  norm_num [-abs_mul] at *; linarith

/-! ### The tail -/

/-- `x*erfcx x` increases, and `erfcx` decreases. -/
theorem ratio_mono : MonotoneOn (fun x => x*erfcx x) (Set.Ioi 0) := by
  have d (t : ℝ) : HasDerivAt (fun x => x*erfcx x) (erfcx t + t*(2*t*erfcx t - 2/√π)) t := by
    refine ((hasDerivAt_id t).mul (hasDerivAt_erfcx t)).congr_deriv ?_
    simp only [id]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  have t0 : 0 < t := ht
  rw [(d t).deriv]
  have g := erfcx_ge t0
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at g
  linarith

theorem ratio_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : erfcx y ≤ erfcx x := by
  rw [erfcx_mills, erfcx_mills]
  exact mul_le_mul_of_nonneg_left (mills_anti (by norm_num) (show x ∈ Set.Ici (0:ℝ) from hx) (show y ∈ Set.Ici (0:ℝ) from hx.trans h) h)
    factor_pos.le

/-- A relative error of the argument gives at most the same relative error. -/
theorem ratio_shift {x y : ℝ} (y0 : 0 < y) (near : |x-y| ≤ 217/100/2^48*y) : |erfcx x - erfcx y| ≤ 22/10/2^48*erfcx y := by
  have ny := abs_le.mp near
  have x0 : 0 < x := by norm_num at *; linarith
  have P := erfcx_pos y
  have Q := erfcx_pos x
  rcases le_total x y with h | h
  · have a := ratio_anti x0.le h
    have b := ratio_mono (show x ∈ Set.Ioi (0:ℝ) from x0) (show y ∈ Set.Ioi (0:ℝ) from y0) h
    dsimp only at b
    rw [abs_of_nonneg (by linarith)]
    have c : (1-217/100/2^48)*y*erfcx x ≤ y*erfcx y := by
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith [ny.1]) Q.le) b
    have c : (1-217/100/2^48)*erfcx x ≤ erfcx y := by
      refine le_of_mul_le_mul_left ?_ y0
      linarith
    norm_num at *; linarith
  · have a := ratio_anti y0.le h
    have b := ratio_mono (show y ∈ Set.Ioi (0:ℝ) from y0) (show x ∈ Set.Ioi (0:ℝ) from x0) h
    dsimp only at b
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have c : y*erfcx y ≤ (1+217/100/2^48)*y*erfcx x :=
      b.trans (mul_le_mul_of_nonneg_right (by linarith [ny.2]) Q.le)
    have c : erfcx y ≤ (1+217/100/2^48)*erfcx x := by
      refine le_of_mul_le_mul_left ?_ y0
      linarith
    norm_num at *; linarith

theorem even_big {w : W} (fw : finite w) (h : 2^24 ≤ (val w).natAbs) : 2 ∣ val w := by
  obtain ⟨m, e, eq, hm, -, -⟩ := mantissa fw
  rcases Nat.eq_zero_or_pos e with rfl | e0
  · rw [Nat.pow_zero, Nat.mul_one] at eq; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e0
    have k : m*2^(0+1+d) = 2*(m*2^d) := by rw [show 0+1+d = d+1 by omega, Nat.pow_succ 2 d]; ring
    rw [k] at eq; clear k
    generalize m*2^d = q at eq
    omega

/-- `-a^2/2` is exact. -/
theorem half_square {a : W} {g m e : ℕ} (hg : g ≤ 22) (fa : finite a) (r : real a = m/2^g) (a0 : 2 ≤ real a) (e7 : e ≤ 7)
    (h : real a^2/2 ≤ 2^e*(1-1/2^24)) : Exp.Valid (halfSq a) e ∧ dv (halfSq a) = -(real a^2/2) := by
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) e7
  have a00 : 0 < real a := by linarith
  have sq : 4 ≤ real a^2 := by nlinarith
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [← pow_two, abs_of_nonneg (by positivity)]; norm_num at *; linarith)
  obtain ⟨o, ev⟩ := Asin.prod_ok fa fa f2 (le_trans (by norm_num) a0) (le_trans (by norm_num) a0)
  unfold halfSq
  rw [halve_eq]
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
  have h0 : 1 ≤ real q.hi := by
    rw [show |dv q| = dv q from abs_of_pos (by rw [ev]; positivity), ev] at qp
    have l := abs_le.mp qp.2
    rw [ev] at d
    norm_num at *; linarith
  have E1 : 2 ∣ val q.hi := by
    refine even_big o.hi ?_
    have h : ((2^24 : ℤ) : ℝ) ≤ val q.hi := by
      unfold real at h0; rw [le_div_iff₀ (by positivity)] at h0
      push_cast; exact le_trans (by norm_num) h0
    have h : (2^24 : ℤ) ≤ val q.hi := by exact_mod_cast h
    omega
  have E2 : 2 ∣ val q.lo := by omega
  obtain ⟨f1, e1⟩ := half_exact true o.hi E1
  obtain ⟨f2, e2⟩ := half_exact true o.lo E2
  generalize fmul (cond true (fneg 0x3f000000#32) 0x3f000000#32) q.hi = u at *
  generalize fmul (cond true (fneg 0x3f000000#32) 0x3f000000#32) q.lo = v at *
  simp only [half, Bool.cond_true] at e1 e2
  have n (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
  refine ⟨⟨f1, f2, ?_, e7, ?_⟩, ?_⟩
  · have s : |real v| ≤ 1/2^24 * |real u| := by
      rw [e1, e2, abs_mul, abs_mul]; norm_num [-abs_nonneg] at *; linarith
    dsimp only
    rw [n, n, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at s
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

/-- What the tail computes before its last operations. -/
theorem tail_parts {a : W} (ha : Mid a) {g m e : ℕ} (hg : g ≤ 22) (r : real a = m/2^g) (e7 : e ≤ 7)
    (size : (m+1)^2 ≤ 2^(e+1+2*g)) (m2 : m < 2^24) (lo : crossWord 3 ≤ a.toNat) (ns : a.toNat ∉ specials) :
    (Exp.Valid (halfSq a) e ∧ dv (halfSq a) = -(real a^2/2)) ∧ (3/2 ≤ dv (arg a) ∧ dv (arg a) < 83/8) ∧
    (3/2 ≤ real a/√2 ∧ real a/√2 < 83/8) ∧ (∃ z, Alg.Pair z (horner (fun p => asif_df_mul p (tailArg (arg a))) tailT)) ∧
    |dv (horner (fun p => asif_df_mul p (tailArg (arg a))) tailT) - Erf.poly tailT (1/(dv (arg a)+2) - 3/16)| ≤ 5/2^48 := by
  obtain ⟨o, near⟩ := ha.near
  obtain ⟨-, a1⟩ := ha.size
  obtain ⟨x0, z0⟩ := exact_above ha (k := 2) (by norm_num) lo ns
  obtain ⟨-, y1, yq⟩ := ha.quot
  push_cast at x0 z0
  have s2 := two_pos'
  have a2 : 2 ≤ real a := by
    have := mul_le_mul_of_nonneg_right two_high (show 0 ≤ real a from le_trans (by positivity) ha.size.1)
    linarith
  -- The exponential.
  have sq : real a^2/2 ≤ 2^e*(1-1/2^24) := by
    have k : m^2*2^24 ≤ (m+1)^2*(2^24-1) := by
      have : m*m ≤ 2^24*m := Nat.mul_le_mul_right m m2.le
      ring_nf at this ⊢; omega
    have k : m^2*2^24 ≤ 2^(e+1+2*g)*(2^24-1) := k.trans (Nat.mul_le_mul_right _ size)
    have k : (m:ℝ)^2*2^24 ≤ 2^e*2*(2^g)^2*(2^24-1) := by
      have : ((m^2*2^24 : ℕ) : ℝ) ≤ ((2^(e+1+2*g)*(2^24-1) : ℕ) : ℝ) := by exact_mod_cast k
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by norm_num)] at this
      have two : (2:ℝ)^(e+1+2*g) = 2^e*2*(2^g)^2 := by rw [pow_add, pow_succ, mul_comm 2 g, pow_mul]
      push_cast at this
      rw [two] at this
      norm_num at *; linarith
    rw [r, div_pow, div_div, div_le_iff₀ (by positivity)]
    norm_num at *; linarith
  obtain ⟨va, ve⟩ := half_square hg ha.fin r a2 e7 sq
  -- The quotient.
  obtain ⟨X, hX⟩ : ∃ X, X = dv (arg a) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = real a/√2 := ⟨_, rfl⟩
  have ny := abs_le.mp near
  rw [← hX] at near ny x0
  rw [← hY] at near ny y1 yq
  have Y0 : 3/2 ≤ Y := by linarith
  have X1 : X < 83/8 := by norm_num at *; linarith
  have Y1 : Y < 83/8 := by norm_num at *; linarith
  have X0 : 3/2 ≤ X := by linarith
  have r2 : real 0x40000000#32 = 2 := by unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
  have pp := parts_of o
  have pd : dv (arg a) = real (arg a).hi + real (arg a).lo := rfl
  rw [← hX, show |X| = X from abs_of_pos (by linarith)] at pp
  rw [← hX] at pd
  have pl := abs_le.mp pp.2
  have h0 : 1 ≤ real (arg a).hi := by norm_num at *; linarith
  have h1 : real (arg a).hi ≤ 11 := by norm_num at *; linarith
  have H : |real (arg a).hi + real 0x40000000#32| = real (arg a).hi + 2 := by rw [r2]; exact abs_of_pos (by linarith)
  obtain ⟨os, t, -, -, t3, es⟩ := addf_real (r := arg a) (q := 0x40000000#32) o.hi o.lo
    (o.small.trans (by gcongr <;> norm_num)) (by unfold finite; decide +kernel)
    (by rw [r2, abs_of_pos (by linarith), abs_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num at *; linarith)
    (by rw [H, abs_of_pos (by linarith)]; norm_num at *; linarith)
  rw [H] at t3
  rw [r2, ← hX] at es
  have hs : |dv (asif_df_add_f (arg a) 0x40000000#32) - (X+2)| ≤ 2/2^48*(X+2) := by
    refine es.trans ?_
    have := o.small
    rw [abs_of_pos (by linarith : 0 < real (arg a).hi)] at this
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨hp, hv⟩ := tail_horner (u := tailArg (arg a)) os X0 X1 hs rfl
  rw [← hX, ← hY]
  exact ⟨⟨va, ve⟩, ⟨X0, X1⟩, ⟨Y0, Y1⟩, hp, hv⟩

theorem tail_core {a : W} (ha : Mid a) {g m e : ℕ} (hg : g ≤ 22) (r : real a = m/2^g) (e7 : e ≤ 7)
    (size : (m+1)^2 ≤ 2^(e+1+2*g)) (m2 : m < 2^24) (lo : crossWord 3 ≤ a.toNat) (ns : a.toNat ∉ specials) :
    ∃ V, Nearest V (tailOut a) ∧ |V - tailAt 1 root (real a)| ≤ ((tailBase+5*2^e : ℕ) : ℝ)/2^48*tailAt 1 root (real a) := by
  obtain ⟨o, near⟩ := ha.near
  obtain ⟨⟨va, ve⟩, ⟨X0, X1⟩, ⟨Y0, Y1⟩, hp, hv⟩ := tail_parts ha hg r e7 size m2 lo ns
  obtain ⟨X, hX⟩ : ∃ X, X = dv (arg a) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = real a/√2 := ⟨_, rfl⟩
  rw [← hX] at near X0 X1 hv
  rw [← hY] at near Y0 Y1
  obtain ⟨ov, v⟩ := tail_value hp hv o hX.symm X0 X1
  -- `erfcx` at the exact quotient.
  have shift := ratio_shift (by linarith) near
  have y0 : 1/2^10 ≤ erfcx Y := by
    have := ratio_low Y0
    by_contra c
    have c := not_le.mp c
    have : Y*erfcx Y ≤ 83/8*(1/2^10) := mul_le_mul Y1.le c.le (erfcx_pos _).le (by norm_num)
    norm_num at *; linarith
  have y2 := erfcx_le (x := Y) (by linarith)
  have hv : |dv (tailRatio (arg a)) - erfcx Y| ≤ 29/2^48*erfcx Y := by
    have t := abs_add_le (dv (tailRatio (arg a)) - erfcx X) (erfcx X - erfcx Y)
    rw [show dv (tailRatio (arg a)) - erfcx X + (erfcx X - erfcx Y) = dv (tailRatio (arg a)) - erfcx Y by ring] at t
    change |dv (tailRatio (arg a)) - erfcx X| ≤ _ at v
    have s := (abs_le.mp shift).2
    have := erfcx_pos Y
    norm_num [-abs_nonneg] at *; linarith
  change Ok (tailRatio (arg a)) at ov
  obtain ⟨n, near, k1, -⟩ := tail_product (η := 29) va ov hv (by norm_num) (by norm_num) y0 (y2.trans (by norm_num))
  have k2 : ((asif_exp_df_scaled (halfSq a)).2 - 1#32).toInt = (asif_exp_df_scaled (halfSq a)).2.toInt - 1 := by
    rw [BitVec.toInt_sub, show (1#32 : W).toInt = 1 by decide, Int.bmod_def]; omega
  refine ⟨_, n ((asif_exp_df_scaled (halfSq a)).2 - 1#32) (by omega) (by omega), ?_⟩
  have T : tailAt 1 root (real a) = 1/2*(erfcx Y*exp (dv (halfSq a))) := by
    rw [tail_half, ← hY, erfc_eq_erfcx, ve, show Y^2 = real a^2/2 by rw [hY, div_pow, two_sq]]; ring
  rw [T, k2, zpow_sub_one₀ (by norm_num)]
  generalize dv (asif_df_mul (tailRatio (arg a)) (asif_exp_df_scaled (halfSq a)).1) = P at *
  generalize (2:ℝ)^(asif_exp_df_scaled (halfSq a)).2.toInt = K at *
  have Q0 : 0 ≤ erfcx Y*exp (dv (halfSq a)) := (mul_pos (erfcx_pos _) (exp_pos _)).le
  generalize erfcx Y*exp (dv (halfSq a)) = Q at *
  rw [show P*(K*2⁻¹) - 1/2*Q = 1/2*(P*K - Q) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have near : |P*K - Q| ≤ ((tailBase+5*2^e : ℕ) : ℝ)/2^48*Q := by
    refine near.trans (mul_le_mul_of_nonneg_right ?_ Q0)
    unfold tailBase; push_cast; gcongr; norm_num
  linarith

/-! ### Patches of the sweeps -/

theorem patched {neg head : Bool} {g m : ℕ} {a : W} (mem : (neg, head, g) ∈ sideScales) (g1 : 21 ≤ g) (m1 : sideFirst head g ≤ m)
    (m2 : m < sideLast neg head g) (m3 : m < 2^24) (ea : a.toNat = (149-g)*2^23 + m) (r : real a = m/2^g) (tab : a ∉ hardAbs neg)
    {V : ℝ} (N : Nearest V (main neg a))
    (hV : |V - side neg (real a)| + 1/2^77 ≤ ((Ncdf.slope head : ℕ)*real a + (Ncdf.flat head : ℕ))/2^60) :
    Nearest (side neg (real a)) (main neg a) := by
  obtain ⟨cover, groups⟩ := side_cover _ mem
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover m1 m2
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, kn⟩ := groups k hk
  obtain ⟨tk, ts, C⟩ := sideClear_spec (side_clears k kn) hp
  have R := List.all_eq_true.mp (side_runs k kn) p hp
  rw [sk] at C R
  dsimp only at C R
  rw [r] at hV ⊢
  have i1 : p.i ≤ limOf 1 := by
    have h := (Patch.sideClear_spec ts C).1
    have D : 2^16 ≤ 2^(g-5) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show limOf 1 = 470 from rfl]
    by_contra c
    have := Nat.mul_le_mul_right (2^(g-5)) (show 471 ≤ p.i by omega)
    generalize 2^(g-5) = D' at *
    generalize p.i*D' = Q at *
    omega
  exact side_nearest (by omega) ts C i1 R p1 p2 (by rw [wordOf_eq ea]; exact tab)
    (fun k h => by rw [wordOf_eq ea] at h; exact mainF_sound h) hV N

theorem special_nearest {neg : Bool} {a : W} (h : a.toNat ∈ specials) : Nearest (side neg (real a)) (main neg a) := by
  have ok := special_ok neg
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ok
  have w {b : W} {i g m : ℕ} (h : (mainF neg b fun y => sideAt neg 1 rootInv i g m y) = true) (e : a.toNat = b.toNat)
      (eb : b.toNat = (149-g)*2^23 + m) (g1 : 5 ≤ g) (g2 : g ≤ 149) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (hi : i ≤ limOf 1) :
      Nearest (side neg (real a)) (main neg a) := by
    have e := BitVec.eq_of_toNat_eq e
    rw [e, (code_real (a := b) (by omega) g2 m1 m2 eb).1]
    exact sideAt_nearest (mainF_sound h) hi g1
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact w h1 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact w h2 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact w h3 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact w h4 h (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem tail_nearest {a : W} (ha : Mid a) {g m : ℕ} (g1 : 20 ≤ g) (g2 : g ≤ 22) (m1 : tailFirst g ≤ m) (m2 : m < tailLast g)
    (m3 : m < 2^24) (ea : a.toNat = (149-g)*2^23 + m) (r : real a = m/2^g) (lo : crossWord 3 ≤ a.toNat) (ns : a.toNat ∉ specials)
    (tab : a ∉ hardAbs true) (mn : main true a = tailOut a) : Nearest (side true (real a)) (main true a) := by
  obtain ⟨cover, groups⟩ := tail_cover g (by interval_cases g <;> decide)
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover m1 m2
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, kn⟩ := groups k hk
  obtain ⟨tk, ts, C⟩ := Ncdf.tailClear_spec (tail_clears k kn) hp
  have R := List.all_eq_true.mp (tail_runs k kn) p hp
  rw [sk] at C R
  obtain ⟨e7, size, i1, i2, -⟩ := Patch.clear_spec ts C
  have size : (m+1)^2 ≤ 2^(p.e+1+2*g) := by
    have a : (m+1)^2 ≤ p.last^2 := Nat.pow_le_pow_left p2 2
    omega
  obtain ⟨V, N, hV⟩ := tail_core ha g2 r e7 size m3 lo ns
  rw [← mn] at N
  rw [r] at hV ⊢
  have last : g = 20 → tailLast g < 14900000 := by intro h; rw [h]; decide
  have i3 : p.i ≤ limOf 1 := by
    rw [show limOf 1 = 470 from rfl]
    clear size C R cover
    interval_cases g
    · have := last rfl
      norm_num at i1 i2; omega
    · norm_num at i1 i2; omega
    · norm_num at i1 i2; omega
  exact patch_nearest (.inl rfl) root_near root_pos root_two (by omega) (by omega) (by unfold tailBase; norm_num) ts C
    i3 R p1 p2 (by rw [wordOf_eq ea]; exact tab) (fun k h => by rw [wordOf_eq ea] at h; exact mainF_sound h) hV N

/-- From `goneFrom` on the value is below the least midpoint. -/
theorem gone_value {x : ℝ} (h : (goneFrom : ℝ)/2^20 ≤ x) : (1+1000/2^48)*tailAt 1 root x < 1/2^150 := by
  have g := gone_small (c := 1) (.inl rfl) gone_ok root_near root_pos root_two (by decide) (by decide)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tail_anti h) (by positivity)) ?_
  exact_mod_cast g

theorem gone_nearest {a : W} (ha : Mid a) {m : ℕ} (m1 : goneFrom ≤ m) (m3 : m < 2^24) (r : real a = m/2^20)
    (lo : crossWord 3 ≤ a.toNat) (ns : a.toNat ∉ specials) (mn : main true a = tailOut a) :
    Nearest (side true (real a)) (main true a) := by
  obtain ⟨V, N, hV⟩ := tail_core (e := 7) ha (by norm_num) r le_rfl
    ((Nat.pow_le_pow_left (show m+1 ≤ 2^24 by omega) 2).trans (by decide +kernel)) m3 lo ns
  rw [← mn] at N
  have g := gone_value (x := real a) (by rw [r]; gcongr)
  have pos := tail_pos (real a)
  have hV := (abs_le.mp hV).2
  change Nearest (tailAt 1 root (real a)) _
  refine Erf.nearest_zero N ?_ ?_
  · unfold tailBase at hV; norm_num at *; linarith
  · norm_num at *; linarith

/-! ### Constant results -/

theorem one_side {a : ℝ} (h : 5.6 ≤ a) : Nearest (side false a) 0x3f800000#32 := by
  have s2 := two_high
  have x : 97/25 ≤ a/√2 := by rw [le_div_iff₀ two_pos']; norm_num at *; linarith
  have e := erfc_small x
  have p := erfc_pos (a/√2)
  obtain ⟨c1, c2, -, -⟩ := word_cuts
  rw [side, Bool.cond_false, tail_half]
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [c1]; norm_num at *; linarith
  · rw [c2]; norm_num at *; linarith

theorem half_side (neg : Bool) {a : ℝ} (a0 : 0 ≤ a) (h : a < 1/2^26) : Nearest (side neg a) 0x3f000000#32 := by
  have x0 : 0 ≤ a/√2 := by positivity
  have x1 : a/√2 ≤ a := by
    rw [div_le_iff₀ two_pos']; exact le_mul_of_one_le_right a0 (le_trans (by norm_num) two_low)
  have l := erf_lip (x := a/√2) (y := 0) (m := 0) le_rfl x0 le_rfl
  rw [show -(0:ℝ)^2 = 0 by ring, exp_zero, mul_one, erf_zero, _root_.sub_zero, _root_.sub_zero, abs_of_nonneg x0] at l
  have c1 : cut ((0x3f000000#32 : W).toNat - 1) = 1/2 - 1/2^26 := by
    unfold cut; rw [show mid ((0x3f000000#32 : W).toNat - 1) = (2^25-1)*2^124 by decide +kernel]; push_cast; norm_num
  have c2 : cut (0x3f000000#32 : W).toNat = 1/2 + 1/2^25 := by
    unfold cut; rw [show mid (0x3f000000#32 : W).toNat = (2^24+1)*2^125 by decide +kernel]; push_cast; norm_num
  have k : |half neg*erf (a/√2)| < 1/2^26 := by
    rw [abs_mul, half_abs]; norm_num [-abs_nonneg] at *; linarith
  have k := abs_lt.mp k
  rw [side_erf]
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [c1]; linarith
  · rw [c2]; norm_num at *; linarith

/-! ### The assembly -/

theorem fle_not {a b : W} (fa : finite a) (fb : finite b) : fle a b = !flt b a := by
  have h := fle_iff fa fb
  have g := flt_iff fb fa
  rcases Bool.eq_false_or_eq_true (flt b a) with t | t
  · rw [t, Bool.not_true, Bool.eq_false_iff, ne_eq, h]; have := g.mp t; omega
  · rw [t, Bool.not_false, h]
    have : ¬ val b < val a := fun c => by rw [g.mpr c] at t; cases t
    omega

theorem main_head {neg : Bool} {a : W} (ha : Mid a) (h : a.toNat < 0x3f3504f3) :
    main neg a = around (halve neg (headErf (arg a))) := by
  have c := cross ha (k := 0) (by norm_num)
  change flt (arg a).hi 0x3f000000#32 = decide (a.toNat < 0x3f3504f3) at c
  unfold main
  rw [c, decide_eq_true h, Bool.cond_true]

theorem main_seg {neg : Bool} {a : W} (ha : Mid a) (h0 : 0x3f3504f3 ≤ a.toNat) (h1 : neg = true → a.toNat < 0x4007c3b7)
    (h2 : a.toNat < 0x40b504f3) : main neg a = around (halve neg (segErf (arg a))) := by
  have c := cross ha (k := 0) (by norm_num)
  have d := cross ha (k := 2) (by norm_num)
  have e := cross ha (k := 7) (by norm_num)
  change flt (arg a).hi 0x3f000000#32 = decide (a.toNat < 0x3f3504f3) at c
  change flt (arg a).hi 0x3fc00000#32 = decide (a.toNat < 0x4007c3b7) at d
  change flt (arg a).hi 0x40800000#32 = decide (a.toNat < 0x40b504f3) at e
  have b : (!neg || decide (a.toNat < 0x4007c3b7)) = true := by
    cases neg
    · rfl
    · rw [decide_eq_true (h1 rfl)]; rfl
  unfold main
  rw [c, decide_eq_false (by omega), Bool.cond_false, d, b, Bool.cond_true, fle_not (by unfold finite; decide +kernel) ha.near.1.hi, e,
    decide_eq_true h2, Bool.not_true, Bool.cond_false]

theorem main_tail {a : W} (ha : Mid a) (h0 : 0x4007c3b7 ≤ a.toNat) : main true a = tailOut a := by
  have c := cross ha (k := 0) (by norm_num)
  have d := cross ha (k := 2) (by norm_num)
  change flt (arg a).hi 0x3f000000#32 = decide (a.toNat < 0x3f3504f3) at c
  change flt (arg a).hi 0x3fc00000#32 = decide (a.toNat < 0x4007c3b7) at d
  unfold main
  rw [c, decide_eq_false (by omega), Bool.cond_false, d, decide_eq_false (by omega), Bool.not_true, Bool.or_false, Bool.cond_false]

theorem main_one {a : W} (ha : Mid a) (h0 : 0x40b504f3 ≤ a.toNat) : main false a = 0x3f800000#32 := by
  have c := cross ha (k := 0) (by norm_num)
  have e := cross ha (k := 7) (by norm_num)
  change flt (arg a).hi 0x3f000000#32 = decide (a.toNat < 0x3f3504f3) at c
  change flt (arg a).hi 0x40800000#32 = decide (a.toNat < 0x40b504f3) at e
  unfold main
  rw [c, decide_eq_false (by omega), Bool.cond_false, Bool.not_false, Bool.true_or, Bool.cond_true,
    fle_not (by unfold finite; decide +kernel) ha.near.1.hi, e, decide_eq_false (by omega), Bool.not_false, Bool.cond_true]

theorem scales_mem : (∀ neg : Bool, ∀ g < 50, 24 ≤ g → (neg, true, g) ∈ sideScales ∧ sideFirst true g = 2^23 ∧
      sideLast neg true g = cond (Nat.beq g 24) 0xb504f3 (2^24)) ∧
    (∀ neg : Bool, (neg, false, 24) ∈ sideScales ∧ sideFirst false 24 = 0xb504f3 ∧ sideLast neg false 24 = 2^24 ∧
      (neg, false, 23) ∈ sideScales ∧ sideFirst false 23 = 2^23 ∧ sideLast neg false 23 = 2^24 ∧
      (neg, false, 22) ∈ sideScales ∧ sideFirst false 22 = 2^23 ∧ sideLast neg false 22 = cond neg 0x87c3b7 (2^24)) ∧
    (false, false, 21) ∈ sideScales ∧ sideFirst false 21 = 2^23 ∧ sideLast false false 21 = 0xb504f3 := by
  refine ⟨fun neg => ?_, fun neg => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro g g1 g2
    have all : ∀ k < 26, (neg, true, k+24) ∈ sideScales ∧ sideFirst true (k+24) = 2^23 ∧
        sideLast neg true (k+24) = cond (Nat.beq (k+24) 24) 0xb504f3 (2^24) := by cases neg <;> decide +kernel
    have := all (g-24) (by omega)
    rwa [show g-24+24 = g by omega] at this
  · cases neg <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem seg_nearest {neg : Bool} {a : W} (ha : Mid a) (h0 : 0x3f3504f3 ≤ a.toNat) (h1 : neg = true → a.toNat < 0x4007c3b7)
    (h2 : a.toNat < 0x40b504f3) (ns : a.toNat ∉ specials) (tab : a ∉ hardAbs neg) : Nearest (side neg (real a)) (main neg a) := by
  have mn := main_seg ha h0 h1 h2
  have out : ∃ V, Nearest V (main neg a) ∧ |V - side neg (real a)| + 1/2^77 ≤ 20000/2^60 := by
    rw [mn]
    have w (s : ℕ) (h : s ≤ 6 ∧ (neg = true → s ≤ 1) ∧ crossWord (s+1) ≤ a.toNat ∧ a.toNat < crossWord (s+2)) :=
      seg_out ha h.1 h.2.1 h.2.2.1 h.2.2.2 ns
    have n (h : 0x4007c3b7 ≤ a.toNat) : ¬ neg = true := fun e => by have := h1 e; omega
    rcases (show a.toNat < 0x3fb504f3 ∨ (0x3fb504f3 ≤ a.toNat ∧ a.toNat < 0x4007c3b7) ∨ (0x4007c3b7 ≤ a.toNat ∧ a.toNat < 0x403504f3) ∨
        (0x403504f3 ≤ a.toNat ∧ a.toNat < 0x40624630) ∨ (0x40624630 ≤ a.toNat ∧ a.toNat < 0x4087c3b7) ∨
        (0x4087c3b7 ≤ a.toNat ∧ a.toNat < 0x409e6455) ∨ 0x409e6455 ≤ a.toNat by omega) with h | h | h | h | h | h | h
    · exact w 0 ⟨by omega, fun _ => by omega, h0, h⟩
    · exact w 1 ⟨by omega, fun _ => by omega, h.1, h.2⟩
    · exact w 2 ⟨by omega, fun e => absurd e (n (by omega)), h.1, h.2⟩
    · exact w 3 ⟨by omega, fun e => absurd e (n (by omega)), h.1, h.2⟩
    · exact w 4 ⟨by omega, fun e => absurd e (n (by omega)), h.1, h.2⟩
    · exact w 5 ⟨by omega, fun e => absurd e (n (by omega)), h.1, h.2⟩
    · exact w 6 ⟨by omega, fun e => absurd e (n (by omega)), h, h2⟩
  obtain ⟨V, N, hV⟩ := out
  have hV : |V - side neg (real a)| + 1/2^77 ≤ ((Ncdf.slope false : ℕ)*real a + (Ncdf.flat false : ℕ))/2^60 := by
    refine hV.trans (le_of_eq ?_)
    rw [show Ncdf.slope false = 0 from rfl, show Ncdf.flat false = 20000 from rfl]; push_cast; ring
  have go (g m : ℕ) (g1 : 21 ≤ g) (g2 : g ≤ 24) (mem : (neg, false, g) ∈ sideScales) (ea : a.toNat = (149-g)*2^23 + m)
      (m0 : 2^23 ≤ m) (m3 : m < 2^24) (m1 : sideFirst false g ≤ m) (m2 : m < sideLast neg false g) :=
    patched mem g1 m1 m2 m3 ea (code_real (by omega) (by omega) m0 m3 ea).1 tab N hV
  obtain ⟨-, sc, t1, t2, t3⟩ := scales_mem
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩ := sc neg
  rcases (show a.toNat < 126*2^23+2^23 ∨ (127*2^23 ≤ a.toNat ∧ a.toNat < 128*2^23) ∨ (128*2^23 ≤ a.toNat ∧ a.toNat < 129*2^23) ∨
      129*2^23 ≤ a.toNat by omega) with h | h | h | h
  · exact go 24 (a.toNat - 125*2^23) (by omega) (by omega) a1 (by omega) (by omega) (by omega) (by rw [a2]; omega) (by rw [a3]; omega)
  · exact go 23 (a.toNat - 126*2^23) (by omega) (by omega) b1 (by omega) (by omega) (by omega) (by rw [b2]; omega) (by rw [b3]; omega)
  · refine go 22 (a.toNat - 127*2^23) (by omega) (by omega) c1 (by omega) (by omega) (by omega) (by rw [c2]; omega) ?_
    rw [c3]
    cases neg
    · rw [Bool.cond_false]; omega
    · have := h1 rfl; rw [Bool.cond_true]; omega
  · have nf : neg = false := by
      cases neg
      · rfl
      · have := h1 rfl; omega
    subst nf
    exact go 21 (a.toNat - 128*2^23) (by omega) (by omega) t1 (by omega) (by omega) (by omega) (by rw [t2]; omega) (by rw [t3]; omega)

theorem main_nearest {neg : Bool} {a : W} (ha : Mid a) (tab : a ∉ hardAbs neg) : Nearest (side neg (real a)) (main neg a) := by
  by_cases ns : a.toNat ∈ specials
  · exact special_nearest ns
  have lo := ha.lo
  have hi := ha.hi
  rcases Nat.lt_or_ge a.toNat 0x3f3504f3 with c | c
  · obtain ⟨V, N, hV⟩ := head_out ha neg c
    rw [← main_head ha c] at N
    have ea : a.toNat = (149-(150-a.toNat/2^23))*2^23 + (2^23 + a.toNat%2^23) := by omega
    have g1 : 24 ≤ 150-a.toNat/2^23 := by omega
    have g2 : 150-a.toNat/2^23 < 50 := by omega
    obtain ⟨mem, f, l⟩ := scales_mem.1 neg _ g2 g1
    refine patched mem (by omega) (by rw [f]; omega) ?_ (by omega) ea (code_real (by omega) (by omega) (by omega) (by omega) ea).1 tab N ?_
    · rw [l]
      rcases Nat.eq_or_lt_of_le g1 with e | e
      · rw [← e]; change _ < 0xb504f3; omega
      · rw [show Nat.beq (150-a.toNat/2^23) 24 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, Bool.cond_false]; omega
    · refine hV.trans (le_of_eq ?_)
      rw [show Ncdf.slope true = 24100 from rfl, show Ncdf.flat true = 0 from rfl]; push_cast; ring
  by_cases d : (neg = true → a.toNat < 0x4007c3b7) ∧ a.toNat < 0x40b504f3
  · exact seg_nearest ha c d.1 d.2 ns tab
  cases neg with
  | false =>
    have e : 0x40b504f3 ≤ a.toNat := by
      by_contra f
      exact d ⟨fun h => absurd h (by decide), by omega⟩
    rw [main_one ha e]
    refine one_side ?_
    have v : value F.n 0x40b504f3 ≤ value F.n a.toNat := value_le.mpr e
    rw [show value F.n 0x40b504f3 = 0xb504f3*2^128 by decide +kernel] at v
    have v : ((0xb504f3*2^128 : ℕ) : ℝ) ≤ value F.n a.toNat := by exact_mod_cast v
    rw [← ha.real_eq] at v
    push_cast at v
    norm_num at *; linarith
  | true =>
    have e : 0x4007c3b7 ≤ a.toNat := by
      by_contra f
      exact d ⟨fun _ => by omega, by omega⟩
    have mn := main_tail ha e
    have go (g m : ℕ) (g1 : 20 ≤ g) (g2 : g ≤ 22) (ea : a.toNat = (149-g)*2^23 + m) (m0 : 2^23 ≤ m) (m3 : m < 2^24)
        (m1 : tailFirst g ≤ m) (m2 : m < tailLast g) :=
      tail_nearest ha g1 g2 m1 m2 m3 ea (code_real (by omega) (by omega) m0 m3 ea).1 e ns tab mn
    have gf : goneFrom < 2^24 := by decide
    rcases (show a.toNat < 129*2^23 ∨ (129*2^23 ≤ a.toNat ∧ a.toNat < 130*2^23) ∨ 130*2^23 ≤ a.toNat by omega) with h | h | h
    · exact go 22 (a.toNat - 127*2^23) (by omega) (by omega) (by omega) (by omega) (by omega) (by change 0x87c3b7 ≤ _; omega)
        (by change _ < 2^24; omega)
    · exact go 21 (a.toNat - 128*2^23) (by omega) (by omega) (by omega) (by omega) (by omega) (by change 2^23 ≤ _; omega)
        (by change _ < 2^24; omega)
    · rcases Nat.lt_or_ge (a.toNat - 129*2^23) goneFrom with t | t
      · exact go 20 (a.toNat - 129*2^23) (by omega) (by omega) (by omega) (by omega) (by omega) (by change 2^23 ≤ _; omega) t
      · exact gone_nearest ha t (by omega) (code_real (by omega) (by omega) (by omega) (by omega) (by omega)).1 e ns mn

theorem hard_abs {x : W} (tab : x ∉ ASIF_HARD_NORMCDF.map fun l => at1 l 0#32) :
    AsIf.Atan.mag x ∉ hardAbs (decide (2^31 ≤ x.toNat)) := by
  by_cases c : 2^31 ≤ x.toNat
  · rw [decide_eq_true c, hardAbs, Bool.cond_true]
    intro h
    obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    have k : ∀ l ∈ ASIF_HARD_NORMCDF, (at1 l 0#32 ^^^ 0x80000000#32).toNat + 2^31 = (at1 l 0#32).toNat := by decide +kernel
    have k := k l hl
    refine tab (List.mem_map.mpr ⟨l, hl, ?_⟩)
    apply BitVec.eq_of_toNat_eq
    rw [← k, e, AsIf.Atan.mag_toNat]
    have := x.isLt
    omega
  · rw [decide_eq_false c, hardAbs, Bool.cond_false]; exact List.not_mem_nil

theorem signed_real (x : W) : real x = cond (decide (2^31 ≤ x.toNat)) (-real (AsIf.Atan.mag x)) (real (AsIf.Atan.mag x)) := by
  have : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := AsIfReal.real_sign x
  rw [this, show AsIf.Sincos.neg? x = decide (2^31 ≤ x.toNat) from rfl]
  cases decide (2^31 ≤ x.toNat) <;> rfl

theorem hard_value {x y : W} {i g m : ℕ} (h : hardAt 1 rootInv i g m y = true) (hi : i ≤ limOf 1) (g1 : 5 ≤ g) (g2 : g ≤ 149)
    (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ex : x.toNat = 2^31 + (149-g)*2^23 + m) : Nearest (normcdf (real x)) y := by
  have n := hard_nearest (.inl rfl) h root_near root_pos root_two hi g1
  have r := (code_real (a := AsIf.Atan.mag x) (g := g) (m := m) (by omega) g2 m1 m2 (by rw [AsIf.Atan.mag_toNat, ex]; omega)).1
  rw [signed_real, decide_eq_true (by omega), normcdf_side, r]
  exact n

theorem table_nearest {l : List W} (hl : l ∈ ASIF_HARD_NORMCDF) : Nearest (normcdf (real (at1 l 0#32))) (at1 l 1#32) := by
  have ok := hard_ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := ok
  have table : ASIF_HARD_NORMCDF.map (fun l => (at1 l 0#32, at1 l 1#32)) = [(0xbfe180b1#32, 0x3d1ff9d9#32),
      (0xbfec349a#32, 0x3d051750#32), (0xc0c7557e#32, 0x2f80e16b#32), (0xc0cf95dc#32, 0x2e407f08#32),
      (0xc0d807f9#32, 0x2d012d30#32), (0xc0e64eb0#32, 0x2aad1e75#32), (0xc144a258#32, 0x0688def9#32)] := by decide +kernel
  have mem := List.mem_map_of_mem (f := fun l => (at1 l 0#32, at1 l 1#32)) hl
  rw [table] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · exact hard_value h1 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h2 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h3 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h4 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h5 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h6 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact hard_value h7 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

/-- An order of the words gives an order of the values. -/
theorem word_le {a b : W} (hb : b.toNat < 2^31) (ha : a.toNat < 2^31) (h : b.toNat ≤ a.toNat) : real b ≤ real a := by
  rw [Atan.real_of_code ha, Atan.real_of_code hb]
  have : value F.n b.toNat ≤ value F.n a.toNat := value_le.mpr h
  have : (value F.n b.toNat : ℝ) ≤ value F.n a.toNat := by exact_mod_cast this
  gcongr

end AsIfReal.Normcdf

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **Every finite input.** -/
theorem normcdff_correct {x : BitVec 32} (fx : finite x) : Nearest (normcdf (real x)) (as_if_normcdff_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have sg := Normcdf.signed_real x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have a0 : 0 ≤ real (AsIf.Atan.mag x) := by rw [rm]; positivity
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x32800000 with a | a
  · rw [AsIf.Ncdf.eq_half a, sg, Normcdf.normcdf_side]
    refine Normcdf.half_side _ a0 ?_
    have r : real 0x32800000#32 = 1/2^26 := by unfold real; rw [show val 0x32800000#32 = 2^123 by decide +kernel]; norm_num
    rw [← r, rm, Atan.real_of_code (by decide)]
    have : value F.n (AsIf.Atan.mag x).toNat < value F.n (0x32800000#32 : BitVec 32).toNat :=
      Nat.lt_of_not_le fun c => by have := value_le.mp c; change 0x32800000 ≤ _ at this; omega
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr this) (by positivity)
  have go (n : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x41680000) (p : x.toNat < 2^31 → x.toNat < 0x40c00000) :
      Nearest (normcdf (real x)) (as_if_normcdff_cr x) := by
    rcases AsIf.Ncdf.eq_main a n p with ⟨l, hl, e, r⟩ | ⟨t, r⟩
    · rw [r, e]; exact Normcdf.table_nearest hl
    · rw [r, sg, Normcdf.normcdf_side]
      refine Normcdf.main_nearest ⟨by rw [m]; exact a, ?_⟩ (Normcdf.hard_abs t)
      rw [m]
      by_cases s : 2^31 ≤ x.toNat
      · have := n s; omega
      · have := p (by omega); omega
  by_cases s : 2^31 ≤ x.toNat
  · rcases Nat.lt_or_ge (x.toNat % 2^31) 0x41680000 with c | c
    · exact go (fun _ => c) (fun h => by omega)
    · rw [AsIf.Ncdf.eq_zero s c f, sg, Normcdf.normcdf_side, decide_eq_true s]
      refine Erf.nearest_nil ?_
      have r : real 0x41680000#32 = 14.5 := by unfold real; rw [show val 0x41680000#32 = 29*2^148 by decide +kernel]; norm_num
      have le := Normcdf.word_le (a := AsIf.Atan.mag x) (b := 0x41680000#32) (by decide) (by omega) (by rw [m]; exact c)
      rw [r] at le
      have g := Normcdf.gone_value (x := real (AsIf.Atan.mag x)) (le_trans (by unfold AsIf.Ncdf.goneFrom; norm_num) le)
      have p := Normcdf.tail_pos (real (AsIf.Atan.mag x))
      change Erf.tailAt 1 Normcdf.root _ < _
      exact lt_of_le_of_lt (le_mul_of_one_le_left p.le (by norm_num)) g
  · rcases Nat.lt_or_ge x.toNat 0x40c00000 with c | c
    · exact go (fun h => by omega) (fun _ => c)
    · rw [AsIf.Ncdf.eq_one (by omega) c (by omega), sg, Normcdf.normcdf_side, decide_eq_false s]
      refine Normcdf.one_side ?_
      have r : real 0x40c00000#32 = 6 := by unfold real; rw [show val 0x40c00000#32 = 3*2^150 by decide +kernel]; norm_num
      have le := Normcdf.word_le (a := AsIf.Atan.mag x) (b := 0x40c00000#32) (by decide) (by omega)
        (by rw [m]; change 0x40c00000 ≤ _; omega)
      rw [r] at le
      exact le_trans (by norm_num) le

/-- The infinities give the limits 0 and 1. -/
theorem normcdff_infinity : as_if_normcdff_cr 0x7f800000#32 = 0x3f800000#32 ∧ as_if_normcdff_cr 0xff800000#32 = 0#32 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A NaN gives the default NaN. -/
theorem normcdff_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_normcdff_cr x = 0x7fc00000#32 := by
  rw [AsIf.Ncdf.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **The remaining inputs.** Both zeros give 1/2, and the infinities give 1 and 0. A NaN gives the default NaN. -/
theorem normcdff_special : as_if_normcdff_cr 0x00000000#32 = 0x3f000000#32 ∧ as_if_normcdff_cr 0x80000000#32 = 0x3f000000#32 ∧
    as_if_normcdff_cr 0x7f800000#32 = 0x3f800000#32 ∧ as_if_normcdff_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_normcdff_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, normcdff_infinity.1, normcdff_infinity.2, fun _ h => normcdff_nan h⟩

end AsIfReal
