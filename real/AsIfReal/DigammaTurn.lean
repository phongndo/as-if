import AsIfReal.DigammaPos
import AsIfReal.BesselJOsc
import AsIfReal.Sigmoid1
import AsIf.MathCore.DigammaMain

/-! The error of the pair for `π*cot (π*r)`. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.BesselJ (sin_move cos_move sinPoly_near cosPoly_near size_real)
open AsIfReal.Erf (parts_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r s d : DF} {w a : W} {y z t A B E u v φ : ℝ}

/-! ### The sine and the cosine -/

/-- The bounds of the two errors in units of `2^-48`. -/
noncomputable def sinLoss (t : ℝ) : ℝ := if t*(1+1/2^20) ≤ 1/41 then 8243/100*t else 2943/100*t + 3377/1000
noncomputable def cosLoss (t : ℝ) : ℝ := 2902/100 + 242/100*t^2

theorem fraction_near (h : Is r t (24/10/2^48*t)) (t0 : 1/2^36 ≤ t) (t1 : t ≤ 7854/10000) :
    Is (asif_mc_sincos_reduced r).1 (Real.sin t) (sinLoss t/2^48) ∧ Is (asif_mc_sincos_reduced r).2 (Real.cos t) (cosLoss t/2^48) := by
  obtain ⟨o, h⟩ := h
  have tp : 0 < t := lt_of_lt_of_le (by positivity) t0
  have at' : |t| = t := abs_of_pos tp
  have db := abs_near h
  rw [at'] at db
  obtain ⟨k1, k2⟩ := parts_of o
  have hb : |real r.hi| ≤ (1+1/2^21)*t := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have hl : (1-1/2^21)*t ≤ |real r.hi| := by
    have a1 := abs_sub_abs_le_abs_sub t (dv r)
    rw [abs_sub_comm, at'] at a1
    have a2 : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have low : Sincos.Low r.hi r.lo := by
    have s := o.small
    unfold real at s
    rw [abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity),
      abs_int, abs_int, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at s
    unfold Sincos.Low
    exact_mod_cast s
  have sz := size_real r.hi
  obtain ⟨n1, n2⟩ := Sincos.sincos_reduced o.hi o.lo low
    (by have : (((1/2^40 : ℚ)) : ℝ) ≤ ((Sincos.size r.hi : ℚ) : ℝ) := by rw [sz]; push_cast; norm_num [-abs_nonneg, -abs_mul] at *; linarith
        exact Rat.cast_le.mp this)
    (by have : ((Sincos.size r.hi : ℚ) : ℝ) ≤ ((51/64 : ℚ) : ℝ) := by rw [sz]; push_cast; norm_num [-abs_nonneg, -abs_mul] at *; linarith
        exact Rat.cast_le.mp this)
  rw [show (⟨r.hi, r.lo⟩ : DF) = r from rfl] at n1 n2
  have vr : ((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ) = dv r := by rw [Rat.cast_add, real_rv, real_rv]; rfl
  have v1 : |((Real32.rv r.hi + Real32.rv r.lo : ℚ) : ℝ)| ≤ 1 := by rw [vr]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have p1 := sinPoly_near v1
  have p2 := cosPoly_near v1
  rw [vr] at p1 p2
  have near {p : DF} {T e : ℚ} (N : Sincos.Near p T e) : |dv p - (T:ℝ)| ≤ (e:ℝ) := by
    have b := N.near
    have b1 := (Rat.cast_le (K := ℝ)).mpr b.1
    have b2 := (Rat.cast_le (K := ℝ)).mpr b.2
    unfold Sincos.sum at b1 b2
    push_cast at b1 b2
    rw [real_rv, real_rv] at b1 b2
    rw [abs_le]; exact ⟨b1, b2⟩
  have e1 := near n1
  have e2 := near n2
  have D0 := abs_nonneg (dv r - t)
  have small : 24/10/2^48*t ≤ 1/2^40 := by norm_num at *; linarith
  refine ⟨⟨Atanpi.ok_of_normal n1.fh n1.fl n1.normal, ?_⟩, ⟨Atanpi.ok_of_normal n2.fh n2.fl n2.normal, ?_⟩⟩
  · have m := sin_move (dv r) t
    have m' : |Real.sin (dv r) - Real.sin t| ≤ 2401/1000/2^48*t := by
      refine m.trans ?_
      calc |dv r - t| * (|Real.cos t| + |dv r - t|) ≤ (24/10/2^48*t)*(1 + 1/2^40) :=
            mul_le_mul h (add_le_add (Real.abs_cos_le_one t) (h.trans small)) (by positivity) (by positivity)
        _ ≤ _ := by norm_num; linarith
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) ((Sincos.sinPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.sin (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).1) (Real.sin (dv r)) (Real.sin t)
    have E : ((Sincos.sinError (Sincos.size r.hi) : ℚ) : ℝ) ≤
        (if t*(1+1/2^20) ≤ 1/41 then 80*(t*(1+1/2^20)) else 27*(t*(1+1/2^20)+1/8))/2^48 := by
      have hb' : |real r.hi| ≤ t*(1+1/2^20) := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
      unfold Sincos.sinError
      by_cases c : Sincos.size r.hi ≤ 1/41
      · rw [ite_eq_left c]
        have c' : |real r.hi| ≤ 1/41 := by
          rw [← sz]; have := (Rat.cast_le (K := ℝ)).mpr c; push_cast at this ⊢; exact this
        push_cast; rw [sz]
        split
        · norm_num [-abs_nonneg, -abs_mul] at *; linarith
        · norm_num [-abs_nonneg, -abs_mul] at *; linarith
      · rw [ite_eq_right c]
        have c' : 1/41 < |real r.hi| := by
          rw [← sz]; have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp c); push_cast at this ⊢; exact this
        rw [ite_eq_right (by linarith)]
        push_cast; rw [sz]
        norm_num [-abs_nonneg, -abs_mul] at *; linarith
    have E := e1.trans E
    unfold sinLoss
    split at E
    · rename_i c; rw [ite_eq_left c]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
    · rename_i c; rw [ite_eq_right c]; norm_num [-abs_nonneg, -abs_mul] at *; linarith
  · have m := cos_move (dv r) t
    have se : |Real.sin t| ≤ t := (AsIfReal.BesselJ.abs_sin_le t).trans at'.le
    have m' : |Real.cos (dv r) - Real.cos t| ≤ 241/100/2^48*t^2 := by
      refine m.trans ?_
      have : |Real.sin t| + |dv r - t| ≤ (1 + 1/2^40)*t := by norm_num [-abs_nonneg, -abs_mul] at *; linarith
      calc |dv r - t| * (|Real.sin t| + |dv r - t|) ≤ (24/10/2^48*t)*((1 + 1/2^40)*t) :=
            mul_le_mul h this (by positivity) (by positivity)
        _ = 24/10/2^48*(1 + 1/2^40)*t^2 := by ring
        _ ≤ _ := by gcongr; norm_num
    have s1 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) ((Sincos.cosPoly (Real32.rv r.hi + Real32.rv r.lo) : ℚ) : ℝ) (Real.cos (dv r))
    have s2 := abs_sub_le (dv (asif_mc_sincos_reduced r).2) (Real.cos (dv r)) (Real.cos t)
    have E : ((Sincos.cosError : ℚ) : ℝ) = 29/2^48 := by unfold Sincos.cosError; push_cast; rfl
    rw [E] at e2
    have q := sq_nonneg t
    unfold cosLoss
    norm_num [-abs_nonneg, -abs_mul] at *; linarith

/-! ### The quotient and the product with `π` -/

/-- The quotient of two pairs with a denominator near 1. -/
theorem _root_.AsIfReal.Stirling.Is.quot (h1 : Is r y A) (h2 : Is d z B) (a0 : A ≤ |y|/2^20) (b0 : B ≤ z/2^20) (z0 : 1/2 ≤ z)
    (z1 : z ≤ 2) (yl : 1/2^28 ≤ |y|) (yh : |y| ≤ 7/2) (e : ((A + B/z*|y|)*(1+1/2^19) + 705/100/2^48*|y|)/z ≤ E) :
    Is (asif_df_div r d) (y/z) E := by
  have az : |z| = z := abs_of_pos (by linarith)
  have H1 := h1.high a0
  have H2 := h2.high (by rw [az]; exact b0)
  rw [az] at H2
  have T1 := abs_near H1
  have T1' := abs_near (x := y) (y := real r.hi) (le_of_eq_of_le (abs_sub_comm _ _) H1)
  have T2 := abs_le.mp H2
  have hp : |real d.hi| = real d.hi := abs_of_pos (by norm_num at *; linarith)
  obtain ⟨o, -, m⟩ := AsIfReal.Sigmoid1.div_any h1.1 h2.1 (by rw [hp]; norm_num at *; linarith) (by rw [hp]; norm_num at *; linarith)
    (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, le_trans ?_ e⟩
  have D := abs_le.mp h2.2
  have dz : (1-1/2^20)*z ≤ dv d := by linarith [D.1]
  have zp : 0 < z := by linarith
  have d0 : 0 < dv d := lt_of_lt_of_le (by positivity) dz
  have B0 := (abs_nonneg _).trans h2.2
  have m : |dv d*dv (asif_df_div r d) - dv r| ≤ 704/100/2^48*|y| := by
    refine m.trans ?_
    norm_num [-abs_nonneg] at *; linarith
  have key : dv (asif_df_div r d) - y/z = ((dv d*dv (asif_df_div r d) - dv r) + (dv r - y) + -((dv d - z)*(y/z)))/dv d := by
    field_simp; ring
  have t1 := abs_add_le (dv d*dv (asif_df_div r d) - dv r + (dv r - y)) (-((dv d - z)*(y/z)))
  have t2 := abs_add_le (dv d*dv (asif_df_div r d) - dv r) (dv r - y)
  have t3 : |-((dv d - z)*(y/z))| ≤ B/z*|y| := by
    rw [abs_neg, abs_mul, abs_div, az]
    calc |dv d - z| * (|y|/z) ≤ B*(|y|/z) := by gcongr; exact h2.2
      _ = _ := by ring
  rw [key, abs_div, abs_of_pos d0]
  have b1 : B/z ≤ 1/2^20 := by rw [div_le_iff₀ zp]; linarith
  have b2 : B/z*|y| ≤ 1/2^20*|y| := by gcongr
  have b3 : 0 ≤ B/z*|y| := by positivity
  have A0 := (abs_nonneg _).trans h1.2
  have num := t1.trans (add_le_add (t2.trans (add_le_add m h1.2)) t3)
  calc _ ≤ (704/100/2^48*|y| + A + B/z*|y|)/dv d := by gcongr
    _ ≤ (704/100/2^48*|y| + A + B/z*|y|)/((1-1/2^20)*z) := by gcongr
    _ ≤ (((A + B/z*|y|)*(1+1/2^19) + 705/100/2^48*|y|)*(1-1/2^20))/((1-1/2^20)*z) := by
        gcongr
        norm_num [-abs_nonneg] at *; linarith
    _ = _ := by field_simp

theorem pi_pair : Is ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ π (97/100/2^48) := by
  have k : (finite 0x40490fdb#32 ∧ finite 0xb3bbbd2e#32) ∧ 2^24*(val 0xb3bbbd2e#32).natAbs ≤ (val 0x40490fdb#32).natAbs ∧
      1000*|(val 0x40490fdb#32 + val 0xb3bbbd2e#32) - AsIf.Sincos.pi100*2^49| ≤ 966*2^101 := by unfold finite; decide +kernel
  obtain ⟨⟨f1, f2⟩, s, n⟩ := k
  refine ⟨⟨f1, f2, natAbs_real s⟩, ?_⟩
  have p := AsIfReal.pi_near
  rw [abs_sub_comm] at p
  have n : 1000 * |((val 0x40490fdb#32 + val 0xb3bbbd2e#32 : ℤ) : ℝ) - AsIf.Sincos.pi100*2^49| ≤ 966*2^101 := by exact_mod_cast n
  have q : |dv ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ - (AsIfReal.piQ : ℝ)| ≤ 966/1000/2^48 := by
    have e : dv ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ - (AsIfReal.piQ : ℝ) =
        (((val 0x40490fdb#32 + val 0xb3bbbd2e#32 : ℤ) : ℝ) - AsIf.Sincos.pi100*2^49)/2^149 := by
      rw [dv_int]; unfold AsIfReal.piQ; push_cast; field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), div_le_iff₀ (by positivity)]
    norm_num [-abs_nonneg] at *; linarith
  have t := abs_sub_le (dv ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩) (AsIfReal.piQ : ℝ) π
  norm_num [-abs_nonneg] at *; linarith

theorem pi_bounds : (31415/10000 : ℝ) ≤ π ∧ π ≤ 31416/10000 := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor <;> norm_num at * <;> linarith

/-- The product with a word. -/
theorem angle (f : finite w) (h0 : 1/2^27 ≤ real w) (h1 : real w ≤ 1/4) :
    Is (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w) (π*real w) (24/10/2^48*(π*real w)) := by
  obtain ⟨p0, p1⟩ := pi_bounds
  have aw : |real w| = real w := abs_of_pos (lt_of_lt_of_le (by positivity) h0)
  have ap : |π| = π := abs_of_pos Real.pi_pos
  have q0 : 31415/10000*real w ≤ π*real w := by gcongr
  have q1 : π*real w ≤ 31416/10000*real w := by gcongr
  refine pi_pair.mulf f (by rw [ap]; norm_num at *; linarith) (by rw [ap, aw]; norm_num at *; linarith) (by rw [ap, aw]; norm_num at *; linarith) ?_
  rw [ap, aw]; norm_num at *; linarith

/-- The errors of the parts add up. -/
theorem quot_near {c s : DF} (h1 : Is c y (u/2^48*y)) (h2 : Is s z (v/2^48*z)) (u1 : u ≤ 250) (v1 : v ≤ 250)
    (y0 : 1/2^28 ≤ y) (y1 : y ≤ 1) (z0 : 1/2^28 ≤ z) (z1 : z ≤ 1) (one : 1/8 ≤ y ∨ 1/2 ≤ z) :
    Is (asif_df_mul ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (asif_df_div c s)) (π*(y/z)) ((u+v+134/10)/2^48*(π*(y/z))) := by
  obtain ⟨p0, p1⟩ := pi_bounds
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
  have ay : |y| = y := abs_of_pos yp
  have az : |z| = z := abs_of_pos zp
  have ap : |π| = π := abs_of_pos Real.pi_pos
  have k1 : u/2^48*y ≤ y/2^20 := by
    have : u/2^48*y ≤ 250/2^48*y := by gcongr
    norm_num at *; linarith
  have k2 : v/2^48*z ≤ z/2^20 := by
    have : v/2^48*z ≤ 250/2^48*z := by gcongr
    norm_num at *; linarith
  have e : ((u/2^48*y + v/2^48*z/z*|y|)*(1+1/2^19) + 705/100/2^48*|y|)/z ≤ (u+v+706/100)/2^48*(y/z) := by
    rw [ay, show v/2^48*z/z = v/2^48 by field_simp, show ((u/2^48*y + v/2^48*y)*(1+1/2^19) + 705/100/2^48*y)/z =
      ((u+v)*(1+1/2^19) + 705/100)/2^48*(y/z) by ring]
    gcongr ?_/2^48*(y/z)
    norm_num; linarith
  have i : Is (asif_df_div c s) (y/z) ((u+v+706/100)/2^48*(y/z)) := by
    rcases one with h | h
    · exact h1.div h2 (by rw [ay]; exact k1) k2 zp (by rw [ay]; exact h) (by rw [ay]; linarith) (by norm_num at *; linarith)
        (by norm_num at *; linarith) e
    · exact h1.quot h2 (by rw [ay]; exact k1) k2 h (by linarith) (by rw [ay]; exact y0) (by rw [ay]; linarith) e
  obtain ⟨q, hq⟩ : ∃ q, q = y/z := ⟨_, rfl⟩
  rw [← hq] at i ⊢
  have qp : 0 < q := by rw [hq]; positivity
  have q0 : 1/2^28 ≤ q := by
    rw [hq, le_div_iff₀ zp]
    calc 1/2^28*z ≤ 1/2^28*1 := by gcongr
      _ ≤ y := by linarith
  have q1 : q ≤ 2^28 := by rw [hq, div_le_iff₀ zp]; norm_num at *; linarith
  have aq : |q| = q := abs_of_pos qp
  have g0 : 31415/10000*q ≤ π*q := by gcongr
  have g1 : π*q ≤ 31416/10000*q := by gcongr
  refine pi_pair.mul i (by rw [ap]; norm_num at *; linarith) (by
      rw [aq]
      have : (u+v+706/100)/2^48*q ≤ (250+250+706/100)/2^48*q := by gcongr
      norm_num at *; linarith) (by rw [ap, aq]; norm_num at *; linarith) (by rw [ap, aq]; norm_num at *; linarith) ?_
  rw [ap, aq]
  have e : (97/100/2^48*q + (u+v+706/100)/2^48*q*π)*(1+1/2^21) + 601/100/2^48*(π*q) + 1/2^145 =
      ((97/100*q)*(1+1/2^21) + (u+v+706/100)*(1+1/2^21)*(π*q) + 601/100*(π*q))/2^48 + 1/2^145 := by ring
  have f : (u+v+706/100)*(1+1/2^21)*(π*q) ≤ (u+v+707/100)*(π*q) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    norm_num; linarith
  have tiny : 1/2^145 ≤ (1/2^60*(π*q))/2^48 := by norm_num at *; linarith
  rw [e]
  calc _ ≤ ((97/100*q)*(1+1/2^21) + (u+v+707/100)*(π*q) + 601/100*(π*q))/2^48 + (1/2^60*(π*q))/2^48 := by gcongr
    _ = ((97/100*q)*(1+1/2^21) + (u+v+707/100)*(π*q) + 601/100*(π*q) + 1/2^60*(π*q))/2^48 := by ring
    _ ≤ ((u+v+134/10)*(π*q))/2^48 := by
        gcongr
        have : (u+v+134/10)*(π*q) = (u+v+707/100)*(π*q) + 633/100*(π*q) := by ring
        rw [this]; norm_num at *; linarith
    _ = _ := by ring

/-! ### The size of the errors -/

theorem sin_low (h : 0 < φ) : φ*(1 - φ^2/6) ≤ Real.sin φ := by
  have := (Real.sin_gt_sub_cube h).le
  calc _ = φ - φ^3/6 := by ring
    _ ≤ _ := this

/-- Bounds relative to the values, for the sine and the cosine. -/
theorem losses (h0 : 0 < φ) (h1 : φ ≤ 7854/10000) : ∃ u v, 0 ≤ u ∧ u ≤ 250 ∧ 0 ≤ v ∧ v ≤ 250 ∧ cosLoss φ ≤ u*Real.cos φ ∧
    sinLoss φ ≤ v*Real.sin φ ∧ u + v ≤ 1986/10 ∧ (15/100 ≤ φ → u + v ≤ 866/10) ∧ (φ ≤ 15/100 → (u + v)*φ ≤ 591/10*φ + 34/10) := by
  have c := Real.one_sub_sq_div_two_le_cos (x := φ)
  have s := sin_low h0
  have q0 := sq_nonneg φ
  have big : sinLoss φ ≤ 2943/100*φ + 3377/1000 := by
    unfold sinLoss; split
    · norm_num at *; linarith
    · exact le_rfl
  -- Between two bounds of the angle.
  have mid {l h : ℝ} (l0 : 0 < l) (hl : l ≤ φ) (hh : φ ≤ h) (h2 : h ≤ 1) {u v : ℝ} (k1 : 2902/100 + 242/100*h^2 ≤ u*(1 - h^2/2))
      (k2 : 2943/100 + 3377/1000/l ≤ v*(1 - h^2/6)) (u0 : 0 ≤ u) (v0 : 0 ≤ v) : cosLoss φ ≤ u*Real.cos φ ∧ sinLoss φ ≤ v*Real.sin φ := by
    have q : φ^2 ≤ h^2 := by gcongr
    have q1 : h^2 ≤ 1 := pow_le_one₀ (by linarith) h2
    constructor
    · unfold cosLoss
      calc _ ≤ 2902/100 + 242/100*h^2 := by gcongr
        _ ≤ u*(1 - h^2/2) := k1
        _ ≤ u*(1 - φ^2/2) := by gcongr
        _ ≤ _ := by gcongr
    · have a : 3377/1000 ≤ 3377/1000/l*φ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ l0]; gcongr
      calc _ ≤ (2943/100 + 3377/1000/l)*φ := by linarith
        _ ≤ v*(1 - h^2/6)*φ := by gcongr
        _ ≤ v*(1 - φ^2/6)*φ := by gcongr
        _ = v*(φ*(1 - φ^2/6)) := by ring
        _ ≤ _ := by gcongr
  rcases le_or_gt φ (15/100) with a | a
  · have q : φ^2 ≤ (15/100)^2 := by gcongr
    have c1 : cosLoss φ ≤ 2945/100*Real.cos φ := by
      have : 2945/100*(1 - φ^2/2) ≤ 2945/100*Real.cos φ := by gcongr
      unfold cosLoss; norm_num at *; linarith
    have s1 : φ*(99625/100000) ≤ Real.sin φ := by
      refine le_trans ?_ s; gcongr; norm_num at *; linarith
    by_cases k : φ*(1+1/2^20) ≤ 1/41
    · refine ⟨2945/100, 8275/100, by norm_num, by norm_num, by norm_num, by norm_num, c1, ?_, by norm_num, fun b => by linarith, fun _ => ?_⟩
      · unfold sinLoss; rw [ite_eq_left k]; linarith
      · norm_num at *; linarith
    · have k1 : 1000/41001 ≤ φ := by norm_num at *; linarith
      refine ⟨2945/100, 2955/100 + 339/100/φ, by norm_num, by norm_num, by positivity, ?_, c1, ?_, ?_, fun b => ?_, fun _ => ?_⟩
      · have : 339/100/φ ≤ 1391/10 := by rw [div_le_iff₀ h0]; linarith
        linarith
      · refine big.trans ?_
        have e : (2955/100 + 339/100/φ)*(φ*(99625/100000)) = (2955/100*φ + 339/100)*(99625/100000) := by field_simp
        calc _ ≤ (2955/100 + 339/100/φ)*(φ*(99625/100000)) := by rw [e]; linarith
          _ ≤ _ := by gcongr
      · have : 339/100/φ ≤ 1391/10 := by rw [div_le_iff₀ h0]; linarith
        linarith
      · have : 339/100/φ ≤ 226/10 := by rw [div_le_iff₀ h0]; linarith
        linarith
      · have e : (2945/100 + (2955/100 + 339/100/φ))*φ = 59*φ + 339/100 := by field_simp; ring
        rw [e]; linarith
  · rcases le_or_gt φ (3/10) with b | b
    · obtain ⟨m1, m2⟩ := mid (l := 15/100) (h := 3/10) (u := 307/10) (v := 528/10) (by norm_num) a.le b (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      exact ⟨307/10, 528/10, by norm_num, by norm_num, by norm_num, by norm_num, m1, m2, by norm_num, fun _ => by norm_num, fun _ => by linarith⟩
    · rcases le_or_gt φ (55/100) with c | c
      · obtain ⟨m1, m2⟩ := mid (l := 3/10) (h := 55/100) (u := 351/10) (v := 429/10) (by norm_num) b.le c (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        exact ⟨351/10, 429/10, by norm_num, by norm_num, by norm_num, by norm_num, m1, m2, by norm_num, fun _ => by norm_num, fun _ => by linarith⟩
      · obtain ⟨m1, m2⟩ := mid (l := 55/100) (h := 7854/10000) (u := 442/10) (v := 397/10) (by norm_num) c.le h1 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        exact ⟨442/10, 397/10, by norm_num, by norm_num, by norm_num, by norm_num, m1, m2, by norm_num, fun _ => by norm_num, fun _ => by linarith⟩

/-- The error of the pair for `c = |π*cot (π*r)|`, in units of `2^-48`. -/
noncomputable def loss (c : ℝ) : ℝ := if c ≤ 20 then 100*c + min (114*c) 11 else 212*c

theorem loss_large {c : ℝ} (h : 20 < c) : loss c = 212*c := by unfold loss; exact ite_eq_right (not_le.mpr h)

theorem loss_mid {c : ℝ} (h : 0 ≤ c) : 100*c ≤ loss c := by
  unfold loss; split
  · have : 0 ≤ min (114*c) 11 := by positivity
    linarith
  · linarith

theorem loss_small {c : ℝ} (h : c ≤ 20) : loss c = 100*c + min (114*c) 11 := by unfold loss; exact ite_eq_left h

/-- The code for `0 < w ≤ 1/2`. -/
def positive (w : W) : DF :=
  let t := cond (fle w 0x3e800000#32) (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w))
    (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (fsub 0x3f000000#32 w))).swap
  asif_df_mul ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (asif_df_div t.2 t.1)

theorem positive_low (f : finite w) (h0 : 1/2^26 ≤ real w) (h1 : real w ≤ 1/4) :
    Is (positive w) (turn (real w)) (loss (turn (real w))/2^48) ∧ (real w ≤ 1/2^8 → turn (real w) ≤ 10^10 ∧
      Is (positive w) (turn (real w)) (126/2^48*turn (real w))) := by
  obtain ⟨p0, p1⟩ := pi_bounds
  have w0 : 0 < real w := lt_of_lt_of_le (by positivity) h0
  have T : (0:ℝ) < 2^149 := by positivity
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  have le : fle w 0x3e800000#32 = true := by
    rw [AsIf.MathCore.fle_iff f q.1, q.2]
    unfold real at h1; rw [div_le_iff₀ T] at h1
    have : (val w : ℝ) ≤ 2^147 := h1.trans (by norm_num)
    exact_mod_cast this
  have q0 : 31415/10000*real w ≤ π*real w := by gcongr
  have q1 : π*real w ≤ 31416/10000*real w := by gcongr
  obtain ⟨i1, i2⟩ := fraction_near (angle f (le_trans (by norm_num) h0) h1) (by norm_num at *; linarith) (by norm_num at *; linarith)
  unfold positive
  rw [le, Bool.cond_true]
  generalize asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w) = t at *
  have hφ : turn (real w) = π*(Real.cos (π*real w)/Real.sin (π*real w)) := rfl
  rw [hφ]
  obtain ⟨φ, e⟩ : ∃ φ, φ = π*real w := ⟨_, rfl⟩
  rw [← e] at i1 i2 q0 q1 ⊢
  have φ0 : 1/2^25 ≤ φ := by norm_num at *; linarith
  have φ1 : φ ≤ 7854/10000 := by norm_num at *; linarith
  have φp : 0 < φ := lt_of_lt_of_le (by positivity) φ0
  obtain ⟨u, v, -, u1, -, v1, l1, l2, l3, l4, l5⟩ := losses φp φ1
  have c := Real.one_sub_sq_div_two_le_cos (x := φ)
  have s := sin_low φp
  have s2 := (Real.sin_le φp.le)
  have sq : φ^2 ≤ (7854/10000)^2 := by gcongr
  have cl : 69/100 ≤ Real.cos φ := by norm_num at *; linarith
  have sl : 89/100*φ ≤ Real.sin φ := by
    refine le_trans ?_ s
    rw [mul_comm]; gcongr; norm_num at *; linarith
  have sp : 0 < Real.sin φ := lt_of_lt_of_le (by positivity) sl
  have near (u v : ℝ) (u1 : u ≤ 250) (v1 : v ≤ 250) (l1 : cosLoss φ ≤ u*Real.cos φ) (l2 : sinLoss φ ≤ v*Real.sin φ) :=
    quot_near (c := t.2) (s := t.1) (i2.mono (le_of_le_of_eq (div_le_div_of_nonneg_right l1 (by positivity)) (by ring)))
      (i1.mono (le_of_le_of_eq (div_le_div_of_nonneg_right l2 (by positivity)) (by ring))) u1 v1 (by norm_num at *; linarith)
      (Real.cos_le_one φ) (by norm_num at *; linarith) (Real.sin_le_one φ) (.inl (by linarith))
  have Cp : 0 < π*(Real.cos φ/Real.sin φ) := by positivity
  constructor
  · refine (near u v u1 v1 l1 l2).mono ?_
    rw [div_mul_eq_mul_div]
    gcongr ?_/2^48
    rcases le_or_gt (15/100) φ with a | a
    · refine le_trans ?_ (loss_mid Cp.le)
      gcongr; linarith [l4 a]
    · have big : 20 < π*(Real.cos φ/Real.sin φ) := by
        have cl : 988/1000 ≤ Real.cos φ := by
          have : φ^2 ≤ (15/100)^2 := by gcongr
          norm_num at *; linarith
        have : 988/150 ≤ Real.cos φ/Real.sin φ := by rw [le_div_iff₀ sp]; linarith
        calc (20:ℝ) < 31415/10000*(988/150) := by norm_num
          _ ≤ _ := by gcongr
      rw [loss_large big]; gcongr; linarith
  · intro r1
    have φ2 : φ*(1+1/2^20) ≤ 1/41 := by norm_num at *; linarith
    have sq : φ^2 ≤ (1/41)^2 := by gcongr; linarith [mul_nonneg φp.le (by positivity : (0:ℝ) ≤ 1/2^20)]
    have c1 : cosLoss φ ≤ 2905/100*Real.cos φ := by
      have : 2905/100*(1 - φ^2/2) ≤ 2905/100*Real.cos φ := by gcongr
      unfold cosLoss; norm_num at *; linarith
    have s1 : sinLoss φ ≤ 8246/100*Real.sin φ := by
      have : φ*(9999/10000) ≤ Real.sin φ := by
        refine le_trans ?_ s; gcongr; norm_num at *; linarith
      unfold sinLoss; rw [ite_eq_left φ2]; linarith
    refine ⟨?_, (near _ _ (by norm_num) (by norm_num) c1 s1).mono (by gcongr; norm_num)⟩
    have : Real.cos φ/Real.sin φ ≤ 2^26 := by
      rw [div_le_iff₀ sp]; have := Real.cos_le_one φ; norm_num at *; linarith
    calc _ ≤ 31416/10000*(2^26:ℝ) := by gcongr
      _ ≤ _ := by norm_num

theorem positive_high (f : finite w) (h0 : 1/4 < real w) (h1 : real w ≤ 1/2) :
    Is (positive w) (turn (real w)) (loss (turn (real w))/2^48) := by
  obtain ⟨p0, p1⟩ := pi_bounds
  have T : (0:ℝ) < 2^149 := by positivity
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  have g : (2^147:ℤ) < val w := by
    unfold real at h0; rw [lt_div_iff₀ T] at h0
    have : (2^147:ℝ) < val w := lt_of_eq_of_lt (by norm_num) h0
    exact_mod_cast this
  have g1 : val w ≤ 2^148 := by
    unfold real at h1; rw [div_le_iff₀ T] at h1
    have : (val w : ℝ) ≤ 2^148 := h1.trans (by norm_num)
    exact_mod_cast this
  have gt : fle w 0x3e800000#32 = false := by
    rw [Bool.eq_false_iff, ne_eq, AsIf.MathCore.fle_iff f q.1, q.2]; exact not_le.mpr g
  -- The complement is exact.
  obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain f (e := 124) (by omega) : 2^124 ∣ (val w).natAbs)
  have diff : val 0x3f000000#32 - val w = (2^24 - k)*2^124 := by rw [word_half.2, hk]; push_cast; ring
  obtain ⟨fd, ed⟩ := fsub_exact word_half.1 f (fits_of (2^24 - k).natAbs 124 (by rw [diff, Int.natAbs_mul, Int.natAbs_pow]; rfl)
    (by push_cast at hk; omega) (by norm_num))
  have rd : real (fsub 0x3f000000#32 w) = 1/2 - real w := by
    unfold real; rw [ed, word_half.2]; push_cast; ring
  by_cases half : k = 2^24
  · have e0 : real w = 1/2 := by unfold real; rw [hk, half]; push_cast; norm_num
    have ew : w = 0x3f000000#32 := word_eq f word_half.1 (by rw [word_half.2, hk, half]; norm_num) (by omega)
    have z : turn (1/2) = 0 := by unfold turn; rw [show π*(1/2) = π/2 by ring, Real.cos_pi_div_two]; simp
    rw [e0, z, ew]
    have k : (finite (positive 0x3f000000#32).hi ∧ finite (positive 0x3f000000#32).lo) ∧ val (positive 0x3f000000#32).hi = 0 ∧
        val (positive 0x3f000000#32).lo = 0 := by unfold finite; decide +kernel
    generalize positive 0x3f000000#32 = R at *
    obtain ⟨⟨f1, f2⟩, e1, e2⟩ := k
    refine ⟨⟨f1, f2, natAbs_real (by rw [e2]; simp)⟩, ?_⟩
    have : dv R = 0 := by rw [dv_int, e1, e2]; simp
    rw [this, _root_.sub_self, abs_zero]
    unfold loss; norm_num
  unfold positive
  rw [gt, Bool.cond_false]
  have b0 : 1/2^25 ≤ real (fsub 0x3f000000#32 w) := by
    unfold real; rw [ed, diff, le_div_iff₀ T]
    have : (1:ℤ) ≤ 2^24 - k := by push_cast at hk; omega
    have : (1:ℝ) ≤ 2^24 - k := by exact_mod_cast this
    push_cast; norm_num at *; linarith
  have b1 : real (fsub 0x3f000000#32 w) ≤ 1/4 := by rw [rd]; linarith
  have w0 : 0 < real (fsub 0x3f000000#32 w) := lt_of_lt_of_le (by positivity) b0
  have q0 : 31415/10000*real (fsub 0x3f000000#32 w) ≤ π*real (fsub 0x3f000000#32 w) := by gcongr
  have q1 : π*real (fsub 0x3f000000#32 w) ≤ 31416/10000*real (fsub 0x3f000000#32 w) := by gcongr
  obtain ⟨i1, i2⟩ := fraction_near (angle fd (le_trans (by norm_num) b0) b1) (by norm_num at *; linarith) (by norm_num at *; linarith)
  generalize asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (fsub 0x3f000000#32 w)) = t at *
  rw [rd] at i1 i2 q0 q1 b0 b1
  obtain ⟨φ, e⟩ : ∃ φ, φ = π*(1/2 - real w) := ⟨_, rfl⟩
  have hφ : turn (real w) = π*(Real.sin φ/Real.cos φ) := by
    unfold turn
    rw [show π*real w = π/2 - φ by rw [e]; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  rw [hφ]
  rw [← e] at i1 i2 q0 q1
  have φ0 : 1/2^24 ≤ φ := by norm_num at *; linarith
  have φ1 : φ ≤ 7854/10000 := by norm_num at *; linarith
  have φp : 0 < φ := lt_of_lt_of_le (by positivity) φ0
  obtain ⟨u, v, u0, u1, v0, v1, l1, l2, l3, l4, l5⟩ := losses φp φ1
  have c := Real.one_sub_sq_div_two_le_cos (x := φ)
  have s := sin_low φp
  have s2 := (Real.sin_le φp.le)
  have sq : φ^2 ≤ (7854/10000)^2 := by gcongr
  have cl : 69/100 ≤ Real.cos φ := by norm_num at *; linarith
  have sl : 89/100*φ ≤ Real.sin φ := by
    refine le_trans ?_ s
    rw [mul_comm]; gcongr; norm_num at *; linarith
  have sp : 0 < Real.sin φ := lt_of_lt_of_le (by positivity) sl
  have near := quot_near (c := t.1) (s := t.2) (i1.mono (le_of_le_of_eq (div_le_div_of_nonneg_right l2 (by positivity)) (by ring)))
      (i2.mono (le_of_le_of_eq (div_le_div_of_nonneg_right l1 (by positivity)) (by ring))) v1 u1 (by norm_num at *; linarith)
      (Real.sin_le_one φ) (by norm_num at *; linarith) (Real.cos_le_one φ) (.inr (by linarith))
  have Cp : 0 < π*(Real.sin φ/Real.cos φ) := by positivity
  refine near.mono ?_
  rw [div_mul_eq_mul_div]
  gcongr ?_/2^48
  rcases le_or_gt (15/100) φ with a | a
  · refine le_trans ?_ (loss_mid Cp.le)
    gcongr; linarith [l4 a]
  · have cl : 9887/10000 ≤ Real.cos φ := by
      have : φ^2 ≤ (15/100)^2 := by gcongr
      norm_num at *; linarith
    have r1 : Real.sin φ/Real.cos φ ≤ φ/(9887/10000) := by gcongr
    have C1 : π*(Real.sin φ/Real.cos φ) ≤ 31776/10000*φ := by
      calc _ ≤ 31416/10000*(φ/(9887/10000)) := by gcongr
        _ ≤ _ := by linarith
    have l5 := l5 a.le
    obtain ⟨C, hC⟩ : ∃ C, C = π*(Real.sin φ/Real.cos φ) := ⟨_, rfl⟩
    rw [← hC] at C1 Cp ⊢
    rw [loss_small (by linarith)]
    rcases min_cases (114*C) 11 with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
    · have : (v+u+134/10)*C ≤ 212*C := by gcongr; linarith
      linarith
    · have : (v+u)*C ≤ (v+u)*(31776/10000*φ) := mul_le_mul_of_nonneg_left C1 (add_nonneg v0 u0)
      have : (v+u)*(31776/10000*φ) = 31776/10000*((u+v)*φ) := by ring
      have C0 : 3129/1000*φ ≤ C := by
        have r0 : Real.sin φ ≤ Real.sin φ/Real.cos φ := by
          rw [le_div_iff₀ (by linarith)]; exact mul_le_of_le_one_right sp.le (Real.cos_le_one φ)
        have : φ*(9962/10000) ≤ Real.sin φ := by
          refine le_trans ?_ s; gcongr
          have : φ^2 ≤ (15/100)^2 := by gcongr
          norm_num at *; linarith
        rw [hC]
        calc _ ≤ 31415/10000*(φ*(9962/10000)) := by linarith
          _ ≤ _ := by gcongr; linarith
      linarith

/-! ### Both signs -/

theorem turn_neg (r : ℝ) : turn (-r) = -turn r := by
  unfold turn; rw [show π*-r = -(π*r) by ring, Real.cos_neg, Real.sin_neg, div_neg]; ring

theorem turn_nonneg {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1/2) : 0 ≤ turn r := by
  have p := Real.pi_pos
  have a : 0 < π*r := by positivity
  have b : π*r ≤ π/2 := by nlinarith
  unfold turn
  exact mul_nonneg p.le (div_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b)
    (Real.sin_nonneg_of_nonneg_of_le_pi a.le (by linarith)))

theorem mag_real (x : W) : real (fabsf x) = |real x| := by
  have T : (0:ℝ) < 2^149 := by positivity
  unfold fabsf
  have a := (val_code x).1
  have b := (val_code (x &&& 0x7fffffff#32)).2.1 (by rw [mag_eq]; omega)
  have c := (val_code (x &&& 0x7fffffff#32)).1
  rw [mag_eq, Nat.mod_mod, ← a] at c
  have e : (val (x &&& 0x7fffffff#32) : ℝ) = |(val x : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; congr 1; omega
  unfold real
  rw [e, abs_div, abs_of_pos T]

theorem mag_finite {x : W} (fx : finite x) : finite (fabsf x) := by
  unfold fabsf finite at *
  rw [mag_eq]
  change x.toNat % 2^31 % 2^31 < F.inf
  rw [Nat.mod_mod]; exact fx

theorem turn_eq_flip (w : W) : AsIf.Digamma.cotOf w = AsIf.Digamma.flip (flt w 0#32) (positive (fabsf w)) := rfl

/-- **The pair for `π*cot (π*w)`.** -/
theorem turn_word (f : finite w) (h0 : 1/2^26 ≤ |real w|) (h1 : |real w| ≤ 1/2) :
    Is (AsIf.Digamma.cotOf w) (turn (real w)) (loss |turn (real w)|/2^48) ∧
      (|real w| ≤ 1/2^8 → |turn (real w)| ≤ 10^10 ∧ Is (AsIf.Digamma.cotOf w) (turn (real w)) (126/2^48 * |turn (real w)|)) := by
  have fa := mag_finite f
  have w0 : 0 < |real w| := lt_of_lt_of_le (by positivity) h0
  have n := turn_nonneg w0 h1
  rw [← mag_real] at h0 h1 n ⊢
  have both : Is (positive (fabsf w)) (turn (real (fabsf w))) (loss (turn (real (fabsf w)))/2^48) ∧
      (real (fabsf w) ≤ 1/2^8 → turn (real (fabsf w)) ≤ 10^10 ∧
        Is (positive (fabsf w)) (turn (real (fabsf w))) (126/2^48*turn (real (fabsf w)))) := by
    rcases le_or_gt (real (fabsf w)) (1/4) with c | c
    · exact positive_low fa h0 c
    · exact ⟨positive_high fa c h1, fun k => by norm_num at *; linarith⟩
  rw [turn_eq_flip]
  have fz : finite (0#32 : W) := by unfold finite; decide +kernel
  rw [AsIf.MathCore.flt_eq f fz, show val (0#32 : W) = 0 by decide +kernel]
  generalize positive (fabsf w) = R at *
  by_cases c : val w < 0
  · have rn : real w < 0 := by unfold real; exact div_neg_of_neg_of_pos (by exact_mod_cast c) (by positivity)
    have e : turn (real w) = -turn (real (fabsf w)) := by rw [mag_real, abs_of_neg rn, turn_neg, neg_neg]
    rw [decide_eq_true c, e, abs_neg, abs_of_nonneg n]
    exact ⟨both.1.neg, fun k => ⟨(both.2 k).1, (both.2 k).2.neg⟩⟩
  · have rn : 0 ≤ real w := by unfold real; exact div_nonneg (by exact_mod_cast not_lt.mp c) (by positivity)
    have e : turn (real w) = turn (real (fabsf w)) := by rw [mag_real, abs_of_nonneg rn]
    rw [decide_eq_false c, e, abs_of_nonneg n]
    exact both

end AsIfReal.Digamma
