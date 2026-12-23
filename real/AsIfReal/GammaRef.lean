import AsIfReal.GammaPoly
import AsIf.MathCore.GammaChecks

/-!
`Γ(5/2+t)` on `[-1/2, 1/2]` against the reference polynomial `R` and against `P`, the polynomial of
`asif_tgamma_25_df` with exact coefficients (both in `AsIf/MathCore/GammaPoly.lean`, units of `2^-100`).

The second derivative of `Φ(t) = log Γ(5/2+t) - log R(t)` is at most `2^-58` in size: the trigamma function is
twelve squares plus a Stirling tail with an error below `2^-61`, and `curveOk` holds on eight pieces of width `1/8`.
At the ends `Γ(2) = 1` and `Γ(3) = 2`, and `R` is within `2^-82` of both, so `|Φ| ≤ 2^-80 + 2^-61` on the interval by
convexity. `fitOk` on thirty-two pieces of width `1/32` gives `|P - R| ≤ 258/2^60*R`.
-/

namespace AsIfReal.GammaRef
open AsIf.GammaPoly hiding deriv norm
open AsIfReal.GammaPoly Real Set

set_option maxRecDepth 10000

/-! ### The pieces of the checks -/

/-- Every `u` in `[-N, N]` is within 1 of an odd number `2*m + 1 - N` with `m < N`. -/
theorem cover {N : ℕ} (hN : 0 < N) {u : ℝ} (lo : -(N:ℝ) ≤ u) (hi : u ≤ N) :
    ∃ m : ℕ, m < N ∧ |u - (2*m + 1 - N)| ≤ 1 := by
  have h0 : 0 ≤ (u + N)/2 := by linarith
  by_cases hf : ⌊(u + N)/2⌋₊ < N
  · refine ⟨⌊(u + N)/2⌋₊, hf, ?_⟩
    have a := Nat.floor_le h0
    have b := Nat.lt_floor_add_one ((u + N)/2)
    rw [abs_le]; constructor <;> linarith
  · refine ⟨N - 1, by omega, ?_⟩
    have f1 : (N:ℝ) ≤ ⌊(u + N)/2⌋₊ := by exact_mod_cast not_lt.mp hf
    have f2 := Nat.floor_le h0
    have e : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [e, abs_le]; constructor <;> linarith

theorem curve_at {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) :
    0 < R t ∧ |T 12 t*R t^2 - (R2 t*R t - R1 t^2)| ≤ R t^2/2^59 := by
  obtain ⟨m, hm, hu⟩ := cover (N := 8) (by norm_num) (u := 16*t) (by push_cast; linarith [ht.1])
    (by push_cast; linarith [ht.2])
  have hc : curveOk (2*(m:ℤ) - 7) 4 12 59 = true := by
    rcases lt_or_ge m 4 with h | h
    · exact curve_lo m h
    · have := curve_hi (m - 4) (by omega)
      rwa [show 2*((m - 4 : ℕ) : ℤ) + 1 = 2*(m:ℤ) - 7 by omega] at this
  have hv : |16*t - ((2*(m:ℤ) - 7 : ℤ) : ℝ)| ≤ 1 := by
    convert hu using 3
    push_cast
    ring
  have := curve_sound hc hv
  rwa [show (((2*(m:ℤ) - 7 : ℤ) : ℝ) + (16*t - ((2*(m:ℤ) - 7 : ℤ) : ℝ)))/2^4 = t by ring] at this

theorem fit_at {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) : |P t - R t| ≤ 258/2^60*R t := by
  obtain ⟨m, hm, hu⟩ := cover (N := 32) (by norm_num) (u := 64*t) (by push_cast; linarith [ht.1])
    (by push_cast; linarith [ht.2])
  have hc : fitOk (2*(m:ℤ) - 31) 6 258 60 = true := by
    rcases lt_or_ge m 8 with h | h
    · exact fit_0 m h
    rcases lt_or_ge m 16 with h' | h'
    · have := fit_1 (m - 8) (by omega)
      rwa [show 2*((m - 8 : ℕ) : ℤ) - 15 = 2*(m:ℤ) - 31 by omega] at this
    rcases lt_or_ge m 24 with h'' | h''
    · have := fit_2 (m - 16) (by omega)
      rwa [show 2*((m - 16 : ℕ) : ℤ) + 1 = 2*(m:ℤ) - 31 by omega] at this
    · have := fit_3 (m - 24) (by omega)
      rwa [show 2*((m - 24 : ℕ) : ℤ) + 17 = 2*(m:ℤ) - 31 by omega] at this
  have hv : |64*t - ((2*(m:ℤ) - 31 : ℤ) : ℝ)| ≤ 1 := by
    convert hu using 3
    push_cast
    ring
  have := (fit_sound hc hv).2
  rw [show (((2*(m:ℤ) - 31 : ℤ) : ℝ) + (64*t - ((2*(m:ℤ) - 31 : ℤ) : ℝ)))/2^6 = t by ring] at this
  push_cast at this
  exact this

/-! ### The second derivative -/

/-- `Φ = log Γ(5/2+t) - log R(t)` and its derivatives. -/
noncomputable def phi (t : ℝ) : ℝ := log (Gamma (5/2+t)) - log (R t)
noncomputable def phi1 (t : ℝ) : ℝ := digamma (5/2+t) - R1 t/R t
noncomputable def phi2 (t : ℝ) : ℝ := trigamma (5/2+t) - (R2 t*R t - R1 t*R1 t)/R t^2

theorem phi_deriv {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) : HasDerivAt phi (phi1 t) t := by
  have h : 0 < 5/2 + t := by linarith [ht.1]
  have g := (Stirling.logGamma_deriv h).comp_const_add (5/2) t
  exact g.sub ((R_deriv t).log (curve_at ht).1.ne')

theorem phi1_deriv {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) : HasDerivAt phi1 (phi2 t) t := by
  have h : 0 < 5/2 + t := by linarith [ht.1]
  have g := (Stirling.digamma_deriv h).comp_const_add (5/2) t
  rw [← Stirling.trigamma_sum h] at g
  exact g.sub ((R1_deriv t).div (R_deriv t) (curve_at ht).1.ne')

theorem trig_shift {x : ℝ} (h : 0 < x) (n : ℕ) :
    trigamma x = ∑ j ∈ Finset.range n, 1/(x+j)^2 + trigamma (x+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0 < x + n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    rw [ih, Finset.sum_range_succ, Stirling.trigamma_add_one p,
      show x + ((n+1 : ℕ) : ℝ) = x + n + 1 by push_cast; ring]
    ring

theorem phi2_le {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) : |phi2 t| ≤ 1/2^58 := by
  have h : 0 < 5/2 + t := by linarith [ht.1]
  obtain ⟨R0, c⟩ := curve_at ht
  have y0 : (14:ℝ) ≤ 5/2 + t + ((12:ℕ):ℝ) := by push_cast; linarith [ht.1]
  have near := Stirling.trigamma_near (x := 5/2 + t + ((12:ℕ):ℝ)) (by linarith)
  have b1 : 1/(5/2 + t + ((12:ℕ):ℝ)) ≤ 1/14 := one_div_le_one_div_of_le (by norm_num) y0
  have b0 : 0 ≤ 1/(5/2 + t + ((12:ℕ):ℝ)) := div_nonneg zero_le_one (by linarith)
  have tl : (1/(5/2 + t + ((12:ℕ):ℝ)))^17 ≤ (1/14)^17 := pow_le_pow_left₀ b0 b1 17
  have k : (3617:ℝ)/510*(1/14)^17 ≤ 1/2^59 := by norm_num
  have q : |T 12 t - (R2 t*R t - R1 t*R1 t)/R t^2| ≤ 1/2^59 := by
    have R2p : 0 < R t^2 := by positivity
    rw [show T 12 t - (R2 t*R t - R1 t*R1 t)/R t^2 = (T 12 t*R t^2 - (R2 t*R t - R1 t^2))/R t^2 by
      field_simp, abs_div, abs_of_pos R2p, div_le_iff₀ R2p]
    linarith
  have e : trigamma (5/2+t) - T 12 t =
      trigamma (5/2 + t + ((12:ℕ):ℝ)) - Stirling.tail (1/(5/2 + t + ((12:ℕ):ℝ))) := by
    rw [trig_shift h 12]
    unfold T
    ring
  have s : |trigamma (5/2+t) - T 12 t| ≤ 1/2^59 := by
    rw [e]
    have := mul_le_mul_of_nonneg_left tl (show (0:ℝ) ≤ 3617/510 by norm_num)
    linarith
  unfold phi2
  calc |trigamma (5/2+t) - (R2 t*R t - R1 t*R1 t)/R t^2|
      = |(trigamma (5/2+t) - T 12 t) + (T 12 t - (R2 t*R t - R1 t*R1 t)/R t^2)| := by ring_nf
    _ ≤ |trigamma (5/2+t) - T 12 t| + |T 12 t - (R2 t*R t - R1 t*R1 t)/R t^2| := abs_add_le _ _
    _ ≤ 1/2^59 + 1/2^59 := add_le_add s q
    _ = 1/2^58 := by norm_num

/-! ### Convexity -/

/-- A function on `[-1/2, 1/2]` with `f'' ≥ -M` stays below its values at the ends plus `M/8`. -/
theorem interp_up {f f1 f2 : ℝ → ℝ} {M E : ℝ}
    (d1 : ∀ t ∈ Icc (-1/2:ℝ) (1/2), HasDerivAt f (f1 t) t)
    (d2 : ∀ t ∈ Icc (-1/2:ℝ) (1/2), HasDerivAt f1 (f2 t) t)
    (b : ∀ t ∈ Icc (-1/2:ℝ) (1/2), -M ≤ f2 t) (M0 : 0 ≤ M) (e1 : f (-1/2) ≤ E) (e2 : f (1/2) ≤ E)
    {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) : f t ≤ E + M/8 := by
  have g1 (x : ℝ) (hx : x ∈ Icc (-1/2:ℝ) (1/2)) :
      HasDerivAt (fun y => f y + M*(y*y)/2) (f1 x + M*x) x := by
    have := (d1 x hx).add ((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul M).div_const 2)
    convert this using 1
    ring
  have g2 (x : ℝ) (hx : x ∈ Icc (-1/2:ℝ) (1/2)) : HasDerivAt (fun y => f1 y + M*y) (f2 x + M) x := by
    have := (d2 x hx).add ((hasDerivAt_id' x).const_mul M)
    convert this using 1
    ring
  have cv : ConvexOn ℝ (Icc (-1/2:ℝ) (1/2)) (fun y => f y + M*(y*y)/2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => f1 x + M*x) (f'' := fun x => f2 x + M)
      (convex_Icc _ _) (fun x hx => (g1 x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (g1 x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact (g2 x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      show 0 ≤ f2 x + M
      linarith [b x (Ioo_subset_Icc_self hx)]
  have m1 : (-1/2:ℝ) ∈ Icc (-1/2:ℝ) (1/2) := ⟨le_rfl, by norm_num⟩
  have m2 : (1/2:ℝ) ∈ Icc (-1/2:ℝ) (1/2) := ⟨by norm_num, le_rfl⟩
  have a0 : (0:ℝ) ≤ 1/2 - t := by linarith [ht.2]
  have b0 : (0:ℝ) ≤ 1/2 + t := by linarith [ht.1]
  have c := cv.2 m1 m2 a0 b0 (by ring)
  simp only [smul_eq_mul] at c
  rw [show (1/2 - t)*(-1/2) + (1/2 + t)*(1/2) = t by ring] at c
  have p1 := mul_le_mul_of_nonneg_left e1 a0
  have p2 := mul_le_mul_of_nonneg_left e2 b0
  have q := mul_nonneg M0 (mul_self_nonneg t)
  linarith

/-! ### The ends -/

theorem ev_zero (l : List ℤ) : ev l 0 = (l.headD 0 : ℝ) := by
  cases l <;> simp [ev]

theorem R_lo : R (-1/2) = 1 - 2740963786616/2^124 := by
  have h := ev_compose (-1) 1 refR 0
  rw [ev_zero, show (compose (-1) 1 refR).headD 0 = 2^124 - 2740963786616 from at_lo,
    show refR.length - 1 = 24 from rfl, show (((-1:ℤ):ℝ) + 0)/2^1 = -1/2 by norm_num] at h
  unfold R
  push_cast at h
  norm_num at h ⊢
  linarith

theorem R_hi : R (1/2) = 2 + 1827267423056/2^124 := by
  have h := ev_compose 1 1 refR 0
  rw [ev_zero, show (compose 1 1 refR).headD 0 = 2^125 + 1827267423056 from at_hi,
    show refR.length - 1 = 24 from rfl, show (((1:ℤ):ℝ) + 0)/2^1 = 1/2 by norm_num] at h
  unfold R
  push_cast at h
  norm_num at h ⊢
  linarith

theorem log_close {y d : ℝ} (h1 : y - 1 ≤ d) (h2 : 1 - y ≤ d) (hd : d ≤ 1/2) : |log y| ≤ 2*d := by
  have y0 : 0 < y := by linarith
  have d0 : 0 ≤ d := by linarith
  have y2 : 0 ≤ 2*y - 1 := by linarith
  have u := Real.log_le_sub_one_of_pos y0
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr y0)
  rw [Real.log_inv] at l
  have k : y⁻¹ - 1 ≤ 2*d := by
    rw [inv_eq_one_div, div_sub_one y0.ne', div_le_iff₀ y0]
    nlinarith [mul_nonneg d0 y2]
  rw [abs_le]; constructor <;> linarith

theorem gamma_three : Gamma 3 = 2 := by
  rw [show (3:ℝ) = (2:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem phi_lo : |phi (-1/2)| ≤ 1/2^80 := by
  unfold phi
  rw [show (5:ℝ)/2 + -1/2 = 2 by norm_num, Real.Gamma_two, Real.log_one, zero_sub, abs_neg, R_lo]
  have := log_close (y := 1 - 2740963786616/2^124) (d := 1/2^81) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem phi_hi : |phi (1/2)| ≤ 1/2^80 := by
  unfold phi
  rw [show (5:ℝ)/2 + 1/2 = 3 by norm_num, gamma_three, R_hi, ← Real.log_div (by norm_num) (by norm_num)]
  have := log_close (y := 2/(2 + 1827267423056/2^124)) (d := 1/2^81) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-! ### The results -/

theorem phi_le {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) : |phi t| ≤ 1/2^80 + 1/2^58/8 := by
  have M0 : (0:ℝ) ≤ 1/2^58 := by positivity
  rw [abs_le]; constructor
  · have := interp_up (f := fun x => -phi x) (f1 := fun x => -phi1 x) (f2 := fun x => -phi2 x) (M := 1/2^58)
      (E := 1/2^80) (fun x hx => (phi_deriv hx).neg) (fun x hx => (phi1_deriv hx).neg)
      (fun x hx => by have := abs_le.mp (phi2_le hx); show _ ≤ -phi2 x; linarith) M0
      (by have := abs_le.mp phi_lo; show -phi (-1/2) ≤ _; linarith)
      (by have := abs_le.mp phi_hi; show -phi (1/2) ≤ _; linarith) ht
    linarith
  · exact interp_up (f := phi) (f1 := phi1) (f2 := phi2) (fun x hx => phi_deriv hx) (fun x hx => phi1_deriv hx)
      (fun x hx => by have := abs_le.mp (phi2_le hx); linarith) M0 (abs_le.mp phi_lo).2 (abs_le.mp phi_hi).2 ht

/-- **The reference polynomial**: `R > 0` and `|Γ(5/2+t) - R(t)| ≤ R(t)/2^59` for `-1/2 ≤ t ≤ 1/2`. -/
theorem R_near {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) : 0 < R t ∧ |Gamma (5/2+t) - R t| ≤ R t/2^59 := by
  have R0 := (curve_at ht).1
  have g0 : 0 < Gamma (5/2+t) := Real.Gamma_pos_of_pos (by linarith [ht.1])
  have p := phi_le ht
  have p1 : |phi t| ≤ 1 := p.trans (by norm_num)
  have ex := Real.abs_exp_sub_one_le p1
  have Rn := R0.ne'
  have e : Gamma (5/2+t) = R t*exp (phi t) := by
    unfold phi
    rw [Real.exp_sub, Real.exp_log g0, Real.exp_log R0]
    field_simp
  refine ⟨R0, ?_⟩
  rw [e, show R t*exp (phi t) - R t = R t*(exp (phi t) - 1) by ring, abs_mul, abs_of_pos R0]
  calc R t*|exp (phi t) - 1| ≤ R t*(2*(1/2^80 + 1/2^58/8)) := by gcongr; linarith
    _ ≤ R t*(1/2^59) := mul_le_mul_of_nonneg_left (by norm_num) R0.le
    _ = R t/2^59 := by ring

/-- **The polynomial of the C code**: `|P(t) - Γ(5/2+t)| ≤ 261/2^60*Γ(5/2+t)` for `-1/2 ≤ t ≤ 1/2`. -/
theorem P_near {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) :
    |P t - Gamma (5/2+t)| ≤ 261/2^60*Gamma (5/2+t) := by
  obtain ⟨R0, rn⟩ := R_near ht
  have f := fit_at ht
  have tri := abs_sub_le (P t) (R t) (Gamma (5/2+t))
  rw [abs_sub_comm (R t)] at tri
  have lo : R t*(1 - 1/2^59) ≤ Gamma (5/2+t) := by
    have := (abs_le.mp rn).1
    linarith
  linarith

end AsIfReal.GammaRef
