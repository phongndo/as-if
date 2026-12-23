import AsIfReal.BesselJRows
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
The Taylor polynomial of `(1+u)^(-a)` with a remainder, for the amplitudes of the Bessel functions.
-/

namespace AsIfReal.BesselJ
open Set

set_option maxRecDepth 10000

/-- `binom(-a, k)`. -/
noncomputable def bin (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -(a/(k+1))*bin (a+1) k

noncomputable def tay (a : ℝ) (K : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range K, bin a k*u^k

theorem tay_deriv (a : ℝ) (K : ℕ) (u : ℝ) : HasDerivAt (tay a (K+1)) (-a*tay (a+1) K u) u := by
  have h : HasDerivAt (tay a (K+1)) (∑ k ∈ Finset.range (K+1), bin a k*((k:ℝ)*u^(k-1))) u := by
    unfold tay
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k u).const_mul _
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ', tay, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (k:ℝ)+1 ≠ 0 := by positivity
  rw [bin, Nat.add_sub_cancel]; push_cast; field_simp

/-- A function that vanishes at 0, with a derivative below `C*t^k`. -/
theorem bound_right {f f' : ℝ → ℝ} {C u : ℝ} {k : ℕ} (hu : 0 ≤ u) (h0 : f 0 = 0)
    (hf : ∀ t ∈ Icc 0 u, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 u, |f' t| ≤ C*t^k) :
    |f u| ≤ C*u^(k+1)/(k+1) := by
  have kp : (0:ℝ) < k+1 := by positivity
  have hg (t : ℝ) : HasDerivAt (fun t => C*t^(k+1)/(k+1)) (C*t^k) t := by
    refine (((hasDerivAt_pow (k+1) t).const_mul C).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]; push_cast; field_simp
  have mono (s : ℝ) (hs : s = 1 ∨ s = -1) : 0 ≤ C*u^(k+1)/(k+1) - s*f u := by
    have m : MonotoneOn (fun t => C*t^(k+1)/(k+1) - s*f t) (Icc 0 u) := by
      have d (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt (fun t => C*t^(k+1)/(k+1) - s*f t) (C*t^k - s*f' t) t := (hg t).sub ((hf t ht).const_mul s)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      rw [(d t ht').deriv]
      have := abs_le.mp (hb t ht')
      rcases hs with rfl | rfl <;> linarith [this.1, this.2]
    have := m (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
    simpa [h0] using this
  have a := mono 1 (Or.inl rfl)
  have b := mono (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> linarith

theorem bound_both {f f' : ℝ → ℝ} {C u : ℝ} {k : ℕ} (h0 : f 0 = 0) (hf : ∀ t, |t| ≤ |u| → HasDerivAt f (f' t) t)
    (hb : ∀ t, |t| ≤ |u| → |f' t| ≤ C*|t|^k) : |f u| ≤ C*|u|^(k+1)/(k+1) := by
  rcases le_total 0 u with p | p
  · have a : ∀ t ∈ Icc 0 u, |t| ≤ |u| := fun t ht => by rw [abs_of_nonneg ht.1, abs_of_nonneg p]; exact ht.2
    have := bound_right (C := C) (k := k) p h0 (fun t ht => hf t (a t ht)) (fun t ht => by
      have := hb t (a t ht); rwa [abs_of_nonneg ht.1] at this)
    rwa [abs_of_nonneg p]
  · have q : 0 ≤ -u := by linarith
    have a : ∀ t ∈ Icc 0 (-u), |-t| ≤ |u| := fun t ht => by
      rw [abs_neg, abs_of_nonneg ht.1, abs_of_nonpos p]; exact ht.2
    have := bound_right (f := fun t => f (-t)) (f' := fun t => -f' (-t)) (C := C) (k := k) q (by simpa using h0)
      (fun t ht => ((hf (-t) (a t ht)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)) (fun t ht => by
        have := hb (-t) (a t ht)
        change |(-f' (-t))| ≤ _
        rw [abs_neg]
        rwa [abs_neg, abs_of_nonneg ht.1] at this)
    simpa only [neg_neg, abs_of_nonpos p] using this

/-- **The remainder of the binomial series.** -/
theorem tay_near (K : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : |u| < 1) :
    |(1+u)^(-a) - tay a K u| ≤ |bin a K| *|u|^K*(1-|u|)^(-(a+K)) := by
  induction K generalizing a u with
  | zero =>
    have p : 0 < 1-|u| := by linarith
    have l : 1-|u| ≤ 1+u := by linarith [neg_abs_le u]
    simp only [tay, Finset.range_zero, Finset.sum_empty, sub_zero, bin, abs_one, pow_zero, one_mul, Nat.cast_zero, add_zero]
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos p l (by linarith)
  | succ K ih =>
    have p : 0 < 1-|u| := by linarith
    have E0 : 0 ≤ (1-|u|)^(-(a+((K+1 : ℕ) : ℝ))) := Real.rpow_nonneg p.le _
    have h := bound_both (f := fun t => (1+t)^(-a) - tay a (K+1) t) (f' := fun t => -a*((1+t)^(-(a+1)) - tay (a+1) K t))
      (C := a*|bin (a+1) K| *(1-|u|)^(-(a+((K+1 : ℕ) : ℝ)))) (u := u) (k := K) (by
        simp [tay, Finset.sum_range_succ', bin]) (fun t ht => by
        have t1 : 0 < 1+t := by linarith [neg_abs_le t]
        have d : HasDerivAt (fun t : ℝ => (1+t)^(-a)) (1*(-a)*(1+t)^(-a-1)) t :=
          ((hasDerivAt_id t).const_add 1).rpow_const (Or.inl t1.ne')
        refine (d.sub (tay_deriv a K t)).congr_deriv ?_
        rw [show -a-1 = -(a+1) by ring]; ring) (fun t ht => by
        have t1 : |t| < 1 := lt_of_le_of_lt ht hu
        have q : 0 < 1-|t| := by linarith
        have := ih (a := a+1) (by linarith) t1
        rw [abs_mul, abs_neg, abs_of_nonneg ha]
        have e : (1-|t|)^(-(a+1+(K:ℝ))) ≤ (1-|u|)^(-(a+((K+1 : ℕ) : ℝ))) := by
          rw [show -(a+1+(K:ℝ)) = -(a+((K+1 : ℕ) : ℝ)) by push_cast; ring]
          exact Real.rpow_le_rpow_of_nonpos p (by linarith) (by
            have : (0:ℝ) ≤ ((K+1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith)
        calc a * |(1+t)^(-(a+1)) - tay (a+1) K t| ≤ a*(|bin (a+1) K| *|t|^K*(1-|u|)^(-(a+((K+1 : ℕ) : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (this.trans ?_) ha
              gcongr
          _ = _ := by ring)
    refine h.trans (le_of_eq ?_)
    rw [bin, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ a/((K:ℝ)+1) by positivity)]
    ring

/-- The remainder after five terms for `|u| ≤ 2^-9`. -/
theorem tay5 (j : ℕ) {u : ℝ} (hu : |u| ≤ 1/2^9) :
    |(1+u)^(-((j:ℝ)+1/2)) - tay ((j:ℝ)+1/2) 5 u| ≤ |bin ((j:ℝ)+1/2) 5| *(1/2^45)*(1+1/2^8)^(j+6) := by
  have h := tay_near 5 (a := (j:ℝ)+1/2) (by positivity) (lt_of_le_of_lt hu (by norm_num))
  refine h.trans ?_
  have p1 : |u|^5 ≤ 1/2^45 := (pow_le_pow_left₀ (abs_nonneg _) hu 5).trans (by norm_num)
  have p : 0 < 1-|u| := by linarith [show (1:ℝ)/2^9 < 1 by norm_num]
  have p2 : (1-|u|)^(-((j:ℝ)+1/2+(5:ℕ))) ≤ (1+1/2^8)^(j+6) := by
    have b : (1-|u|)⁻¹ ≤ 1+1/2^8 := by
      rw [inv_le_comm₀ p (by positivity)]
      exact le_trans (by norm_num) (show 1-1/2^9 ≤ 1-|u| by linarith)
    have b1 : 1 ≤ (1-|u|)⁻¹ := (one_le_inv₀ p).mpr (by linarith [abs_nonneg u])
    rw [Real.rpow_neg p.le, ← Real.inv_rpow p.le]
    calc ((1-|u|)⁻¹)^((j:ℝ)+1/2+(5:ℕ)) ≤ ((1-|u|)⁻¹)^(((j+6 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le b1 (by push_cast; linarith)
      _ = ((1-|u|)⁻¹)^(j+6) := Real.rpow_natCast _ _
      _ ≤ _ := by gcongr
  gcongr

end AsIfReal.BesselJ
