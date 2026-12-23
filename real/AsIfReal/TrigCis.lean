import AsIfReal.TrigLane
import AsIfReal.TrigPi
import AsIf.MathCore.TrigCis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
A constant that passes `cisOk A N` is within `3/2` of `2^80 e^{iα}`, `α = A/2^330`.
-/

namespace AsIfReal.Trig
open AsIf.Trig AsIfReal Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem sgn_real (neg : Bool) (j : ℕ) : (sgn neg j : ℝ) = (-1)^(j/2) * (if neg then (-1)^j else 1) := by
  have e : (sgn neg j : ℝ) = (-1)^(j/2 + cond neg j 0) := by
    unfold sgn
    generalize j/2 + cond neg j 0 = k
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow, show (k % 2 == 0) = true from beq_iff_eq.mpr (Nat.even_iff.mp h)]; rfl
    · rw [h.neg_one_pow, show (k % 2 == 0) = false by rw [Nat.odd_iff.mp h]; rfl]; simp
  rw [e, pow_add]; cases neg <;> simp

theorem term_real {aT n j : ℕ} (hj : j ≤ n - 1) :
    ((term aT n j : ℕ) : ℝ) = (aT:ℝ)^j * 2^(330*(n-1-j)) * ((n-1).factorial / j.factorial) := by
  unfold term
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, fact_eq, fact_eq,
    Nat.cast_div (Nat.factorial_dvd_factorial hj) (by positivity), Nat.cast_ofNat]

/-- `taylor` is a partial sum of the series at `±aT/2^330`, scaled by `(n-1)!*2^(330*(n-1))`. -/
theorem taylor_eq (aT : ℕ) (neg : Bool) (n : ℕ) (cos : Bool) : ∀ m ≤ n, (taylor aT neg n cos m : ℝ) =
    (tscale n : ℝ) * ∑ i ∈ Finset.range m, (coeff cos i : ℝ) * ((if neg then -(aT:ℝ) else aT)/2^330)^i := by
  intro m
  induction m with
  | zero => intro _; simp [taylor]
  | succ m ih =>
    intro hm
    rw [taylor, Finset.sum_range_succ, mul_add, Int.cast_add, ih (by omega)]
    congr 1
    have sc : (tscale n : ℝ) = (n-1).factorial * 2^(330*(n-1)) := by
      unfold tscale; rw [Nat.cast_mul, Nat.cast_pow, fact_eq, Nat.cast_ofNat]
    rw [sc]
    have d := term_real (aT := aT) (show m ≤ n - 1 by omega)
    have p : (2:ℝ)^(330*(n-1)) = 2^(330*(n-1-m)) * (2^330)^m := by
      rw [← pow_mul, ← pow_add]; congr 1; rw [← Nat.mul_add]; congr 1; omega
    have s : ((if neg then -(aT:ℝ) else aT)/2^330)^m = (if neg then (-1)^m else 1) * (aT:ℝ)^m / (2^330)^m := by
      rw [div_pow]; cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      · simp only [↓reduceIte]; rw [neg_pow]
    have f : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [s, p]
    unfold coeff
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> cases cos <;> cases neg <;> simp [h, sgn_real, d] <;>
      field_simp

theorem tscale_pos (n : ℕ) : 0 < tscale n := by
  unfold tscale
  exact Nat.mul_pos (by rw [fact_eq]; exact Nat.factorial_pos _) (Nat.two_pow_pos _)

theorem norm_le_parts (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z

theorem cast_natAbs (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- One part of the check: `x` is within `3/4` of `2^80` times `cos` or `sin` of `α = A/2^330`. -/
theorem part_near {A N aT : ℕ} {neg : Bool} {x : ℤ} (cos : Bool) (hN : N < 2^200) (hT : aT ≤ 4*2^330)
    (ht : (if neg then -(aT:ℝ) else aT)/2^330 = A/2^330 - N*(2*(piT:ℝ)))
    (hx : 8*(x*tscale 44 - 2^80*taylor aT neg 44 cos 44).natAbs ≤ 5*tscale 44) :
    |(x:ℝ) - 2^80 * trig cos ((A:ℝ)/2^330)| ≤ 3/4 := by
  set t : ℝ := (if neg then -(aT:ℝ) else aT)/2^330
  have K0 : (0:ℝ) < tscale 44 := Nat.cast_pos.mpr (tscale_pos 44)
  have e : (taylor aT neg 44 cos 44 : ℝ) = tscale 44 * series cos 44 t := taylor_eq aT neg 44 cos 44 le_rfl
  -- the check
  have c1 : |(x:ℝ) - 2^80 * series cos 44 t| ≤ 5/8 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hx
    rw [Nat.cast_mul, Nat.cast_mul, cast_natAbs, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, e,
      show (x:ℝ) * tscale 44 - ((2^80 : ℤ) : ℝ) * (tscale 44 * series cos 44 t) = tscale 44 * (x - 2^80 * series cos 44 t) by
        push_cast; ring, abs_mul, abs_of_pos K0] at h
    have h' : (tscale 44 : ℝ) * |(x:ℝ) - 2^80 * series cos 44 t| ≤ tscale 44 * (5/8) := by
      rw [show ((8:ℕ):ℝ) = 8 by norm_num, show ((5:ℕ):ℝ) * tscale 44 = 8 * (tscale 44 * (5/8)) by push_cast; ring] at h
      exact le_of_mul_le_mul_left h (by norm_num)
    exact le_of_mul_le_mul_left h' K0
  -- the Taylor tail
  have ta : |t| ≤ 4 := by
    have h4 : (aT:ℝ) ≤ 4*2^330 := by exact_mod_cast hT
    have ab : |(if neg then -(aT:ℝ) else aT)| = aT := by cases neg <;> simp
    show |(if neg then -(aT:ℝ) else aT)/2^330| ≤ 4
    rw [abs_div, ab, abs_of_pos (by positivity : (0:ℝ) < 2^330), div_le_iff₀ (by positivity)]
    linarith
  have c2 : |trig cos t - series cos 44 t| ≤ 1/2^90 := by
    have b := trig_near cos (x := t) (n := 44) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
    refine b.trans ?_
    calc |t|^44/((Nat.factorial 44 : ℕ) : ℝ)*2 ≤ 4^44/((Nat.factorial 44 : ℕ) : ℝ)*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  -- the turns
  have c3 : |trig cos ((A:ℝ)/2^330) - trig cos t| ≤ 1/2^110 := by
    have pe := pi_near
    have m : trig cos ((A:ℝ)/2^330) = trig cos ((A:ℝ)/2^330 - N*(2*π)) := by
      unfold trig; cases cos <;> simp [Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]
    rw [m]
    have d : |((A:ℝ)/2^330 - N*(2*π)) - t| ≤ 1/2^110 := by
      rw [show t = A/2^330 - N*(2*(piT:ℝ)) from ht,
        show (A:ℝ)/2^330 - N*(2*π) - (A/2^330 - N*(2*(piT:ℝ))) = 2*N*((piT:ℝ) - π) by ring,
        abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
      have n2 : (N:ℝ) ≤ 2^200 := by exact_mod_cast hN.le
      calc 2*(N:ℝ)*|π - piT| ≤ 2*2^200*(1/2^320) := by gcongr
        _ = 1/2^119 := by rw [show (2:ℝ)^320 = 2^200*2^120 by rw [← pow_add], show (2:ℝ)^120 = 2*2^119 by rw [← pow_succ']]; field_simp
        _ ≤ _ := by gcongr <;> norm_num
    unfold trig
    cases cos
    · exact (Real.abs_sin_sub_sin_le _ _).trans d
    · exact (Real.abs_cos_sub_cos_le _ _).trans d
  have s1 := abs_sub_le (x:ℝ) (2^80 * series cos 44 t) (2^80 * trig cos ((A:ℝ)/2^330))
  have s2 : |series cos 44 t - trig cos ((A:ℝ)/2^330)| ≤ 1/2^90 + 1/2^110 := by
    rw [abs_sub_comm]; linarith [abs_sub_le (trig cos ((A:ℝ)/2^330)) (trig cos t) (series cos 44 t)]
  have s3 : |2^80 * series cos 44 t - 2^80 * trig cos ((A:ℝ)/2^330)| = 2^80 * |series cos 44 t - trig cos ((A:ℝ)/2^330)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
  rw [s3] at s1
  have s4 : (2:ℝ)^80 * |series cos 44 t - trig cos ((A:ℝ)/2^330)| ≤ 2^80 * (1/2^90 + 1/2^110) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s5 : (2:ℝ)^80 * (1/2^90 + 1/2^110) ≤ 1/8 := by norm_num
  linarith

/-- The angle left after `N` turns. -/
theorem turn_eq {A N P : ℕ} {neg : Bool} (hP : P = pi330) (hneg : Nat.blt A (2*N*P) = neg) :
    (if neg then -((cond neg (2*N*P - A) (A - 2*N*P) : ℕ) : ℝ) else ((cond neg (2*N*P - A) (A - 2*N*P) : ℕ) : ℝ))/2^330 =
      A/2^330 - N*(2*(piT:ℝ)) := by
  have e : (piT : ℝ) = P/2^330 := by unfold piT; rw [hP]; push_cast; rfl
  rw [e]
  cases neg
  · have : 2*N*P ≤ A := by
      by_contra c
      have t : Nat.blt A (2*N*P) = true := by rw [Nat.blt_eq]; omega
      rw [t] at hneg; exact Bool.noConfusion hneg
    simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub this]
    push_cast; ring
  · have : A < 2*N*P := by rw [Nat.blt_eq] at hneg; exact hneg
    simp only [Bool.cond_true, ↓reduceIte, Nat.cast_sub this.le]
    push_cast; ring

theorem close_of_parts {c s : ℤ} {a : ℝ} (h1 : |(c:ℝ) - 2^80 * Real.cos a| ≤ 3/4)
    (h2 : |(s:ℝ) - 2^80 * Real.sin a| ≤ 3/4) : Close (c, s) a (3/2) := by
  unfold Close
  refine (norm_le_parts _).trans ?_
  have r : (cx (c, s) - U a).re = c - 2^80 * Real.cos a := by rw [Complex.sub_re, U_re]; rfl
  have i : (cx (c, s) - U a).im = s - 2^80 * Real.sin a := by rw [Complex.sub_im, U_im]; rfl
  rw [r, i]; linarith

/-- **A checked constant is a lane of the sweep.** -/
theorem cis_close {A N : ℕ} {c s : ℤ} (h : cisOk A N c s = true) : Close (c, s) ((A:ℝ)/2^330) (3/2) := by
  unfold cisOk at h
  generalize hP : pi330 = P at h
  generalize hneg : Nat.blt A (2*N*P) = neg at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hN, hT⟩, hc⟩, hs⟩ := h
  rw [Nat.blt_eq] at hN
  rw [Nat.ble_eq] at hT hc hs
  have ht := turn_eq hP.symm hneg
  have p1 := part_near true hN hT ht hc
  have p2 := part_near false hN hT ht hs
  exact close_of_parts p1 p2

end AsIfReal.Trig
