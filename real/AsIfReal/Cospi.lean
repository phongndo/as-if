import AsIfReal.Sinpi
import AsIf.MathCore.CospiMain

/-!
**The C function `as_if_cospif_cr` rounds `cos (π*x)` correctly for every binary32 input.**
-/

namespace AsIfReal
open AsIf AsIf.Sincos AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- A value between the two midpoints next to `y` rounds to `y`. -/
theorem nearest_of_cuts {v : ℝ} {y : BitVec 32} (pos : 0 < y.toNat) (top : y.toNat ≤ 0x7f800000)
    (lo : cut (y.toNat-1) < v) (hi : v < cut y.toNat) : Nearest v y := by
  refine ⟨top, fun i _ => ?_⟩
  have mono {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
    unfold cut
    have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
    gcongr
  constructor
  · intro lt
    exact .inl ((mono (by omega)).trans_lt lo)
  · intro side
    by_contra ge
    have := hi.trans_le (mono (not_lt.mp ge))
    rcases side with s | s
    · linarith
    · linarith [s.1]

theorem nearest_exact_one : Nearest (1:ℝ) (0x3f800000#32) := by
  refine nearest_exact (by decide) ?_
  have : value F.n (0x3f800000#32 : BitVec 32).toNat = 2^149 := by decide +kernel
  rw [this]; norm_num

theorem cos_quadrant (n : ℕ) (t : ℝ) : Real.cos (π*((n:ℝ)/2+t)) =
    (if n%4 = 1 ∨ n%4 = 2 then -1 else 1)*
      (if n%2 = 1 then Real.sin (π*t) else Real.cos (π*t)) := by
  have e : π*((n:ℝ)/2+t) = π*t + ((n%4 : ℕ):ℝ)*(π/2) + ((n/4 : ℕ):ℝ)*(2*π) := by
    have : (n:ℝ) = 4*((n/4 : ℕ):ℝ) + ((n%4 : ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod n 4).symm
    rw [this]; ring
  rw [e, Real.cos_add_nat_mul_two_pi, show n%2 = n%4%2 by omega]
  have h : n%4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n%4 = r at *
  interval_cases r
  · simp
  · simp [Real.cos_add_pi_div_two]
  · rw [show π*t + ((2:ℕ):ℝ)*(π/2) = π*t + π by push_cast; ring, Real.cos_add_pi]; simp
  · rw [show π*t + ((3:ℕ):ℝ)*(π/2) = π*t + π/2 + π by push_cast; ring, Real.cos_add_pi,
      Real.cos_add_pi_div_two]; simp

theorem cos_mag (x : BitVec 32) : Real.cos (π*real x) = Real.cos (π*real (mag x)) := by
  rw [real_sign]
  split
  · rw [mul_neg, Real.cos_neg]
  · rfl

/-- What a correct `cospif` returns: the rounded cosine, and +0 where the cosine is 0. -/
def CospiCorrect (x y : BitVec 32) : Prop :=
  (Real.cos (π*real x) = 0 ∧ y = 0#32) ∨ Rounds (Real.cos (π*real x)) y

theorem cospi_main_correct {x : BitVec 32} (fx : finite x) (lo : 2^135 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) : CospiCorrect x (as_if_cospif_cr x) := by
  obtain ⟨n, H, out⟩ := cospi_main fx lo hi
  have rest := H.rest
  have small := H.small
  unfold CospiOutcome at out
  clear H
  generalize restOf (mag x) = t at *
  have a : real (mag x) = (n:ℝ)/2 + real t := by
    unfold real
    have : (val (mag x) : ℝ) = val t + n*2^148 := by exact_mod_cast (by omega : val (mag x) = val t + n*2^148)
    rw [this, show (2:ℝ)^149 = 2*2^148 by norm_num]
    field_simp
    ring
  have s := cos_quadrant n (real t)
  rw [← a, ← cos_mag] at s
  rcases out with ⟨t0, e⟩ | ⟨t0, g, m, y, R, y31, e⟩
  · have r0 : real t = 0 := by unfold real; rw [t0]; simp
    rw [r0, mul_zero, Real.sin_zero, Real.cos_zero] at s
    by_cases h : n%2 = 1
    · left
      rw [ite_eq_left h] at e s
      exact ⟨by rw [s, mul_zero], e⟩
    · right
      rw [ite_eq_right h] at e s
      rw [e, s]
      convert rounds_flip one_pos nearest_exact_one (decide (2 ≤ n%4)) using 1
      by_cases h2 : 2 ≤ n%4
      · simp [show n%4 = 2 by omega]
      · simp [h2, show ¬(n%4 = 1 ∨ n%4 = 2) by omega]
  · right
    rw [e, s]
    have near := nearest_rounded R
    have t0' : real t ≠ 0 := by
      unfold real
      have : (val t : ℝ) ≠ 0 := by exact_mod_cast t0
      positivity
    have quarter : |real t| ≤ 1/4 := by
      unfold real
      rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, abs_of_pos (by positivity),
        div_le_iff₀ (by positivity)]
      have : (((val t).natAbs : ℤ) : ℝ) ≤ 2^147 := by exact_mod_cast small
      refine this.trans ?_
      norm_num
    have pos := trig_pos (decide (n%2 = 0)) (abs_pos.mpr t0') quarter
    convert rounds_flip pos near (cosineSign n t) using 1
    have sg : decide (val t < 0) = decide (real t < 0) := by
      have : (real t < 0) ↔ (val t < 0) := by
        unfold real
        rw [div_lt_iff₀ (by positivity), zero_mul]
        exact_mod_cast Iff.rfl
      simp only [this]
    unfold cosineSign trig
    rw [sg]
    by_cases even : n%2 = 0
    · have c : Real.cos (π*|real t|) = Real.cos (π*real t) := by
        rcases abs_choice (real t) with h | h <;> rw [h]
        rw [mul_neg, Real.cos_neg]
      simp only [even, show ¬(0 = 1) by omega, decide_true, ↓reduceIte, c, decide_false,
        Bool.false_and, Bool.xor_false]
      by_cases h2 : n%4 = 1 ∨ n%4 = 2 <;> simp [h2]
    · have odd : n%2 = 1 := by omega
      by_cases neg : real t < 0
      · have c : Real.sin (π*|real t|) = -Real.sin (π*real t) := by
          rw [abs_of_neg neg, mul_neg, Real.sin_neg]
        simp only [odd, show ¬(1 = 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, c,
          decide_true, neg, Bool.and_self]
        by_cases h2 : n%4 = 1 ∨ n%4 = 2 <;> simp [h2]
      · have c : Real.sin (π*|real t|) = Real.sin (π*real t) := by
          rw [abs_of_nonneg (not_lt.mp neg)]
        simp only [odd, show ¬(1 = 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, c,
          decide_true, neg, Bool.and_false, Bool.xor_false]
        by_cases h2 : n%4 = 1 ∨ n%4 = 2 <;> simp [h2]

/-- Below `2^-14` the cosine is above `1 - 2^-25`. -/
theorem cospi_tiny_correct {x : BitVec 32} (h : x.toNat % 2^31 < 0x38800000) :
    Rounds (Real.cos (π*real x)) (as_if_cospif_cr x) := by
  rw [cospi_tiny h]
  have small : |real x| ≤ 1/2^14 := by
    unfold real
    rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, abs_of_pos (by positivity),
      div_le_iff₀ (by positivity)]
    have v : (val x).natAbs ≤ 2^135 := by
      rw [(val_code x).1, show 2^135 = value F.n 0x38800000 by decide +kernel]
      exact value_le.mpr h.le
    have : (((val x).natAbs : ℤ) : ℝ) ≤ 2^135 := by exact_mod_cast v
    refine this.trans ?_
    norm_num
  have sq : (π*real x)^2 ≤ 10/2^28 := by
    rw [← sq_abs, abs_mul, abs_of_pos pi_pos, mul_pow]
    calc π^2*|real x|^2 ≤ 3.15^2*(1/2^14)^2 := by gcongr; exact pi_lt_d2.le
      _ ≤ _ := by norm_num
  have low := Real.one_sub_sq_div_two_le_cos (x := π*real x)
  have high := Real.cos_le_one (π*real x)
  left
  have m1 : mid 0x3f7fffff = 2^150 - 2^125 := by decide +kernel
  have m2 : mid 0x3f800000 = 2^150 + 2^126 := by decide +kernel
  refine ⟨by nlinarith, nearest_of_cuts (by decide) (by decide) ?_ ?_⟩
  · rw [show (0x3f800000#32 : BitVec 32).toNat - 1 = 0x3f7fffff from rfl]
    have : cut 0x3f7fffff = 1 - 1/2^25 := by
      unfold cut; rw [m1, Nat.cast_sub (by norm_num)]; push_cast; norm_num
    rw [this]
    have n : (10:ℝ)/2^28/2 < 1/2^25 := by norm_num
    linarith
  · rw [show (0x3f800000#32 : BitVec 32).toNat = 0x3f800000 from rfl]
    have : cut 0x3f800000 = 1 + 1/2^24 := by
      unfold cut; rw [m2]; push_cast; norm_num
    rw [this]
    have n : (0:ℝ) < 1/2^24 := by positivity
    linarith

theorem cospi_large_correct {x : BitVec 32} (fx : finite x) (h : 2^172 ≤ (val x).natAbs) :
    Rounds (Real.cos (π*real x)) (as_if_cospif_cr x) := by
  obtain ⟨k, v, e⟩ := cospi_large fx h
  have r : real (mag x) = k := by
    unfold real
    rw [mag_val, Int.cast_natCast, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [cos_mag, r, mul_comm, Real.cos_nat_mul_pi, e]
  convert rounds_flip one_pos nearest_exact_one (decide (k%2 = 1)) using 1
  by_cases o : k%2 = 1
  · rw [(Nat.odd_iff.mpr o).neg_one_pow]; simp [o]
  · rw [(Nat.even_iff.mpr (by omega)).neg_one_pow]; simp [o]

/-- **`cospif` is correctly rounded** for every finite input. -/
theorem cospif_correct {x : BitVec 32} (fx : finite x) : CospiCorrect x (as_if_cospif_cr x) := by
  by_cases lo : (val x).natAbs < 2^135
  · exact .inr (cospi_tiny_correct (code_lt (by
      rw [show value F.n 0x38800000 = 2^135 by decide +kernel]; exact lo)))
  by_cases hi : (val x).natAbs < 2^172
  · exact cospi_main_correct fx (by omega) hi
  · exact .inr (cospi_large_correct fx (by omega))

/-- Infinities are domain errors: the result is the default NaN. -/
theorem cospif_infinity : as_if_cospif_cr 0x7f800000#32 = 0x7fc00000#32 ∧
    as_if_cospif_cr 0xff800000#32 = 0x7fc00000#32 := by decide +kernel

/-- A NaN gives the default NaN. -/
theorem cospif_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) :
    as_if_cospif_cr x = 0x7fc00000#32 := (cospi_nan h.le).trans (sub_nan h)

end AsIfReal
