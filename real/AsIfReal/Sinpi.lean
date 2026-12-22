import AsIfReal.Pi
import AsIf.MathCore.SinpiMain
import Mathlib.Tactic.IntervalCases

/-!
**The C function `as_if_sinpif_cr` rounds `sin (π*x)` correctly for every binary32 input.**
-/

namespace AsIfReal
open AsIf AsIf.Sincos AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-! Rounding with a sign. -/

theorem rounds_flip {w : ℝ} {y : BitVec 32} (pos : 0 < w) (h : Nearest w y) (b : Bool) :
    Rounds (if b then -w else w) (y ^^^ signWord b) := by
  have y31 : y.toNat < 2^31 := by have := h.1; omega
  have t := flip_toNat y b
  rw [decide_eq_false (show ¬2^31 ≤ y.toNat by omega), Bool.false_xor, Nat.mod_eq_of_lt y31] at t
  cases b with
  | false =>
    left
    rw [show signWord false = 0#32 from rfl, BitVec.xor_zero]
    exact ⟨pos, h⟩
  | true =>
    right
    rw [ite_eq_left rfl] at t ⊢
    refine ⟨by linarith, by omega, ?_⟩
    have e : (y ^^^ signWord true) &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq
      rw [mag_eq, t]; omega
    rw [e, neg_neg]
    exact h

theorem nearest_around {P : ℤ} {δ K : ℕ} {y : BitVec 32} (h : Around P δ K y) {v : ℝ}
    (near : |v*2^K*2^200 - P| ≤ (δ:ℝ)) : Nearest v y := by
  obtain ⟨⟨top, a⟩, ⟨-, b⟩⟩ := h
  have near := abs_le.mp near
  refine ⟨top, fun i hi => ?_⟩
  have pos : (0:ℝ) < 2^K*2^200 := by positivity
  have c : cut i*(2^K*2^200) = (mid i : ℝ)*2^(K+50) := by
    unfold cut
    rw [pow_add, show (2:ℝ)^200 = 2^150*2^50 by norm_num]
    field_simp
  have a := a i hi
  have b := b i hi
  have cast {X E : ℕ} {Q : ℤ} (h : (X:ℤ) + (E:ℤ) < Q) : (X:ℝ) + E < Q := by exact_mod_cast h
  have cast' {X E : ℕ} {Q : ℤ} (h : Q + (E:ℤ) < X) : (Q:ℝ) + E < X := by exact_mod_cast h
  have e1 : ((mid i*2^(K+50+8*0) : ℕ) : ℝ) = (mid i : ℝ)*2^(K+50) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2^(120+8*0+0) : ℕ) : ℝ) = 2^120 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e3 (Q : ℤ) : ((Q*((2^0 : ℕ) : ℤ) : ℤ) : ℝ) = Q := by simp
  constructor
  · intro lt
    left
    have a := cast (a.resolve_right (fun h => by omega)).2
    rw [e1, e2, e3, Int.cast_sub, Int.cast_natCast] at a
    have : cut i*(2^K*2^200) < v*(2^K*2^200) := by
      rw [c]
      have : (0:ℝ) < 2^120 := by positivity
      linarith [near.1]
    exact lt_of_mul_lt_mul_right this pos.le
  · intro side
    by_contra ge
    have b := cast' (b.resolve_left (fun h => ge h.1)).2
    rw [e1, e2, e3, Int.cast_add, Int.cast_natCast] at b
    have : v*(2^K*2^200) < cut i*(2^K*2^200) := by
      rw [c]
      have : (0:ℝ) < 2^120 := by positivity
      linarith [near.2]
    have := lt_of_mul_lt_mul_right this pos.le
    rcases side with s | s
    · linarith
    · linarith [s.1]

/-- The sweeps select the rounded sine or cosine. -/
theorem nearest_rounded {cos : Bool} {t y : BitVec 32} {g m : ℕ} (h : Rounded cos t y g m) :
    Nearest (trig cos (π*|real t|)) y := by
  have two : (2:ℝ)^149 = 2^(149-g)*2^g := by
    rw [← pow_add, Nat.sub_add_cancel (by have := h.g48; omega)]
  have e : |real t| = (m:ℝ)/2^g := by
    unfold real
    rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, h.value, abs_of_pos (by positivity), two]
    push_cast
    field_simp
  rw [e]
  have n := line_near cos h.quarter
  refine nearest_of_right h.right ?_
  rw [pow_zero, mul_one, mul_one, mul_one, show 8*(3*g) = 24*g by ring]
  exact n.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem trig_pos (cos : Bool) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/4) : 0 < trig cos (π*t) := by
  have p := pi_pos
  have : π*t ≤ π*(1/4) := by gcongr
  cases cos with
  | false => exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  | true => exact Real.cos_pos_of_mem_Ioo ⟨by have : 0 < π*t := by positivity
                                              linarith, by linarith⟩

/-! The quadrants. -/

theorem sin_quadrant (n : ℕ) (t : ℝ) : Real.sin (π*((n:ℝ)/2+t)) =
    (if 2 ≤ n%4 then -1 else 1)*(if n%2 = 1 then Real.cos (π*t) else Real.sin (π*t)) := by
  have e : π*((n:ℝ)/2+t) = π*t + ((n%4 : ℕ):ℝ)*(π/2) + ((n/4 : ℕ):ℝ)*(2*π) := by
    have : (n:ℝ) = 4*((n/4 : ℕ):ℝ) + ((n%4 : ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod n 4).symm
    rw [this]; ring
  rw [e, Real.sin_add_nat_mul_two_pi, show n%2 = n%4%2 by omega]
  have h : n%4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n%4 = r at *
  interval_cases r
  · simp
  · simp [Real.sin_add_pi_div_two]
  · rw [show π*t + ((2:ℕ):ℝ)*(π/2) = π*t + π by push_cast; ring, Real.sin_add_pi]; simp
  · rw [show π*t + ((3:ℕ):ℝ)*(π/2) = π*t + π/2 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_add_pi_div_two]; simp

/-- `x` is `|x|` with its sign. -/
theorem real_sign (x : BitVec 32) : real x = if neg? x then -real (mag x) else real (mag x) := by
  unfold real neg?
  rw [mag_val]
  have c := val_code x
  by_cases h : 2^31 ≤ x.toNat
  · have : (((val x).natAbs : ℤ) : ℝ) = -(val x : ℝ) := by
      exact_mod_cast (by have := c.2.2 h; omega : ((val x).natAbs : ℤ) = -val x)
    simp only [h, decide_true, ↓reduceIte, this]; ring
  · have : (((val x).natAbs : ℤ) : ℝ) = (val x : ℝ) := by
      exact_mod_cast (by have := c.2.1 (by omega); omega : ((val x).natAbs : ℤ) = val x)
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, this]

theorem sin_sign (x : BitVec 32) : Real.sin (π*real x) =
    if neg? x then -Real.sin (π*real (mag x)) else Real.sin (π*real (mag x)) := by
  rw [real_sign]
  split
  · rw [mul_neg, Real.sin_neg]
  · rfl

/-- What a correct `sinpif` returns: the rounded sine, and at an integer a zero with the sign of
the input. -/
def SinpiCorrect (x y : BitVec 32) : Prop :=
  (Real.sin (π*real x) = 0 ∧ y = x &&& 0x80000000#32) ∨ Rounds (Real.sin (π*real x)) y

theorem correct_of_mag {x y : BitVec 32} (pos : 0 < Real.sin (π*real (mag x)))
    (h : Nearest (Real.sin (π*real (mag x))) y) : SinpiCorrect x (y ^^^ signWord (neg? x)) := by
  right
  rw [sin_sign]
  exact rounds_flip pos h _

/-! The branches. -/

theorem sinpi_main_correct {x : BitVec 32} (fx : finite x) (lo : 2^124 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) : SinpiCorrect x (as_if_sinpif_cr x) := by
  obtain ⟨n, H, out⟩ := sinpi_main fx lo hi
  have rest := H.rest
  have small := H.small
  unfold SinpiOutcome at out
  clear H
  generalize restOf (mag x) = t at *
  have a : real (mag x) = (n:ℝ)/2 + real t := by
    unfold real
    have : (val (mag x) : ℝ) = val t + n*2^148 := by exact_mod_cast (by omega : val (mag x) = val t + n*2^148)
    rw [this, show (2:ℝ)^149 = 2*2^148 by norm_num]
    field_simp
    ring
  have q := sin_quadrant n (real t)
  rw [← a] at q
  have s := sin_sign x
  rw [q] at s
  rcases out with ⟨t0, e⟩ | ⟨t0, g, m, y, R, y31, e⟩
  · have r0 : real t = 0 := by unfold real; rw [t0]; simp
    rw [r0, mul_zero, Real.sin_zero, Real.cos_zero] at s
    by_cases h : n%2 = 0
    · left
      rw [ite_eq_left h] at e
      refine ⟨?_, by rw [e, sign_word]⟩
      rw [s]; simp [h]
    · right
      rw [ite_eq_right h] at e
      rw [e, s]
      have one : Nearest (1:ℝ) (0x3f800000#32) := by
        refine nearest_exact (by decide) ?_
        have : value F.n (0x3f800000#32 : BitVec 32).toNat = 2^149 := by decide +kernel
        rw [this]; norm_num
      convert rounds_flip one_pos one (xor (neg? x) (decide (2 ≤ n%4))) using 1
      simp only [show n%2 = 1 by omega, ↓reduceIte, mul_one]
      cases neg? x <;> by_cases h2 : 2 ≤ n%4 <;> simp [h2]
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
    have pos := trig_pos (decide (n%2 = 1)) (abs_pos.mpr t0') quarter
    convert rounds_flip pos near (xor (neg? x) (quadrantSign n t)) using 1
    have sg : decide (val t < 0) = decide (real t < 0) := by
      have : (real t < 0) ↔ (val t < 0) := by
        unfold real
        rw [div_lt_iff₀ (by positivity), zero_mul]
        exact_mod_cast Iff.rfl
      simp only [this]
    unfold quadrantSign trig
    rw [sg]
    by_cases odd : n%2 = 1
    · have c : Real.cos (π*|real t|) = Real.cos (π*real t) := by
        rcases abs_choice (real t) with h | h <;> rw [h]
        rw [mul_neg, Real.cos_neg]
      simp only [odd, decide_true, ↓reduceIte, c, show ¬(1 = 0) by omega, decide_false,
        Bool.false_and, Bool.xor_false]
      cases neg? x <;> by_cases h2 : 2 ≤ n%4 <;> simp [h2]
    · have ev : n%2 = 0 := by omega
      by_cases neg : real t < 0
      · have c : Real.sin (π*|real t|) = -Real.sin (π*real t) := by
          rw [abs_of_neg neg, mul_neg, Real.sin_neg]
        simp only [ev, show ¬(0 = 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, c,
          decide_true, neg, Bool.and_self]
        cases neg? x <;> by_cases h2 : 2 ≤ n%4 <;> simp [h2]
      · have c : Real.sin (π*|real t|) = Real.sin (π*real t) := by
          rw [abs_of_nonneg (not_lt.mp neg)]
        simp only [ev, show ¬(0 = 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, c,
          decide_true, neg, Bool.and_false, Bool.xor_false]
        cases neg? x <;> by_cases h2 : 2 ≤ n%4 <;> simp [h2]

theorem integer_large {x : BitVec 32} (fx : finite x) (h : 2^172 ≤ (val x).natAbs) :
    ∃ k : ℤ, real x = k := by
  obtain ⟨m, s, e, hm, norm, -⟩ := mantissa fx
  have s149 : 149 ≤ s := by
    by_contra lt
    have a : m*2^s < 2^24*2^s := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    have b : 2^24*2^s ≤ 2^172 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have d : (2^149 : ℤ) ∣ val x := by
    rw [← Int.dvd_natAbs, e]
    exact_mod_cast Dvd.dvd.mul_left (pow_dvd_pow 2 s149) m
  obtain ⟨k, hk⟩ := d
  refine ⟨k, ?_⟩
  unfold real
  rw [hk, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  field_simp

/-- `π*x` and its sine and tangent for tiny `x`. -/
theorem tiny_near {M K : ℕ} (m24 : M < 2^24) (k26 : 26 ≤ K) {v : ℝ}
    (h : |v - π*((M:ℝ)/2^(23+K))| ≤ (π*((M:ℝ)/2^(23+K)))^3/3*(1+1/2^10)) :
    |v*2^K*2^200 - (pi100*M*2^77 : ℤ)| ≤ (roomOf M : ℝ) := by
  set θ := π*((M:ℝ)/2^(23+K)) with hθ
  have pp := pi_pos
  have p2 : π ≤ 3.1416 := pi_lt_d4.le
  have scale : θ*2^K*2^200 = π*M*2^177 := by
    rw [hθ, pow_add, show (2:ℝ)^200 = 2^23*2^177 by norm_num]; field_simp
  have th0 : 0 ≤ θ := by rw [hθ]; positivity
  have M24 : (M:ℝ) ≤ 2^24 := by exact_mod_cast m24.le
  -- The error of `π`.
  have first : |π*M*2^177 - (pi100*M*2^77 : ℤ)| ≤ 2^101 := by
    have q : ((pi100*M*2^77 : ℤ) : ℝ) = (piQ:ℝ)*M*2^177 := by
      unfold piQ
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, show (2:ℝ)^177 = 2^100*2^77 by norm_num]
      field_simp
    rw [q, show π*M*2^177 - (piQ:ℝ)*M*2^177 = (π-piQ)*(M*2^177) by ring, abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ M*2^177 by positivity)]
    calc |π-(piQ:ℝ)| * (M*2^177) ≤ 1/2^100*(2^24*2^177) := by gcongr; exact pi_near
      _ ≤ _ := by norm_num
  -- The cubic term.
  have bound {B : ℝ} (hB : (M:ℝ) ≤ B) (b0 : 0 ≤ B) {R : ℝ}
      (num : (3.1416*(B/2^49))^2/3*(1+1/2^10)*(3.1416*B*2^177) + 2^101 ≤ R) :
      |v*2^K*2^200 - (pi100*M*2^77 : ℤ)| ≤ R := by
    have t1 : θ ≤ 3.1416*(B/2^49) := by
      rw [hθ]
      have : (2:ℝ)^49 ≤ 2^(23+K) := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    have second : |(v-θ)*2^K*2^200| ≤ (3.1416*(B/2^49))^2/3*(1+1/2^10)*(3.1416*B*2^177) := by
      rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^K by positivity),
        abs_of_pos (show (0:ℝ) < 2^200 by positivity)]
      calc |v-θ| * 2^K*2^200 ≤ θ^3/3*(1+1/2^10)*2^K*2^200 := by gcongr
        _ = θ^2/3*(1+1/2^10)*(θ*2^K*2^200) := by ring
        _ = θ^2/3*(1+1/2^10)*(π*M*2^177) := by rw [scale]
        _ ≤ _ := by gcongr
    have := abs_add_le ((v-θ)*2^K*2^200) (π*M*2^177 - (pi100*M*2^77 : ℤ))
    rw [show (v-θ)*2^K*2^200 + (π*M*2^177 - ((pi100*M*2^77 : ℤ):ℝ)) =
      v*2^K*2^200 - ((pi100*M*2^77 : ℤ):ℝ) by rw [← scale]; ring] at this
    exact this.trans ((add_le_add second first).trans num)
  by_cases lt : M < cross
  · have : (M:ℝ) ≤ 10680708 := by exact_mod_cast (show M ≤ 10680708 by unfold cross at lt; omega)
    have e : (roomOf M : ℝ) = 2^154 := by
      rw [roomOf, ite_eq_left lt, Nat.cast_pow, Nat.cast_ofNat]
    rw [e]
    exact bound this (by norm_num) (by norm_num)
  · have e : (roomOf M : ℝ) = 2^155 := by
      rw [roomOf, ite_eq_right lt, Nat.cast_pow, Nat.cast_ofNat]
    rw [e]
    exact bound M24 (by norm_num) (by norm_num)

theorem sinpi_tiny_correct {x : BitVec 32} (pos : 0 < x.toNat % 2^31)
    (lt : x.toNat % 2^31 < 0x33000000) : SinpiCorrect x (as_if_sinpif_cr x) := by
  have m := mag_toNat x
  obtain ⟨M, K, m23, m24, k26, k149, v, A⟩ := tiny_right (ax := mag x) (by omega) (by omega)
  have y31 : (tinyOf (mag x)).toNat < 2^31 := by have := A.1.1; omega
  rw [sinpi_tiny pos lt y31]
  have r : real (mag x) = (M:ℝ)/2^(23+K) := by
    unfold real
    have e : val (mag x) = value F.n (mag x).toNat := by
      rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    have v' : (value F.n (mag x).toNat : ℝ)*2^K = M*2^126 := by exact_mod_cast v
    rw [e, Int.cast_natCast, div_eq_div_iff (by positivity) (by positivity), pow_add,
      show (2:ℝ)^149 = 2^126*2^23 by norm_num]
    linear_combination (2:ℝ)^23*v'
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have pp := pi_pos
  have th0 : 0 < π*((M:ℝ)/2^(23+K)) := by positivity
  have th1 : π*((M:ℝ)/2^(23+K)) ≤ 1 := by
    have a : (M:ℝ) ≤ 2^24 := by exact_mod_cast m24.le
    have b : (2:ℝ)^49 ≤ 2^(23+K) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc π*((M:ℝ)/2^(23+K)) ≤ 4*(2^24/2^49) := by gcongr; exact pi_lt_four.le
      _ ≤ 1 := by norm_num
  refine correct_of_mag ?_ ?_ <;> rw [r]
  · exact Real.sin_pos_of_pos_of_lt_pi th0 (by linarith [pi_gt_three])
  · refine nearest_around A (tiny_near m24 k26 ?_)
    generalize π*((M:ℝ)/2^(23+K)) = θ at *
    have up := Real.sin_le th0.le
    have low := Real.sin_gt_sub_cube th0
    rw [abs_le]
    have c : 0 < θ^3 := by positivity
    constructor <;> nlinarith

/-- **`sinpif` is correctly rounded** for every finite input. -/
theorem sinpif_correct {x : BitVec 32} (fx : finite x) : SinpiCorrect x (as_if_sinpif_cr x) := by
  have v0 (h : x.toNat % 2^31 = 0) : val x = 0 := by
    have := (val_code x).1
    rw [h, show value F.n 0 = 0 by decide +kernel] at this
    omega
  by_cases z : x.toNat % 2^31 = 0
  · left
    refine ⟨by unfold real; rw [v0 z]; simp, ?_⟩
    rw [sinpi_zero z]
    apply BitVec.eq_of_toNat_eq
    rw [sign_eq]; omega
  by_cases lo : (val x).natAbs < 2^124
  · exact sinpi_tiny_correct (by omega) (code_lt (by
      rw [show value F.n 0x33000000 = 2^124 by decide +kernel]; exact lo))
  by_cases hi : (val x).natAbs < 2^172
  · exact sinpi_main_correct fx (by omega) hi
  · left
    obtain ⟨k, hk⟩ := integer_large fx (by omega)
    refine ⟨by rw [hk, mul_comm]; exact Real.sin_int_mul_pi k, ?_⟩
    rw [sinpi_large fx (by omega), sign_word]

/-- Infinities are domain errors: the result is the default NaN. -/
theorem sinpif_infinity : as_if_sinpif_cr 0x7f800000#32 = 0x7fc00000#32 ∧
    as_if_sinpif_cr 0xff800000#32 = 0x7fc00000#32 := by decide +kernel

/-- The C functions return `x - x` for a NaN `x`: the default NaN. -/
theorem sub_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : fsub x x = 0x7fc00000#32 := by
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x (EFT.Lane.neg x) = _
  unfold EFT.Lane.add
  rw [nan]
  generalize Fused.read F (EFT.Lane.neg x).toNat = r
  cases r <;> rfl

/-- A NaN gives the default NaN. -/
theorem sinpif_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) :
    as_if_sinpif_cr x = 0x7fc00000#32 := (sinpi_nan h.le).trans (sub_nan h)

end AsIfReal
