import AsIfReal.Sinpi
import AsIf.MathCore.TanpiMain

/-!
**The C function `as_if_tanpif_cr` rounds `tan (π*x)` correctly for every binary32 input.**
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIf.Sincos hiding Rounded
open AsIf.Tanpi (quotient tanpi_main TanpiOutcome tanpi_tiny tanpi_nan tanpi_zero tanpi_large)

set_option maxRecDepth 10000

/-- The cotangent or the tangent. -/
noncomputable def ratio (flip : Bool) (x : ℝ) : ℝ := trig flip x/trig (!flip) x

/-! ### The quotient of the polynomials -/

theorem quarter_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/4) :
    7/10 ≤ Real.cos (π*t) ∧ Real.sin (π*t) ≤ Real.cos (π*t) ∧ 2*t ≤ Real.sin (π*t) := by
  have p := pi_pos
  have a : π*t ≤ π/4 := by
    calc π*t ≤ π*(1/4) := by gcongr
      _ = π/4 := by ring
  have a0 : 0 ≤ π*t := by positivity
  have c := Real.cos_le_cos_of_nonneg_of_le_pi a0 (by linarith) a
  have s := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a
  rw [Real.cos_pi_div_four] at c
  rw [Real.sin_pi_div_four] at s
  have r : (7:ℝ)/5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have j := Real.mul_le_sin a0 (by linarith)
  rw [show 2/π*(π*t) = 2*t by field_simp] at j
  exact ⟨by linarith, by linarith, j⟩

/-- `a/b` is close to `u/v`. -/
theorem quotient_error {a b u v E : ℝ} (hv : 0 < v) (hb : 0 < b) (h : u*|b-v| + v*|a-u| ≤ E*v)
    (hu : 0 ≤ u) : |u/v - a/b| ≤ E/b := by
  have e : u/v - a/b = (u*(b-v) - v*(a-u))/(v*b) := by field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos hv hb), div_le_div_iff₀ (mul_pos hv hb) hb]
  have : |u*(b-v) - v*(a-u)| ≤ u*|b-v| + v*|a-u| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_pos hv]
  calc _ ≤ (E*v)*b := by gcongr; exact this.trans h
    _ = _ := by ring

/-- What the floor of a quotient loses. -/
theorem floor_near {N M : ℤ} (hM : 0 < M) {U p : ℕ} (hp : p ≤ U) :
    let P := N*2^(U-p)/M
    |(N:ℝ)/M*2^U - (P:ℝ)*2^p| ≤ 2^p ∧ (N:ℝ)/M*2^(U-p) ≤ P + 1 := by
  intro P
  have m : (0:ℝ) < M := by exact_mod_cast hM
  have a : (P:ℝ)*M ≤ N*2^(U-p) := by exact_mod_cast Int.ediv_mul_le (N*2^(U-p)) hM.ne'
  have b : (N:ℝ)*2^(U-p) ≤ (P+1)*M := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (N*2^(U-p)) hM).le
  have e : (N:ℝ)/M*2^(U-p) = N*2^(U-p)/M := by ring
  have a' : (P:ℝ) ≤ N/M*2^(U-p) := by rw [e, le_div_iff₀ m]; exact a
  have b' : (N:ℝ)/M*2^(U-p) ≤ P+1 := by rw [e, div_le_iff₀ m]; exact b
  refine ⟨?_, b'⟩
  have s : (2:ℝ)^U = 2^(U-p)*2^p := by rw [← pow_add, Nat.sub_add_cancel hp]
  have pp : (0:ℝ) < 2^p := by positivity
  rw [s, ← mul_assoc, ← sub_mul, abs_mul, abs_of_pos pp, abs_of_nonneg (by linarith)]
  calc _ ≤ 1*(2:ℝ)^p := by gcongr; linarith
    _ = _ := one_mul _

theorem scaled {N : ℤ} {s E : ℝ} {U : ℕ} (h : |s*2^U - N| ≤ E*2^U) : |(N:ℝ)/2^U - s| ≤ E := by
  have p : (0:ℝ) < 2^U := by positivity
  rw [show (N:ℝ)/2^U - s = -((s*2^U - N)/2^U) by field_simp; ring, abs_neg, abs_div, abs_of_pos p,
    div_le_iff₀ p]
  exact h

/-- **The quotient of the polynomials is close to the tangent and the cotangent.** -/
theorem quotient_real {flip : Bool} {g p m : ℕ} (g48 : g ≤ 48) (p100 : p ≤ 100) (pos : 0 < m)
    (quarter : 4*m ≤ 2^g) (top : quotient flip g p m ≤ 2^(200+24*g+2)) :
    |ratio flip (π*((m:ℝ)/2^g))*2^(200+24*g) - (quotient flip g p m : ℝ)*2^p| ≤
      2^(120+24*g)*2^p := by
  have pg : (0:ℝ) < 2^g := by positivity
  have t0 : 0 < (m:ℝ)/2^g := by have : (0:ℝ) < m := by exact_mod_cast pos
                                positivity
  have t1 : (m:ℝ)/2^g ≤ 1/4 := by
    rw [div_le_iff₀ pg]
    have : (4:ℝ)*m ≤ 2^g := by exact_mod_cast quarter
    linarith
  obtain ⟨c7, sc, s2⟩ := quarter_bounds t0.le t1
  have nc := line_near true quarter
  have ns := line_near false quarter
  have nr := sine_line quarter
  have up : (0:ℝ) < 2^(200+24*g) := by positivity
  -- `t` is not tiny.
  have t48 : 1/2^48 ≤ (m:ℝ)/2^g := by
    have a : (1:ℝ) ≤ m := by exact_mod_cast pos
    have b : (2:ℝ)^g ≤ 2^48 := pow_le_pow_right₀ (by norm_num) g48
    gcongr
  have e116 : (2:ℝ)^(116+24*g) = 1/2^84*2^(200+24*g) := by
    rw [show 200+24*g = 84+(116+24*g) by ring, pow_add 2 84]; field_simp
  have e117 : (m:ℝ)/2^g*2^(117+24*g) = (m:ℝ)/2^g/2^83*2^(200+24*g) := by
    rw [show 200+24*g = 83+(117+24*g) by ring, pow_add 2 83]; field_simp
  have nc := scaled (nc.trans e116.le)
  have ns := scaled (ns.trans e116.le)
  have nr := scaled (nr.trans e117.le)
  change |_ - Real.cos (π*((m:ℝ)/2^g))| ≤ _ at nc
  change |_ - Real.sin (π*((m:ℝ)/2^g))| ≤ _ at ns
  generalize hC : Poly.eval (AsIf.Sincos.line true g) m = C at *
  generalize hS : Poly.eval (AsIf.Sincos.line false g) m = S at *
  generalize hθ : (m:ℝ)/2^g = θ at *
  have hcos : trig true (π*θ) = Real.cos (π*θ) := rfl
  have hsin : trig false (π*θ) = Real.sin (π*θ) := rfl
  generalize Real.cos (π*θ) = c at *
  generalize Real.sin (π*θ) = s at *
  have a1 := abs_le.mp nc
  have a2 := abs_le.mp ns
  have a3 := abs_le.mp nr
  have tiny : (1:ℝ)/2^84 ≤ 1/2^30 := by norm_num
  have tiny2 : θ/2^83 ≤ θ := div_le_self t0.le (by norm_num)
  have Cr : (69/100:ℝ) ≤ (C:ℝ)/2^(200+24*g) := by
    have : (1:ℝ)/2^30 ≤ 1/100 := by norm_num
    linarith
  have Sr : 0 < (S:ℝ)/2^(200+24*g) := by linarith
  have Cp : 0 < C := by
    have : (0:ℝ) < C := by
      have := mul_pos (show (0:ℝ) < C/2^(200+24*g) by linarith) up
      rwa [div_mul_cancel₀ _ up.ne'] at this
    exact_mod_cast this
  have Sp : 0 < S := by
    have : (0:ℝ) < S := by
      have := mul_pos Sr up
      rwa [div_mul_cancel₀ _ up.ne'] at this
    exact_mod_cast this
  have p1 : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  -- The error of the quotient, and what the floor loses.
  suffices H : ∀ {N M : ℤ} {T : ℝ}, 0 < M → quotient flip g p m = N*2^(200+24*g-p)/M →
      |T - (N:ℝ)/M| ≤ 3/4/2^80*2^p →
      |T*2^(200+24*g) - (quotient flip g p m : ℝ)*2^p| ≤ 2^(120+24*g)*2^p by
    have c1 : (0:ℝ) < c := by linarith
    have s1 : (0:ℝ) < s := by linarith
    have same (x y : ℤ) : ((x:ℝ)/2^(200+24*g))/((y:ℝ)/2^(200+24*g)) = (x:ℝ)/y :=
      div_div_div_cancel_right₀ up.ne' _ _
    cases flip with
    | false =>
      have q : quotient false g p m = S*2^(200+24*g-p)/C := by unfold quotient; rw [hS]; congr 1
      refine H Cp q ?_
      have e := quotient_error (a := (S:ℝ)/2^(200+24*g)) (b := (C:ℝ)/2^(200+24*g)) (u := s) (v := c)
        (E := 1/2^83) c1 (by linarith) (by
          calc s*|(C:ℝ)/2^(200+24*g)-c| + c*|(S:ℝ)/2^(200+24*g)-s| ≤ c*(1/2^84) + c*(1/2^84) := by
                gcongr
            _ = 1/2^83*c := by ring) s1.le
      rw [same] at e
      unfold ratio
      rw [hsin, show (!false) = true from rfl, hcos]
      refine e.trans ?_
      calc 1/2^83/((C:ℝ)/2^(200+24*g)) ≤ 1/2^83/(69/100) := by gcongr
        _ ≤ 3/4/2^80*1 := by norm_num
        _ ≤ _ := by gcongr
    | true =>
      have q : quotient true g p m = C*2^(200+24*g-p)/S := by unfold quotient; rw [hC]; congr 1
      refine H Sp q ?_
      have c2 : c ≤ 1 := by rw [← hcos]; exact Real.cos_le_one _
      have e := quotient_error (a := (C:ℝ)/2^(200+24*g)) (b := (S:ℝ)/2^(200+24*g)) (u := c) (v := s)
        (E := 1/2^83) s1 Sr (by
          calc c*|(S:ℝ)/2^(200+24*g)-s| + s*|(C:ℝ)/2^(200+24*g)-c| ≤ 1*(θ/2^83) + s*(1/2^84) := by
                gcongr
            _ = 2*θ*(1/2^84) + s*(1/2^84) := by ring
            _ ≤ s*(1/2^84) + s*(1/2^84) := by gcongr
            _ = 1/2^83*s := by ring) c1.le
      rw [same] at e
      unfold ratio
      rw [hcos, show (!true) = false from rfl, hsin]
      refine e.trans ?_
      -- The bound of the quotient bounds the sine below.
      have f := (floor_near (N := C) Sp (show p ≤ 200+24*g by omega)).2
      rw [← q] at f
      have top' : (quotient true g p m : ℝ) ≤ 2^(200+24*g+2) := by exact_mod_cast top
      have big : (1:ℝ) ≤ 1/100*2^(200+24*g) := by
        have : (2:ℝ)^200 ≤ 2^(200+24*g) := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (100:ℝ) ≤ 2^200 := by norm_num
        linarith
      have split : (2:ℝ)^(200+24*g) = 2^(200+24*g-p)*2^p := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have r : (C:ℝ)/S ≤ 401/100*2^p := by
        have w : (0:ℝ) < 2^(200+24*g-p) := by positivity
        refine le_of_mul_le_mul_right ?_ w
        calc (C:ℝ)/S*2^(200+24*g-p) ≤ 2^(200+24*g+2) + 1/100*2^(200+24*g) := by linarith
          _ = 401/100*2^p*2^(200+24*g-p) := by rw [pow_add 2 (200+24*g) 2, split]; ring
      rw [← same, div_le_iff₀ Sr] at r
      rw [div_le_iff₀ Sr]
      generalize (S:ℝ)/2^(200+24*g) = b at *
      have : (69/100:ℝ) ≤ 401/100*(2^p*b) := by linarith
      calc (1:ℝ)/2^83 ≤ 3/4/2^80*(69/401) := by norm_num
        _ ≤ 3/4/2^80*(2^p*b) := by gcongr; linarith
        _ = _ := by ring
  intro N M T hM q e
  have f := (floor_near (N := N) hM (show p ≤ 200+24*g by omega)).1
  rw [← q] at f
  have split : T*2^(200+24*g) - (quotient flip g p m : ℝ)*2^p =
      (T - (N:ℝ)/M)*2^(200+24*g) + ((N:ℝ)/M*2^(200+24*g) - (quotient flip g p m : ℝ)*2^p) := by ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos up]
  have e120 : (2:ℝ)^(200+24*g) = 2^80*2^(120+24*g) := by rw [← pow_add]; congr 1; ring
  calc _ ≤ 3/4/2^80*(2:ℝ)^p*2^(200+24*g) + 2^p := by gcongr
    _ = (3/4*2^(120+24*g) + 1)*2^p := by rw [e120]; field_simp
    _ ≤ _ := by
      have : (2:ℝ)^120 ≤ 2^(120+24*g) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (4:ℝ) ≤ 2^120 := by norm_num
      gcongr
      linarith

/-- The sweeps select the rounded tangent or cotangent. -/
theorem nearest_ratio {flip : Bool} {t y : BitVec 32} {g m p : ℕ}
    (h : AsIf.Tanpi.Rounded flip t y g m p) : Nearest (ratio flip (π*|real t|)) y := by
  have two : (2:ℝ)^149 = 2^(149-g)*2^g := by
    rw [← pow_add, Nat.sub_add_cancel (by have := h.g48; omega)]
  have e : |real t| = (m:ℝ)/2^g := by
    unfold real
    rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, h.value, abs_of_pos (by positivity), two]
    push_cast
    field_simp
  rw [e]
  refine nearest_of_right h.right ?_
  rw [pow_zero, mul_one, show 8*(3*g) = 24*g by ring]
  exact quotient_real h.g48 h.p100 h.pos h.quarter h.top

theorem ratio_pos (flip : Bool) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/4) : 0 < ratio flip (π*t) :=
  div_pos (trig_pos flip h0 h1) (trig_pos _ h0 h1)

/-! ### The quadrants -/

theorem quadrant_angle (n : ℕ) (t : ℝ) :
    π*((n:ℝ)/2+t) = π*t + ((n%2 : ℕ):ℝ)*(π/2) + ((n/2 : ℕ):ℝ)*π := by
  have : (n:ℝ) = 2*((n/2 : ℕ):ℝ) + ((n%2 : ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod n 2).symm
  rw [this]; ring

theorem tan_quadrant (n : ℕ) (t : ℝ) : Real.tan (π*((n:ℝ)/2+t)) =
    if n%2 = 1 then -(Real.cos (π*t)/Real.sin (π*t)) else Real.sin (π*t)/Real.cos (π*t) := by
  rw [quadrant_angle, Real.tan_add_nat_mul_pi, Real.tan_eq_sin_div_cos]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h]
  · simp [h, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, div_neg]

theorem tan_sign (x : BitVec 32) : Real.tan (π*real x) =
    if neg? x then -Real.tan (π*real (mag x)) else Real.tan (π*real (mag x)) := by
  rw [real_sign]
  split
  · rw [mul_neg, Real.tan_neg]
  · rfl

/-- What a correct `tanpif` returns, with the zeros and poles of IEEE 754-2019. At an integer `k`
it is a zero whose sign is the sign of the input, changed if `k` is odd. At `k + 1/2` it is `+∞` if
`k` is even and `-∞` if `k` is odd. Everywhere else it is the rounded tangent. -/
def TanpiCorrect (x y : BitVec 32) : Prop :=
  (∃ k : ℤ, real x = k ∧ y = (x &&& 0x80000000#32) ^^^ (if k%2 = 1 then 0x80000000#32 else 0#32)) ∨
  (∃ k : ℤ, real x = k + 1/2 ∧ y = if k%2 = 0 then 0x7f800000#32 else 0xff800000#32) ∨
  (Real.cos (π*real x) ≠ 0 ∧ Rounds (Real.tan (π*real x)) y)

/-- `Rounds` excludes the poles, where Mathlib's tangent is 0. -/
theorem off_pole {v : ℝ} {y : BitVec 32} (h : Rounds (Real.tan v) y) : Real.cos v ≠ 0 := by
  intro z
  have : Real.tan v = 0 := by rw [Real.tan_eq_sin_div_cos, z, div_zero]
  rw [this] at h
  rcases h with h | h <;> exact absurd h.1 (lt_irrefl _)

theorem correct_of_rounds {x y : BitVec 32} (h : Rounds (Real.tan (π*real x)) y) :
    TanpiCorrect x y := .inr (.inr ⟨off_pole h, h⟩)

theorem zero_correct {x : BitVec 32} {n : ℕ} (h : real (mag x) = n) :
    TanpiCorrect x (signWord (xor (neg? x) (decide (n%2 = 1)))) := by
  left
  refine ⟨if neg? x then -n else n, ?_, ?_⟩
  · rw [real_sign, h]; split <;> push_cast <;> rfl
  · have o : ((if neg? x then -(n:ℤ) else n)%2 = 1) = (n%2 = 1) := by
      split <;> exact propext (by omega)
    rw [sign_word]
    simp only [o]
    generalize neg? x = b
    by_cases h : n%2 = 1 <;> cases b <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> decide

theorem pole_correct {x : BitVec 32} {n : ℕ} (h : real (mag x) = n + 1/2) :
    TanpiCorrect x (0x7f800000#32 ^^^ signWord (xor (neg? x) (decide (n%2 = 1)))) := by
  right; left
  refine ⟨if neg? x then -n-1 else n, ?_, ?_⟩
  · rw [real_sign, h]; split <;> push_cast <;> ring
  · have o : ((if neg? x then -(n:ℤ)-1 else n)%2 = 0) = (xor (neg? x) (decide (n%2 = 1)) = false) := by
      cases neg? x <;> by_cases h : n%2 = 1 <;> simp [h] <;> omega
    simp only [o]
    cases xor (neg? x) (decide (n%2 = 1)) <;> decide

/-! ### The branches -/

theorem tanpi_main_correct {x : BitVec 32} (fx : finite x) (lo : 2^124 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) : TanpiCorrect x (as_if_tanpif_cr x) := by
  obtain ⟨n, H, out⟩ := tanpi_main fx lo hi
  have rest := H.rest
  have small := H.small
  unfold TanpiOutcome at out
  dsimp only at out
  clear H
  generalize restOf (mag x) = t at *
  have a : real (mag x) = (n:ℝ)/2 + real t := by
    unfold real
    have : (val (mag x) : ℝ) = val t + n*2^148 := by exact_mod_cast (by omega : val (mag x) = val t + n*2^148)
    rw [this, show (2:ℝ)^149 = 2*2^148 by norm_num]
    field_simp
    ring
  have parity : decide (2 ≤ n%4) = decide (n/2%2 = 1) := by
    rw [decide_eq_decide]; omega
  have split : (n:ℝ) = 2*((n/2 : ℕ):ℝ) + ((n%2 : ℕ):ℝ) := by
    exact_mod_cast (Nat.div_add_mod n 2).symm
  rcases out with ⟨t0, e⟩ | ⟨t0, g, m, p, y, R, y31, e⟩
  · have r0 : real t = 0 := by unfold real; rw [t0]; simp
    rw [e, parity]
    by_cases h : n%2 = 0
    · rw [ite_eq_left h, BitVec.zero_xor]
      exact zero_correct (by rw [a, r0, split, h]; push_cast; ring)
    · rw [ite_eq_right h]
      exact pole_correct (by rw [a, r0, split, show n%2 = 1 by omega]; push_cast; ring)
  · apply correct_of_rounds
    have near := nearest_ratio R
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
    have pos := ratio_pos (decide (n%2 = 1)) (abs_pos.mpr t0') quarter
    rw [e, tan_sign, a, tan_quadrant]
    convert rounds_flip pos near _ using 1
    have sg : decide (val t < 0) = decide (real t < 0) := by
      have : (real t < 0) ↔ (val t < 0) := by
        unfold real
        rw [div_lt_iff₀ (by positivity), zero_mul]
        exact_mod_cast Iff.rfl
      simp only [this]
    rw [sg]
    have sine : Real.sin (π*|real t|) = if real t < 0 then -Real.sin (π*real t) else Real.sin (π*real t) := by
      split <;> rename_i h
      · rw [abs_of_neg h, mul_neg, Real.sin_neg]
      · rw [abs_of_nonneg (not_lt.mp h)]
    have cosine : Real.cos (π*|real t|) = Real.cos (π*real t) := by
      rcases abs_choice (real t) with h | h <;> rw [h]
      rw [mul_neg, Real.cos_neg]
    unfold ratio trig
    rw [sine, cosine]
    by_cases odd : n%2 = 1 <;> by_cases neg : real t < 0 <;> cases neg? x <;>
      simp [odd, neg, neg_div, div_neg]

theorem tan_near {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1/2^20) :
    |Real.tan θ - θ| ≤ θ^3/3*(1+1/2^10) := by
  have one : θ ≤ 1 := h1.trans (by norm_num)
  have low := Real.lt_tan h0 (by linarith [pi_gt_three])
  have s := (abs_le.mp (Real.sin_bound (x := θ) (by rw [abs_of_pos h0]; exact one))).2
  have c := Real.one_sub_sq_div_two_le_cos (x := θ)
  rw [abs_of_pos h0] at s
  have sq : θ^2 ≤ 1/2^20*(1/2^20) := by rw [pow_two]; gcongr
  have cp : 0 < Real.cos θ := by
    have : (1:ℝ)/2^20*(1/2^20) ≤ 1 := by norm_num
    linarith
  rw [abs_of_pos (by linarith), sub_le_iff_le_add, Real.tan_eq_sin_div_cos, div_le_iff₀ cp]
  have p3 : 0 < θ^3 := by positivity
  have key : θ - θ^3/6 + θ^4*(5/96) ≤ (θ^3/3*(1+1/2^10) + θ)*(1-θ^2/2) := by
    have e : (θ^3/3*(1+1/2^10) + θ)*(1-θ^2/2) - (θ - θ^3/6 + θ^4*(5/96)) =
        θ^3*(1/3/2^10 - θ*(5/96) - θ^2*((1+1/2^10)/6)) := by ring
    have : 0 ≤ 1/3/2^10 - θ*(5/96) - θ^2*((1+1/2^10)/6) := by
      have n : (1:ℝ)/2^20*(5/96) + 1/2^20*(1/2^20)*((1+1/2^10)/6) ≤ 1/3/2^10 := by norm_num
      have : θ*(5/96) ≤ 1/2^20*(5/96) := by gcongr
      have : θ^2*((1+1/2^10)/6) ≤ 1/2^20*(1/2^20)*((1+1/2^10)/6) := by gcongr
      linarith
    have := mul_nonneg p3.le this
    linarith
  have p5 : θ^5 ≤ θ^4 := pow_le_pow_of_le_one h0.le one (by norm_num)
  have p4 : 0 < θ^4 := by positivity
  calc Real.sin θ ≤ θ - θ^3/6 + θ^4*(5/96) := by linarith
    _ ≤ _ := key
    _ ≤ _ := by gcongr

theorem tanpi_tiny_correct {x : BitVec 32} (pos : 0 < x.toNat % 2^31)
    (lt : x.toNat % 2^31 < 0x33000000) : TanpiCorrect x (as_if_tanpif_cr x) := by
  have m := mag_toNat x
  obtain ⟨M, K, m23, m24, k26, k149, v, A⟩ := tiny_right (ax := mag x) (by omega) (by omega)
  have y31 : (tinyOf (mag x)).toNat < 2^31 := by have := A.1.1; omega
  rw [tanpi_tiny pos lt y31]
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
  have th1 : π*((M:ℝ)/2^(23+K)) ≤ 1/2^20 := by
    have a : (M:ℝ) ≤ 2^24 := by exact_mod_cast m24.le
    have b : (2:ℝ)^49 ≤ 2^(23+K) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc π*((M:ℝ)/2^(23+K)) ≤ 4*(2^24/2^49) := by gcongr; exact pi_lt_four.le
      _ ≤ _ := by norm_num
  apply correct_of_rounds
  rw [tan_sign]
  refine rounds_flip ?_ ?_ _ <;> rw [r]
  · have : (1:ℝ)/2^20 ≤ 1 := by norm_num
    exact Real.tan_pos_of_pos_of_lt_pi_div_two th0 (by linarith [pi_gt_three])
  · exact nearest_around A (tiny_near m24 k26 (tan_near th0 th1))

/-- **`tanpif` is correctly rounded** for every finite input. -/
theorem tanpif_correct {x : BitVec 32} (fx : finite x) : TanpiCorrect x (as_if_tanpif_cr x) := by
  by_cases z : x.toNat % 2^31 = 0
  · have m0 : mag x = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [mag_toNat, z]; rfl
    have r : real (mag x) = (0:ℕ) := by
      rw [m0]; unfold real
      rw [show val 0#32 = 0 by decide +kernel]; simp
    have := zero_correct r
    rw [tanpi_zero z]
    convert this using 1
    rw [show decide (0%2 = 1) = false from rfl, Bool.xor_false, ← sign_word]
    apply BitVec.eq_of_toNat_eq
    rw [sign_eq]; omega
  by_cases lo : (val x).natAbs < 2^124
  · exact tanpi_tiny_correct (by omega) (code_lt (by
      rw [show value F.n 0x33000000 = 2^124 by decide +kernel]; exact lo))
  by_cases hi : (val x).natAbs < 2^172
  · exact tanpi_main_correct fx (by omega) hi
  · obtain ⟨n, v, e⟩ := tanpi_large fx (by omega)
    rw [e]
    refine zero_correct ?_
    unfold real
    rw [mag_val, Int.cast_natCast, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp

/-- Infinities are domain errors: the result is the default NaN. -/
theorem tanpif_infinity : as_if_tanpif_cr 0x7f800000#32 = 0x7fc00000#32 ∧
    as_if_tanpif_cr 0xff800000#32 = 0x7fc00000#32 := by decide +kernel

/-- A NaN gives the default NaN. -/
theorem tanpif_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) :
    as_if_tanpif_cr x = 0x7fc00000#32 := (tanpi_nan h.le).trans (sub_nan h)

end AsIfReal
