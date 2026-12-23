import AsIfReal.DigammaExact
import AsIfReal.DigammaParts

/-! The error of `asif_digamma_ge1_df` below 10. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma
open AsIf.BesselI (evalT argMax)
open AsIfReal.Erf (Fit parts_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r x : DF} {X : ℝ}

theorem dv_int (r : DF) : dv r = ((val r.hi + val r.lo : ℤ) : ℝ)/2^149 := by unfold dv real; push_cast; ring

theorem hi_ge (o : Ok r) (e : ℕ) (h : ((2^(e+24) : ℕ) : ℤ) ≤ val r.hi + val r.lo) : ((2^(e+24) : ℕ) : ℤ) ≤ val r.hi := by
  have l := low_nat o
  by_contra n
  have k : 2^(e+24) = 2^24*2^e := by rw [pow_add, Nat.mul_comm]
  have k3 : 2^(e+23) = 2^23*2^e := by rw [pow_add, Nat.mul_comm]
  rw [k] at h n
  have a : 2^(e+23) ≤ (val r.hi).natAbs := by rw [k3]; omega
  obtain ⟨c, hc⟩ := AsIf.Exp2.grain o.hi a
  have p : 0 < 2^e := Nat.pow_pos (by decide)
  have : c < 2^24 := by
    by_contra m
    have : 2^e*2^24 ≤ 2^e*c := Nat.mul_le_mul_left _ (by omega)
    omega
  have : 2^e*(c+1) ≤ 2^e*2^24 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add] at this
  omega

theorem hi_le (o : Ok r) (e : ℕ) (h : val r.hi + val r.lo ≤ ((2^(e+24) : ℕ) : ℤ)) : val r.hi ≤ ((2^(e+24) : ℕ) : ℤ) := by
  have l := low_nat o
  by_contra n
  have k : 2^(e+24) = 2^23*2^(e+1) := by rw [show e+24 = 23+(e+1) by omega, pow_add]
  have a : 2^(e+1+23) ≤ (val r.hi).natAbs := by rw [show e+1+23 = e+24 by omega]; omega
  obtain ⟨c, hc⟩ := AsIf.Exp2.grain o.hi a
  rw [k] at h n
  have p : 0 < 2^(e+1) := Nat.pow_pos (by decide)
  have : 2^23 < c := by
    by_contra m
    have : 2^(e+1)*c ≤ 2^(e+1)*2^23 := Nat.mul_le_mul_left _ (by omega)
    omega
  have : 2^(e+1)*(2^23+1) ≤ 2^(e+1)*c := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add] at this
  omega

/-- The pair `x` holds `X`. From 5 on its low word is a multiple of `2^-85`. -/
structure Arg (X : ℝ) (x : DF) : Prop where
  ok : Ok x
  value : dv x = X
  grid : 5*2^149 ≤ val x.hi → ∃ c : ℤ, val x.lo = c*2^64

theorem Arg.sum (h : Arg X x) : X*2^149 = ((val x.hi + val x.lo : ℤ) : ℝ) := by
  rw [← h.value, dv_int]; field_simp

theorem Arg.ge (h : Arg X x) (n : ℤ) (l : (n:ℝ) ≤ X*2^149) : n ≤ val x.hi + val x.lo := by
  rw [h.sum] at l; exact_mod_cast l

theorem Arg.near (h : Arg X x) : |X - real x.hi| ≤ 1/2^24 * |real x.hi| := by
  rw [← h.value, show dv x - real x.hi = real x.lo by unfold dv; ring]; exact h.ok.small

/-! ### The polynomials -/

theorem arg_fit {u : DF} (o : Ok u) (h : |dv u| ≤ 1+1/2^18) : Fit (argMax:ℝ) u := by
  refine AsIfReal.BesselI.fit_mono (AsIfReal.BesselI.fit_ok o) ?_
  have := (parts_of o).1
  unfold argMax; push_cast
  norm_num [-abs_nonneg] at *; linarith

theorem steady_sound {T : List DF} {μ δ R low : ℚ} (h : steady T μ δ R low = true) (R0 : 0 ≤ R) (R1 : R ≤ 100) (L0 : 0 ≤ low) {u : DF} (o : Ok u)
    (b : |dv u| ≤ 1+1/2^18) (d : |dv u - μ| ≤ δ) :
    Is (evalT T u) (AsIfReal.Erf.poly T (dv u)) ((R:ℝ)/2^48*AsIfReal.Erf.poly T (dv u)) ∧ (low:ℝ) ≤ AsIfReal.Erf.poly T (dv u) ∧ AsIfReal.Erf.poly T (dv u) ≤ 5 := by
  unfold steady at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨n1, n2, n3, n4, -⟩ := AsIfReal.BesselI.near_sound (arg_fit o b) d d h1
  generalize BesselI.near μ δ T = n at *
  have h2 : (low:ℝ) ≤ n.2.m - n.2.r := by exact_mod_cast h2
  have h3 : (n.2.E:ℝ) ≤ R*(n.2.m - n.2.r) := by exact_mod_cast h3
  have h4 : (n.2.A:ℝ) ≤ 4 := by exact_mod_cast h4
  have R0 : (0:ℝ) ≤ R := by exact_mod_cast R0
  have L0 : (0:ℝ) ≤ low := by exact_mod_cast L0
  have a := abs_le.mp n4
  have E1 : (n.2.E:ℝ)/2^48 ≤ (R:ℝ)/2^48*AsIfReal.Erf.poly T (dv u) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left (by linarith) R0)) (by positivity)
  refine ⟨⟨n1, n3.trans E1⟩, by linarith, ?_⟩
  have P0 : 0 ≤ AsIfReal.Erf.poly T (dv u) := by linarith
  have s := n1.small
  have t : |dv (evalT T u)| ≤ |real (evalT T u).hi| + |real (evalT T u).lo| := abs_add_le _ _
  have q := (abs_le.mp (n3.trans E1)).1
  have w := (le_abs_self _).trans t
  have E2 : (R:ℝ)/2^48*AsIfReal.Erf.poly T (dv u) ≤ 100/2^48*AsIfReal.Erf.poly T (dv u) := by gcongr; exact_mod_cast R1
  norm_num [-abs_nonneg] at *; linarith

/-- An approximation with a relative error stands for the function. -/
theorem instead {p y R t E : ℝ} (h : Is r p (R/2^48*p)) (a : |p - y| ≤ t/2^60*y) (y0 : 0 < y) (R0 : 0 ≤ R)
    (e : R*(1+t/2^60) + t/2^12 ≤ E) : Is r y (E/2^48 * |y|) := by
  refine ⟨h.1, ?_⟩
  have b := abs_add_le (dv r - p) (p - y)
  rw [sub_add_sub_cancel] at b
  have c : p ≤ (1+t/2^60)*y := by linarith [(abs_le.mp a).2]
  have d : R/2^48*p ≤ R/2^48*((1+t/2^60)*y) := mul_le_mul_of_nonneg_left c (by positivity)
  have f := mul_le_mul_of_nonneg_right e y0.le
  rw [abs_of_pos y0]
  have := h.2
  calc |dv r - y| ≤ R/2^48*((1+t/2^60)*y) + t/2^60*y := by linarith
    _ = (R*(1+t/2^60) + t/2^12)*y/2^48 := by ring
    _ ≤ E*y/2^48 := by gcongr
    _ = _ := by ring

/-- What the function is above a polynomial that is positive. -/
theorem above_zero {p y t : ℝ} (a : |p - y| ≤ t/2^60*y) (p0 : 0 < p) (t0 : 0 ≤ t) : 0 < y := by
  by_contra n
  have : t/2^60*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp n)
  have := (abs_le.mp a)
  linarith [this.1, this.2]

/-! ### From 2 to 10 -/

theorem words : (finite (fneg 0x40400000#32) ∧ val (fneg 0x40400000#32) = -3*2^149) ∧
    (finite (fneg 0x40a00000#32) ∧ val (fneg 0x40a00000#32) = -5*2^149) ∧
    (finite (fneg 0x40800000#32) ∧ val (fneg 0x40800000#32) = -4*2^149) := by unfold finite; decide +kernel

theorem real_of {w : W} {n : ℤ} (h : val w = n*2^149) : real w = n := by
  unfold real; rw [h, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp

theorem seg_24 (h : Arg X x) (l : 2*2^149 ≤ val x.hi) (u : val x.hi < 4*2^149) :
    Is (evalT T24 (asif_df_add_f x (fneg 0x40400000#32))) (digamma X) (22/2^48 * |digamma X|) := by
  have q := words.1
  have rq : real (fneg 0x40400000#32) = -3 := by simpa using real_of (n := -3) q.2
  have rh : 2 ≤ real x.hi ∧ real x.hi < 4 := by
    unfold real; rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩
  have ah : |real x.hi| = real x.hi := abs_of_pos (by linarith)
  obtain ⟨p, e⟩ := shift (q := fneg 0x40400000#32) 127 h.ok q.1 (by omega) (by omega) (by rw [q.2]; exact ⟨-3*2^22, by norm_num⟩)
    (by rw [q.2]; omega) (by norm_num) (by rw [ah, rq]; norm_num; linarith)
  have o := (ok_of_pair p).1
  have n := abs_le.mp h.near
  rw [ah] at n
  rw [h.value, rq] at e
  have X0 : 2 - 1/2^20 ≤ X := by norm_num at *; linarith
  have X1 : X ≤ 4 + 1/2^20 := by norm_num at *; linarith
  have v := value_24 X0 X1
  have s := steady_24
  rw [Bool.and_eq_true] at s
  have e : dv (asif_df_add_f x (fneg 0x40400000#32)) = X - 3 := by rw [e]; ring
  have B : |dv (asif_df_add_f x (fneg 0x40400000#32))| ≤ 1+1/2^18 := by
    rw [e, abs_le]; constructor <;> norm_num at * <;> linarith
  have main : Is (evalT T24 (asif_df_add_f x (fneg 0x40400000#32))) (AsIfReal.Erf.poly T24 (X-3)) ((194/10 : ℝ)/2^48*AsIfReal.Erf.poly T24 (X-3)) ∧
      2/5 ≤ AsIfReal.Erf.poly T24 (X-3) := by
    rw [← e]
    rcases le_total X 3 with c | c
    · have := steady_sound s.1 (by norm_num) (by norm_num) (by norm_num) o B (by rw [e, abs_le]; push_cast; constructor <;> norm_num at * <;> linarith)
      push_cast at this; exact ⟨this.1, this.2.1⟩
    · have := steady_sound s.2 (by norm_num) (by norm_num) (by norm_num) o B (by rw [e, abs_le]; push_cast; constructor <;> norm_num at * <;> linarith)
      push_cast at this; exact ⟨this.1, this.2.1⟩
  exact instead main.1 v (above_zero v (by linarith [main.2]) (by norm_num)) (by norm_num) (by norm_num)

theorem seg_46 (h : Arg X x) (l : 4*2^149 ≤ val x.hi) (u : val x.hi < 6*2^149) :
    Is (evalT T46 (asif_df_add_f x (fneg 0x40a00000#32))) (digamma X) (22/2^48 * |digamma X|) := by
  have q := words.2.1
  have rq : real (fneg 0x40a00000#32) = -5 := by simpa using real_of (n := -5) q.2
  have rh : 4 ≤ real x.hi ∧ real x.hi < 6 := by
    unfold real; rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩
  have ah : |real x.hi| = real x.hi := abs_of_pos (by linarith)
  obtain ⟨p, e⟩ := shift (q := fneg 0x40a00000#32) 128 h.ok q.1 (by omega) (by omega) (by rw [q.2]; exact ⟨-5*2^21, by norm_num⟩)
    (by rw [q.2]; omega) (by norm_num) (by rw [ah, rq]; norm_num; linarith)
  have o := (ok_of_pair p).1
  have n := abs_le.mp h.near
  rw [ah] at n
  rw [h.value, rq] at e
  have X0 : 4 - 1/2^20 ≤ X := by norm_num at *; linarith
  have X1 : X ≤ 6 + 1/2^20 := by norm_num at *; linarith
  have v := value_46 X0 X1
  have e : dv (asif_df_add_f x (fneg 0x40a00000#32)) = X - 5 := by rw [e]; ring
  have B : |dv (asif_df_add_f x (fneg 0x40a00000#32))| ≤ 1+1/2^18 := by
    rw [e, abs_le]; constructor <;> norm_num at * <;> linarith
  have main := steady_sound steady_46 (by norm_num) (by norm_num) (by norm_num) o B (by push_cast; rw [_root_.sub_zero]; exact B)
  rw [e] at main
  push_cast at main
  exact instead main.1 v (above_zero v (by linarith [main.2.1]) (by norm_num)) (by norm_num) (by norm_num)

theorem seg_610 (h : Arg X x) (l : 6*2^149 ≤ val x.hi) (u : val x.hi < 10*2^149) :
    Is (evalT T610 (asif_df_add_f (asif_df_mul_f x 0x3f000000#32) (fneg 0x40800000#32))) (digamma X) (22/2^48 * |digamma X|) := by
  have q := words.2.2
  have rq : real (fneg 0x40800000#32) = -4 := by simpa using real_of (n := -4) q.2
  have rh : 6 ≤ real x.hi ∧ real x.hi < 10 := by
    unfold real; rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩
  have ah : |real x.hi| = real x.hi := abs_of_pos (by linarith)
  have n := abs_le.mp h.near
  rw [ah] at n
  have X0 : 6 - 1/2^20 ≤ X := by norm_num at *; linarith
  have X1 : X ≤ 10 + 1/2^20 := by norm_num at *; linarith
  -- Half of the argument.
  obtain ⟨c, hc⟩ := h.grid (by omega)
  obtain ⟨m, hm⟩ := AsIf.Exp2.grain (e := 128) h.ok.hi (by omega)
  obtain ⟨p, e⟩ := halve (a := ((2^127*m : ℕ) : ℤ)) (b := c*2^63) h.ok (by omega) (by rw [hc]; ring) (by omega)
  obtain ⟨o, -⟩ := ok_of_pair p
  rw [h.value] at e
  generalize asif_df_mul_f x 0x3f000000#32 = y at *
  have ny : |real y.hi - X/2| ≤ 1/2^20 := by
    have s := (parts_of o).2
    rw [e, abs_of_pos (by linarith : 0 < X/2)] at s
    rw [← e, show real y.hi - dv y = -real y.lo by unfold dv; ring, abs_neg]
    norm_num at *; linarith
  have ny := abs_le.mp ny
  have by0 : 2 < real y.hi ∧ real y.hi < 6 := by constructor <;> norm_num at * <;> linarith
  have ay : |real y.hi| = real y.hi := abs_of_pos (by linarith)
  have v0 : 2*2^149 < val y.hi ∧ val y.hi < 6*2^149 := by
    have := by0
    unfold real at this
    rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have moved : (∃ z, Pair z (asif_df_add_f y (fneg 0x40800000#32))) ∧ dv (asif_df_add_f y (fneg 0x40800000#32)) = dv y + -4 := by
    by_cases d : val y.hi ≤ 4*2^149
    · obtain ⟨p, e⟩ := shift (q := fneg 0x40800000#32) 127 o q.1 (by omega) (by omega) (by rw [q.2]; exact ⟨-4*2^22, by norm_num⟩)
        (by rw [q.2]; omega) (by norm_num) (by rw [ay, rq]; norm_num; linarith)
      exact ⟨⟨_, p⟩, by rw [e, rq]⟩
    · obtain ⟨p, e⟩ := shift (q := fneg 0x40800000#32) 128 o q.1 (by omega) (by omega) (by rw [q.2]; exact ⟨-4*2^21, by norm_num⟩)
        (by rw [q.2]; omega) (by norm_num) (by rw [ay, rq]; norm_num; linarith)
      exact ⟨⟨_, p⟩, by rw [e, rq]⟩
  obtain ⟨⟨z, p⟩, e2⟩ := moved
  have o := (ok_of_pair p).1
  have v := value_610 X0 X1
  have e : dv (asif_df_add_f y (fneg 0x40800000#32)) = X/2 - 4 := by rw [e2, e]; ring
  have B : |dv (asif_df_add_f y (fneg 0x40800000#32))| ≤ 1+1/2^18 := by
    rw [e, abs_le]; constructor <;> norm_num at * <;> linarith
  have main := steady_sound steady_610 (by norm_num) (by norm_num) (by norm_num) o B (by push_cast; rw [_root_.sub_zero]; exact B)
  rw [e] at main
  push_cast at main
  exact instead main.1 v (above_zero v (by linarith [main.2.1]) (by norm_num)) (by norm_num) (by norm_num)

end AsIfReal.Digamma
