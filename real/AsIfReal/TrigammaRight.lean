import AsIfReal.TrigammaPairs
import AsIfReal.TrigammaModel
import AsIfReal.StirlingRound
import AsIf.MathCore.TrigammaMain

/-! Positive inputs of `trigammaf` from `2^-22` to `2^33`, and what the kernel checks say about one input. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trigamma AsIf.Stirling Real
open AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Trigamma (Binade)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The arithmetic -/

theorem trigamma_upper {x : ℝ} (h : 0 < x) : trigamma x ≤ 1/x + 1/x^2 := by
  rw [trigamma_sum h]
  exact (tele_upper (f := fun y => 1/y^2) (h := fun y => 1/y + 1/y^2) (fun y _ => by positivity)
    (fun y _ => by positivity) (fun y hy => crude_up hy) h).2

/-- `trigamma (1+x)` is small compared with `1/x^2`. -/
theorem succ_small {x X τ : ℝ} (x0 : 0 < x) (hx : x ≤ X) (h : (X - τ)*(1+X)^2 ≤ X) (hτ : τ ≤ X) :
    trigamma (x+1) ≤ τ*(1/x^2) := by
  refine (trigamma_upper (by linarith)).trans ?_
  have e : 1/(x+1) + 1/(x+1)^2 = (x+2)/(x+1)^2 := by field_simp; ring
  rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have a : (x+2)*x^2 ≤ X*((x+1)^2 - 1) := by
    calc (x+2)*x^2 = x*((x+1)^2 - 1) := by ring
      _ ≤ X*((x+1)^2 - 1) := by gcongr; nlinarith
  have b : (X - τ)*(x+1)^2 ≤ (X - τ)*(1+X)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith)
  linarith

theorem pos_eq (x : DF) : asif_trigamma_pos_df x = cond (flt x.hi 0x3f800000#32)
    (asif_df_add (asif_trigamma_ge1_df (asif_df_add_f x 0x3f800000#32))
      (asif_df_div ⟨0x3f800000#32, 0#32⟩ (asif_df_mul x x))) (asif_trigamma_ge1_df x) := rfl

theorem flt_one {x : W} (f : finite x) : flt x 0x3f800000#32 = decide (real x < 1) := by
  rw [AsIf.MathCore.flt_eq f Hypot1.real_one.1]
  congr 1
  rw [← Hypot1.real_one.2]
  unfold real
  rw [div_lt_div_iff_of_pos_right (by positivity), Int.cast_lt]

/-- From 1 on. -/
theorem pos_big {x : W} (f : finite x) (x1 : 1 ≤ real x) (x2 : real x ≤ 2^33) :
    Is (asif_trigamma_pos_df ⟨x, 0#32⟩) (trigamma (real x)) (47/2^48*trigamma (real x)) := by
  rw [pos_eq]
  dsimp only
  rw [flt_one f, decide_eq_false (not_lt.mpr x1), Bool.cond_false]
  obtain ⟨m, hm⟩ := multiple f (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  have := ge1_near (is_word f) x1 x2 (le_refl 0) (by positivity) (.inl ⟨m, 0, hm, by
    rw [lit (show val 0#32 = 0 by decide +kernel)]; simp⟩)
  simpa using this

theorem pos_far {x : W} (f : finite x) (x1 : 10 ≤ real x) (x2 : real x ≤ 2^33) :
    Is (asif_trigamma_pos_df ⟨x, 0#32⟩) (trigamma (real x)) ((181/10/2^48 + 803/10^12*(1/real x)^4)*trigamma (real x)) := by
  rw [pos_eq]
  dsimp only
  rw [flt_one f, decide_eq_false (not_lt.mpr (by linarith)), Bool.cond_false]
  exact ge1_far (is_word f) x1 (x2.trans (by norm_num))

/-- Below 1. The error of the argument of the recurrence matters only near 0. -/
theorem pos_low {x : W} (f : finite x) (x1 : 1/2^22 ≤ real x) (x2 : real x < 1) {g : ℝ}
    (hg : (1/2^20 ≤ real x ∧ g = 47) ∨ g = 188) :
    Is (asif_trigamma_pos_df ⟨x, 0#32⟩) (trigamma (real x))
      ((1313/100/2^48)*(1/real x^2) + g/2^48*trigamma (real x + 1) + 304/100/2^48*trigamma (real x)) := by
  rw [pos_eq]
  dsimp only
  rw [flt_one f, decide_eq_true x2, Bool.cond_true]
  have start := is_word f
  generalize et : real x = t at *
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) x1
  have at' : |t| = t := abs_of_pos t0
  have tt : 1/2^44 ≤ t*t := by
    calc (1:ℝ)/2^44 = 1/2^22*(1/2^22) := by norm_num
      _ ≤ _ := by gcongr
  have tt0 : 0 < t*t := by positivity
  have tt1 : t*t ≤ 1 := by nlinarith
  have i1 := start.mul (E := 602/100/2^48*(t*t)) start (by positivity) (by positivity)
    (by rw [at']; norm_num at *; linarith) (by rw [at']; norm_num at *; linarith) (by
      rw [at']; norm_num at *; linarith)
  have i2 := pair_one.div (E := 1313/100/2^48*(1/(t*t))) i1 (by norm_num) (by norm_num at *; linarith) tt0 (by norm_num)
    (by norm_num) (by norm_num at *; linarith) (by norm_num at *; linarith) (by
      rw [abs_one, mul_div_cancel_right₀ _ tt0.ne', div_eq_mul_one_div _ (t*t)]
      gcongr
      norm_num)
  -- The recurrence from `1+t` on.
  obtain ⟨p, ep⟩ : ∃ p, p = trigamma (t+1) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [ep]; exact lt_of_lt_of_le (by positivity) (trigamma_pos (by linarith))
  have p1 : p ≤ 2 := by
    rw [ep]; refine (trigamma_upper (by linarith)).trans ?_
    have a : 1/(t+1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have b : 1/(t+1)^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have g0 : 0 < g ∧ g ≤ 188 := by rcases hg with ⟨-, rfl⟩ | rfl <;> norm_num
  have i4 : Is (asif_trigamma_ge1_df (asif_df_add_f ⟨x, 0#32⟩ 0x3f800000#32)) p (g/2^48*p) := by
    rw [ep]
    rcases hg with ⟨big, rfl⟩ | rfl
    · obtain ⟨m, hm⟩ := multiple f (by rw [et, at']; exact big)
      obtain ⟨n1, n2⟩ := next_near start (by norm_num at *; linarith) (by linarith) (by positivity) (le_refl 0) (.inl ⟨m, 0, hm, by
        rw [lit (show val 0#32 = 0 by decide +kernel)]; simp⟩)
      rw [add_zero] at n1
      have := ge1_near n1 (by linarith) (by norm_num at *; linarith) (le_refl 0) (by positivity) n2
      simpa using this
    · obtain ⟨n1, n2⟩ := next_near (η := 1/2^42) start (by norm_num at *; linarith) (by linarith) (by positivity)
        (by positivity) (.inr (le_refl _))
      rw [zero_add] at n1
      refine (ge1_near n1 (by linarith) (by norm_num at *; linarith) (by positivity) (le_refl _) n2).mono ?_
      rw [← ep]; gcongr; norm_num
  obtain ⟨q, eq⟩ : ∃ q, q = 1/(t*t) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [eq]; positivity
  have q1 : q ≤ 2^44 := by rw [eq, div_le_iff₀ tt0]; norm_num at *; linarith
  have total : trigamma t = p + q := by rw [trigamma_add_one t0, ep, eq, pow_two, add_comm]
  rw [← eq] at i2
  have gp : g/2^48*p ≤ 188/2^48*p := by gcongr; exact g0.2
  have i5 := i4.add (E := 1313/100/2^48*q + g/2^48*p + 304/100/2^48*(p+q)) i2 (by
      rw [abs_of_pos p0]; norm_num at *; linarith) (by
      rw [abs_of_pos q0]; norm_num at *; linarith) (by
      rw [abs_of_pos p0, abs_of_pos q0, abs_of_pos (by linarith)]; linarith) (by
      rw [abs_of_pos p0, abs_of_pos q0]; norm_num at *; linarith) (by
      rw [abs_of_pos p0, abs_of_pos q0, abs_of_pos (by linarith)]; norm_num at *; linarith)
  rw [total, pow_two, ← eq, ← ep]
  exact i5

/-! ### The tolerances of the sweeps -/

/-- The error of the pair for inputs from `2^(b-64)` on, in units of `2^-60`. -/
def need (b : ℕ) : ℕ := 4096*(if b ≤ 60 then 18 else if b = 61 then 20 else if b = 62 then 26 else if b = 63 then 33 else
  if b ≤ 67 then 48 else if b = 68 then 22 else 19)

theorem weigh {p q g n τ : ℝ} (q0 : 0 < q) (hp : p ≤ τ*q) (g0 : n ≤ g + 304/100)
    (h : (g + 304/100 - n)*τ ≤ n - 1617/100) :
    1313/100/2^48*q + g/2^48*p + 304/100/2^48*(q + p) ≤ n*4096/2^60*(q + p) := by
  have a : (g + 304/100 - n)*p ≤ (g + 304/100 - n)*(τ*q) := mul_le_mul_of_nonneg_left hp (by linarith)
  have b : (g + 304/100 - n)*(τ*q) ≤ (n - 1617/100)*q := by rw [← mul_assoc]; gcongr
  have c : 1313/100*q + g*p + 304/100*(q + p) ≤ n*(q + p) := by linarith
  calc _ = (1313/100*q + g*p + 304/100*(q + p))/2^48 := by ring
    _ ≤ n*(q + p)/2^48 := by gcongr
    _ = _ := by ring

/-- **The error of the pair**, below the tolerance of the sweep. -/
theorem pos_near {x : W} (f : finite x) {b : ℕ} (b0 : 42 ≤ b) (b1 : b ≤ 96) (lo : 2^b ≤ real x*2^64)
    (hi : real x*2^64 < 2^(b+1)) :
    Is (asif_trigamma_pos_df ⟨x, 0#32⟩) (trigamma (real x)) ((need b : ℕ)/2^60*trigamma (real x)) := by
  have low {c : ℕ} (h : c ≤ b) : 2^c ≤ real x*2^64 := (pow_le_pow_right₀ one_le_two h).trans lo
  have high {c : ℕ} (h : b + 1 ≤ c) : real x*2^64 < 2^c := hi.trans_le (pow_le_pow_right₀ one_le_two h)
  have pos : 0 < real x := by
    have := low b0
    by_contra n
    have : real x*2^64 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (by positivity)
    norm_num at *; linarith
  have t0 := trigamma_pos pos
  have tp : 0 < trigamma (real x) := lt_of_lt_of_le (by positivity) t0
  -- Below 1.
  have below {n X τ : ℝ} (hx : real x < 1) (hX : real x ≤ X) (h1 : (X - τ)*(1+X)^2 ≤ X) (h2 : τ ≤ X)
      (n1 : n ≤ 50) (h3 : (47 + 304/100 - n)*τ ≤ n - 1617/100) (h4 : 1/2^20 ≤ real x)
      (e : ((need b : ℕ) : ℝ) = n*4096) :
      Is (asif_trigamma_pos_df ⟨x, 0#32⟩) (trigamma (real x)) ((need b : ℕ)/2^60*trigamma (real x)) := by
    refine (pos_low f (by norm_num at *; linarith) hx (.inl ⟨h4, rfl⟩)).mono ?_
    rw [e, trigamma_add_one pos]
    exact weigh (by positivity) (succ_small pos hX h1 h2) (by linarith) h3
  by_cases k64 : 64 ≤ b
  · have x1 : 1 ≤ real x := by have := low k64; norm_num at *; linarith
    have x2 : real x ≤ 2^33 := by have := high (c := 97) (by omega); norm_num at *; linarith
    by_cases k68 : 68 ≤ b
    · have x10 : 16 ≤ real x := by have := low k68; norm_num at *; linarith
      refine (pos_far f (by linarith) x2).mono ?_
      gcongr
      by_cases e : b = 68
      · have w : (1/real x)^4 ≤ (1/16)^4 := by gcongr
        subst e; norm_num [need] at *; linarith
      · have x32 : 32 ≤ real x := by have := low (c := 69) (by omega); norm_num at *; linarith
        have w : (1/real x)^4 ≤ (1/32)^4 := by gcongr
        have : need b = 4096*19 := by unfold need; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e]
        rw [this]; norm_num at *; linarith
    · refine (pos_big f x1 x2).mono (mul_le_mul_of_nonneg_right ?_ tp.le)
      have : need b = 4096*48 := by unfold need; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [this]; norm_num
  have x1 : real x < 1 := by have := high (c := 64) (by omega); norm_num at *; linarith
  by_cases k63 : b = 63
  · exact below (n := 33) (X := 1) (τ := 3/4) x1 x1.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have := low (c := 44) (by omega); norm_num at *; linarith) (by subst k63; norm_num [need])
  by_cases k62 : b = 62
  · exact below (n := 26) (X := 1/2) (τ := 4/10) x1 (by have := high (c := 63) (by omega); norm_num at *; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have := low (c := 44) (by omega); norm_num at *; linarith) (by subst k62; norm_num [need])
  by_cases k61 : b = 61
  · exact below (n := 20) (X := 1/4) (τ := 12/100) x1 (by have := high (c := 62) (by omega); norm_num at *; linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have := low (c := 44) (by omega); norm_num at *; linarith) (by subst k61; norm_num [need])
  have n18 : ((need b : ℕ) : ℝ) = 18*4096 := by unfold need; rw [ite_eq_left (by omega)]; norm_num
  have x8 : real x ≤ 1/8 := by have := high (c := 61) (by omega); norm_num at *; linarith
  by_cases k44 : 44 ≤ b
  · exact below (n := 18) (X := 1/8) (τ := 5/100) x1 x8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have := low k44; norm_num at *; linarith) n18
  · have x20 : real x ≤ 1/2^20 := by have := high (c := 44) (by omega); norm_num at *; linarith
    refine (pos_low f (by have := low b0; norm_num at *; linarith) x1 (.inr rfl)).mono ?_
    rw [n18, trigamma_add_one pos]
    exact weigh (τ := 1/2^20) (by positivity) (succ_small pos x20 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-! ### One input that the kernel checks -/

theorem input_word {u : Binade} (hb : u.b ≤ 191) {i : ℕ} (hi : i < 2^23) :
    finite (u.word i) ∧ real (u.word i) = input u i := by
  have n : ((u.b+63)*2^23 + i) < 255*2^23 := by omega
  have v : value F.n ((u.b+63)*2^23 + i) = (2^23+i)*2^(u.b+62) := by
    rw [value_fields (by omega), show ((u.b+63)*2^23 + i) % 2^23 = i by omega, show ((u.b+63)*2^23 + i)/2^23 - 1 = u.b+62 by omega]
  have q : ((2^(u.b+62) : ℕ) : ℝ)/2^149 = (u.s : ℝ)/u.N := by
    unfold Binade.s Binade.N
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have key : (value F.n ((u.b+63)*2^23 + i) : ℝ)/2^149 = ((2^23+i : ℕ)*u.s : ℕ)/u.N := by
    rw [v]; push_cast at q ⊢
    rw [mul_div_assoc, q, mul_div_assoc]
  unfold Binade.word input
  cases u.neg with
  | false =>
    rw [Bool.cond_false, Nat.zero_add]
    refine ⟨?_, ?_⟩
    · unfold finite; rw [BitVec.toNat_ofNat, F_sign, F_inf]; omega
    · rw [real_word (by omega), key]; simp
  | true =>
    have t : (BitVec.ofNat 32 (2^31 + (u.b+63)*2^23 + i)).toNat = 2^31 + ((u.b+63)*2^23 + i) := by
      rw [BitVec.toNat_ofNat]; omega
    rw [Bool.cond_true]
    refine ⟨?_, ?_⟩
    · unfold finite; rw [t, F_sign, F_inf]; omega
    · unfold real
      rw [val_signed, t, ite_eq_left (by omega), show (2^31 + ((u.b+63)*2^23 + i)) % 2^31 = (u.b+63)*2^23 + i by omega]
      rw [← key]; push_cast; simp only [ite_true]; ring

theorem N_pos (u : Binade) : 0 < u.N := Nat.pow_pos (by decide)
theorem s_pos (u : Binade) : 0 < u.s := Nat.pow_pos (by decide)

/-- **A checked input.** -/
theorem point_sound {u : Binade} {fast : W → (W → Bool) → Bool} {i : ℕ} (H : u.point fast i = true) {r : W}
    (hf : ∀ f, fast (u.word i) f = true → f r = true) : Nearest (trigamma (input u i)) r := by
  unfold Binade.point at H
  simp only [AsIf.Sweep.forceNat_eq, forceInt_eq, modelF_eq, Bool.and_eq_true] at H
  obtain ⟨hn, H⟩ := H
  have H := hf _ H
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at H
  obtain ⟨⟨⟨c0, c1⟩, lo⟩, hi⟩ := H
  have near := model_near (P := u.shape.P) (K := 1) (neg := u.neg) (N := u.N) (n := u.n) (H := 0)
    (A := (2^23+i)*u.s) (v := 0) (by simp) (N_pos u) (Nat.mul_pos (by positivity) (s_pos u)) (by simp) (by
      intro e; rw [e] at hn; simpa using hn)
  have val : (if u.neg then -1 else 1)*((((2^23+i)*u.s : ℕ) + ((0:ℕ):ℝ)*0)/u.N) = input u i := by
    unfold input; rw [mul_zero, add_zero]
  rw [val] at near
  have a := near.lower (by simp)
  have b := near.upper (by simp)
  generalize model (2^u.shape.P) 1 u.neg u.N 0 u.n ((2^23+i)*u.s) = m at *
  generalize trigamma (input u i) = y at *
  have p : (0:ℝ) < 2^u.shape.P := by positivity
  have lo : ((mid (r.toNat-1)*2^u.shape.P : ℕ) : ℝ) < m.lo*2^150 := by exact_mod_cast lo
  have hi : (m.hi:ℝ)*2^150 < (mid r.toNat*2^u.shape.P : ℕ) := by exact_mod_cast hi
  push_cast at lo hi
  refine nearest_of_cuts c0 c1 ?_ ?_
  · unfold cut
    rw [div_lt_iff₀ (by positivity)]
    refine lt_of_mul_lt_mul_right (lo.trans_le ?_) p.le
    calc (m.lo:ℝ)*2^150 ≤ y*2^u.shape.P*2^150 := by gcongr
      _ = _ := by ring
  · unfold cut
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ hi) p.le
    calc y*2^150*2^u.shape.P = y*2^u.shape.P*2^150 := by ring
      _ ≤ _ := by gcongr

end AsIfReal.Trigamma
