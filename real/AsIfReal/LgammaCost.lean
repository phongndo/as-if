import AsIfReal.LgammaTop
import AsIfReal.LgammaNeg
import AsIfReal.DigammaPos

/-! The error of the code in each region, in the form that the sweeps use. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Digamma (Arg word_arg left_arg)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x w : AsIf.MathCore.W} {y t : DF} {X : ℝ} {s k : ℕ}

/-- The pair is close to `log |Gamma X|`, by `s` relative units and `k` absolute units of `2^-48`. -/
def Cost (r : DF) (X : ℝ) (s k : ℕ) : Prop := Is r (lgam X) ((s * |lgam X| + k)/2^48)

theorem Cost.of {r : DF} {E : ℝ} (h : Is r (lgam X) (E/2^48)) (e : E ≤ s * |lgam X| + k) : Cost r X s k :=
  h.mono (div_le_div_of_nonneg_right e (by positivity))

theorem fle_dec {a b : AsIf.MathCore.W} (ha : finite a) (hb : finite b) : fle a b = decide (val a ≤ val b) := by
  rw [Bool.eq_iff_iff, AsIf.MathCore.fle_iff ha hb, decide_eq_true_eq]

/-! ### The branches of `asif_lgamma_pos_df` -/

theorem words : (finite 0x41200000#32 ∧ val 0x41200000#32 = 10*2^149) ∧ (finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148) ∧
    (finite 0x3fc00000#32 ∧ val 0x3fc00000#32 = 3*2^148) ∧ (finite 0x40200000#32 ∧ val 0x40200000#32 = 5*2^148) ∧
    (finite (fneg 0x3f800000#32) ∧ val (fneg 0x3f800000#32) = -1*2^149) ∧ (finite (fneg 0x40000000#32) ∧ val (fneg 0x40000000#32) = -2*2^149) := by
  unfold finite; decide +kernel

theorem at_small (f : finite y.hi) (h : val y.hi < 2^148) : asif_lgamma_pos_df y = small y y := by
  obtain ⟨a, b, c, d, -⟩ := words
  rw [pos_eq, fle_dec a.1 f, a.2, decide_eq_false (by omega), Bool.cond_false, AsIf.MathCore.flt_eq f b.1, b.2, decide_eq_true h, Bool.cond_true]

theorem at_middle (f : finite y.hi) (h : 2^148 ≤ val y.hi) (h' : val y.hi ≤ 3*2^148) :
    asif_lgamma_pos_df y = middle (asif_df_add_f y (fneg 0x3f800000#32)) := by
  obtain ⟨a, b, c, d, -⟩ := words
  rw [pos_eq, fle_dec a.1 f, a.2, decide_eq_false (by omega), Bool.cond_false, AsIf.MathCore.flt_eq f b.1, b.2, decide_eq_false (by omega), Bool.cond_false,
    fle_dec f c.1, c.2, decide_eq_true h', Bool.cond_true]

theorem at_two (f : finite y.hi) (h : 3*2^148 < val y.hi) (h' : val y.hi ≤ 5*2^148) : asif_lgamma_pos_df y =
    asif_df_mul (asif_df_add_f y (fneg 0x40000000#32)) (asif_lgamma_2_div_t (asif_df_add_f y (fneg 0x40000000#32))) := by
  obtain ⟨a, b, c, d, -⟩ := words
  rw [pos_eq, fle_dec a.1 f, a.2, decide_eq_false (by omega), Bool.cond_false, AsIf.MathCore.flt_eq f b.1, b.2, decide_eq_false (by omega), Bool.cond_false,
    fle_dec f c.1, c.2, decide_eq_false (by omega), Bool.cond_false, fle_dec f d.1, d.2, decide_eq_true h', Bool.cond_true]

theorem at_upper (f : finite y.hi) (h : 5*2^148 < val y.hi) (h' : val y.hi < 10*2^149) :
    asif_lgamma_pos_df y = upper y (toInt (floorf (fsub y.hi 0x3fc00000#32))) := by
  obtain ⟨a, b, c, d, -⟩ := words
  rw [pos_eq, fle_dec a.1 f, a.2, decide_eq_false (by omega), Bool.cond_false, AsIf.MathCore.flt_eq f b.1, b.2, decide_eq_false (by omega), Bool.cond_false,
    fle_dec f c.1, c.2, decide_eq_false (by omega), Bool.cond_false, fle_dec f d.1, d.2, decide_eq_false (by omega), Bool.cond_false]

theorem at_large (f : finite y.hi) (h : 10*2^149 ≤ val y.hi) :
    asif_lgamma_pos_df y = cond (flt y.hi 0x4b800000#32) (asif_df_add (large y) (rest y)) (large y) := by
  obtain ⟨a, -⟩ := words
  rw [pos_eq, fle_dec a.1 f, a.2, decide_eq_true h, Bool.cond_true]

/-- The number of factors from 5/2 to 10. -/
theorem steps_word {a : AsIf.MathCore.W} (f : finite a) (h : 5*2^148 < val a) (h' : val a < 10*2^149) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 8 ∧ (2*n+3)*2^148 ≤ val a ∧ val a < (2*n+5)*2^148 ∧ toInt (floorf (fsub a 0x3fc00000#32)) = BitVec.ofInt 32 (n:ℤ) := by
  obtain ⟨-, -, c, -⟩ := words
  -- The grid of `a`.
  obtain ⟨m, e, hm, m1, m2, -⟩ := mantissa f
  have hv : val a = (m:ℤ)*2^e := by
    have : ((val a).natAbs : ℤ) = (m:ℤ)*2^e := by rw [hm]; push_cast; ring
    rw [← this]; omega
  have e0 : 127 ≤ e := by
    by_contra q
    have a1 : (2:ℤ)^e ≤ 2^126 := pow_le_pow_right₀ (by norm_num) (by omega)
    have a2 : (m:ℤ)*2^e ≤ 2^24*2^126 := mul_le_mul (by exact_mod_cast m1.le) a1 (by positivity) (by positivity)
    omega
  have e1 : e ≤ 129 := by
    by_contra q
    have m3 : 2^23 ≤ m := by rcases m2 with q | q <;> omega
    have a1 : (2:ℤ)^130 ≤ 2^e := pow_le_pow_right₀ (by norm_num) (by omega)
    have a2 : (2^23:ℤ)*2^130 ≤ (m:ℤ)*2^e := mul_le_mul (by exact_mod_cast m3) a1 (by positivity) (by positivity)
    omega
  have hp : (3:ℤ)*2^148 = 3*2^(148-e)*2^e := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have p : (2:ℤ)^(148-e) ≤ 2^21 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p0 : (0:ℤ) < 2^e := by positivity
  have q0 : (0:ℤ) < 2^(148-e) := by positivity
  have small : ((m:ℤ) - 3*2^(148-e)).natAbs < 2^24 := by
    have : 3*2^(148-e)*2^e ≤ (m:ℤ)*2^e := by rw [← hp, ← hv]; omega
    have := le_of_mul_le_mul_right this p0
    have : (m:ℤ) < 2^24 := by exact_mod_cast m1
    omega
  obtain ⟨fs, es⟩ := fsub_exact f c.1 (by
    rw [c.2, hv, hp, ← Int.sub_mul]
    exact fits_of ((m:ℤ) - 3*2^(148-e)).natAbs e (by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl) small.le (by omega))
  rw [c.2] at es
  obtain ⟨-, -, F⟩ := floor_word fs (by rw [es]; omega)
  rw [es] at F
  refine ⟨((val a - 3*2^148)/2^149).toNat, by omega, by omega, by omega, by omega, ?_⟩
  rw [F]; congr 1; omega

/-! ### Between 0 and 10 -/

theorem word_ok (f : finite w) : Ok ⟨w, 0x00000000#32⟩ ∧ dv ⟨w, 0x00000000#32⟩ = real w := ⟨(word_arg f).ok, (word_arg f).value⟩

theorem val_real {n : ℤ} : real w < n/2^149 ↔ val w < n := by
  unfold real; rw [div_lt_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

theorem word_low (h0 : 0 < real w) (h1 : real w ≤ 1/2) : 0 < w.toNat ∧ w.toNat ≤ 0x3f000000 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have s := (AsIfReal.Softsign.real_sign w).1 h0
  rw [Invsoftplus.real_value s] at h0 h1
  have h0 : 0 < (AsIf.Grid.value AsIf.EFT.Lane.F.n w.toNat : ℝ) := by
    by_contra c
    exact absurd h0 (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp c) T.le))
  have h0 : 0 < AsIf.Grid.value AsIf.EFT.Lane.F.n w.toNat := by exact_mod_cast h0
  rw [div_le_iff₀ T] at h1
  have h1 : AsIf.Grid.value AsIf.EFT.Lane.F.n w.toNat ≤ AsIf.Grid.value AsIf.EFT.Lane.F.n 0x3f000000 := by
    rw [show AsIf.Grid.value AsIf.EFT.Lane.F.n 0x3f000000 = 2^148 by decide +kernel]
    have : ((AsIf.Grid.value AsIf.EFT.Lane.F.n w.toNat : ℕ) : ℝ) ≤ ((2^148 : ℕ) : ℝ) := h1.trans (le_of_eq (by push_cast; norm_num))
    exact_mod_cast this
  refine ⟨Nat.pos_of_ne_zero fun z => ?_, value_le.mp h1⟩
  rw [z, show AsIf.Grid.value AsIf.EFT.Lane.F.n 0 = 0 by decide +kernel] at h0
  exact absurd h0 (lt_irrefl _)

/-- Next to 0, for both signs: the code uses `log |x|` and `log (1+x)`. -/
theorem cost_low (o : Ok t) (b : |dv t| ≤ 1/2) (n : dv t ≠ 0) (hw : real w = |dv t|) (hk : 9 ≤ k)
    (far : 1/2^6 ≤ |dv t| → ∃ L : ℝ, (0 < dv t ∧ L = 152/10 ∨ dv t < 0 ∧ 5005/10000 ≤ 1 + dv t ∧ L = 233/10 ∨ dv t < 0 ∧ L = 309/10) ∧
      L + 8 + 22 * |dv t| ≤ k) (grid : |dv t| < 1/2^6 → |real t.hi| < 1/2^6) : Cost (small t ⟨w, 0x00000000#32⟩) (dv t) 14 k := by
  have p : 0 < |dv t| := abs_pos.mpr n
  obtain ⟨w0, w1⟩ := word_low (by rw [hw]; exact p) (by rw [hw]; exact b)
  have hk : (9:ℝ) ≤ k := by exact_mod_cast hk
  rcases lt_or_ge |real t.hi| (1/2^6) with c | c
  · obtain ⟨i, g⟩ := small_low o c hw w0 w1
    refine Cost.of i ?_
    rw [abs_of_pos (by linarith : 0 < lgam (dv t))]; push_cast; linarith
  · obtain ⟨L, hL, e⟩ := far (not_lt.mp fun q => absurd (grid q) (not_lt.mpr c))
    obtain ⟨i, g⟩ := small_far o b c hw w0 w1 hL
    refine Cost.of i ?_
    rw [abs_of_pos (by linarith : 0 < lgam (dv t))]; push_cast; linarith

theorem size_one (o : Ok t) (b : |dv t| ≤ 1/60) : |lgam (1 + dv t)| ≤ 5/100 := by
  have b' : |dv t| ≤ 1/2+1/2^20 := b.trans (by norm_num)
  have bb := abs_le.mp b
  have q := ln1p_size b'
  have g := lgam_add_one (show 0 < 1 + dv t by linarith [bb.1])
  have m := abs_le.mp (size_two o b').up
  rw [show 1 + dv t + 1 = 2 + dv t by ring] at g
  have e : lgam (1 + dv t) = lgam (2 + dv t) - log (1 + dv t) := by linarith
  have l : -(35/1000) ≤ log (1 + dv t) ∧ log (1 + dv t) ≤ 35/1000 := by
    rcases le_total 0 (dv t) with u | u
    · have := q.1 u; constructor <;> linarith [bb.1, bb.2]
    · have := q.2 u; constructor <;> linarith [bb.1, bb.2]
  rw [e, abs_le]
  constructor <;> norm_num at * <;> linarith [m.1, m.2, l.1, l.2]

/-- From 1/2 to 3/2. -/
theorem cost_middle (h : Arg X y) (l : 2^148 ≤ val y.hi) (u : val y.hi ≤ 3*2^148) (lo : 1/2^25 ≤ |X - 1|) {L : ℝ}
    (hL : 0 < X - 1 ∧ L = 152/10 ∨ X - 1 < 0 ∧ 5005/10000 ≤ X ∧ L = 233/10 ∨ X - 1 < 0 ∧ L = 309/10) (hk : L + 15 * |X - 1| ≤ k) :
    Cost (asif_lgamma_pos_df y) X 0 k := by
  obtain ⟨-, -, -, -, a, -⟩ := words
  obtain ⟨o, d⟩ := moved h (n := 1) a.1 a.2 l (by omega) (by omega) (by omega)
  rw [Int.cast_one] at d
  rw [at_middle h.ok.hi l u]
  generalize asif_df_add_f y (fneg 0x3f800000#32) = t at *
  have e : X = 1 + dv t := by rw [d]; ring
  have b : |dv t| ≤ 1/2+1/2^20 := by
    have T : (0:ℝ) < 2^149 := by positivity
    have n := h.near
    have r0 : 1/2 ≤ real y.hi := by
      unfold real; rw [le_div_iff₀ T]
      have : ((2^148 : ℤ) : ℝ) ≤ val y.hi := by exact_mod_cast l
      push_cast at this; norm_num at this ⊢; linarith
    have r1 : real y.hi ≤ 3/2 := by
      unfold real; rw [div_le_iff₀ T]
      have : (val y.hi : ℝ) ≤ ((3*2^148 : ℤ) : ℝ) := by exact_mod_cast u
      push_cast at this; norm_num at this ⊢; linarith
    rw [abs_of_pos (by linarith : 0 < real y.hi)] at n
    replace n := abs_le.mp n
    rw [d, abs_le]; constructor <;> norm_num at * <;> linarith [n.1, n.2]
  rcases lt_or_ge |real t.hi| (1/2^6) with c | c
  · have i := middle_low o c (by rw [d]; exact lo)
    rw [← e] at i
    have p := (Rsqrt1p.ok_parts o).2.1
    have s := size_one o (by norm_num [-abs_nonneg] at p c ⊢; linarith)
    rw [← e] at s
    have L0 : 15 ≤ L := by rcases hL with h | h | h <;> linarith [h.2]
    refine (Cost.of (E := 53 * |lgam X|) (by rw [show 53 * |lgam X| / 2^48 = 53/2^48 * |lgam X| by ring]; exact i) ?_)
    have := abs_nonneg (X - 1)
    push_cast; linarith
  · have i := middle_far o b c (L := L) (by rw [← e, d]; exact hL)
    rw [← e] at i
    refine Cost.of i ?_
    rw [d]; push_cast; linarith

/-- Next to 1. -/
theorem cost_one (h : Arg X y) (lo : 1/2^25 ≤ |X - 1|) (hi : |X - 1| ≤ 1/2^6 - 1/2^24) : Cost (asif_lgamma_pos_df y) X 53 0 := by
  obtain ⟨-, -, -, -, a, -⟩ := words
  have T : (0:ℝ) < 2^149 := by positivity
  have b := abs_le.mp hi
  have n := abs_le.mp h.near
  have p : 0 < real y.hi := by
    by_contra c
    rw [abs_of_nonpos (not_lt.mp c)] at n
    norm_num at *; linarith [n.1, n.2]
  rw [abs_of_pos p] at n
  have l : 2^148 ≤ val y.hi := by
    have : 1/2 ≤ real y.hi := by norm_num at *; linarith [n.1, n.2]
    unfold real at this; rw [le_div_iff₀ T] at this
    have : ((2^148 : ℤ) : ℝ) ≤ val y.hi := le_trans (le_of_eq (by push_cast; norm_num)) this
    exact_mod_cast this
  have u : val y.hi ≤ 3*2^148 := by
    have : real y.hi ≤ 3/2 := by norm_num at *; linarith [n.1, n.2]
    unfold real at this; rw [div_le_iff₀ T] at this
    have : (val y.hi : ℝ) ≤ ((3*2^148 : ℤ) : ℝ) := this.trans (le_of_eq (by push_cast; norm_num))
    exact_mod_cast this
  obtain ⟨o, d⟩ := moved h (n := 1) a.1 a.2 l (by omega) (by omega) (by omega)
  rw [Int.cast_one] at d
  rw [at_middle h.ok.hi l u]
  generalize asif_df_add_f y (fneg 0x3f800000#32) = t at *
  have p := (Rsqrt1p.ok_parts o).1
  have i := middle_low o (by rw [d] at p; norm_num [-abs_nonneg] at *; linarith) (by rw [d]; exact lo)
  rw [d, show 1 + (X - 1) = X by ring] at i
  refine Cost.of (E := 53 * |lgam X|) (by rw [show 53 * |lgam X| / 2^48 = 53/2^48 * |lgam X| by ring]; exact i) ?_
  push_cast; linarith

/-- From 3/2 to 5/2. -/
theorem cost_two (h : Arg X y) (l : 3*2^148 < val y.hi) (u : val y.hi ≤ 5*2^148) (lo : 1/2^25 ≤ |X - 2|) : Cost (asif_lgamma_pos_df y) X 26 0 ∧ |lgam X| ≤ 1 := by
  obtain ⟨-, -, -, -, -, a⟩ := words
  obtain ⟨o, d⟩ := moved h (n := 2) a.1 a.2 (by omega) (by omega) (by omega) (by omega)
  rw [Int.cast_ofNat] at d
  rw [at_two h.ok.hi l u]
  generalize asif_df_add_f y (fneg 0x40000000#32) = t at *
  have b : |dv t| ≤ 1/2+1/2^20 := by
    have T : (0:ℝ) < 2^149 := by positivity
    have n := h.near
    have r0 : 3/2 ≤ real y.hi := by
      unfold real; rw [le_div_iff₀ T]
      have : ((3*2^148 : ℤ) : ℝ) ≤ val y.hi := by exact_mod_cast l.le
      push_cast at this; norm_num at this ⊢; linarith
    have r1 : real y.hi ≤ 5/2 := by
      unfold real; rw [div_le_iff₀ T]
      have : (val y.hi : ℝ) ≤ ((5*2^148 : ℤ) : ℝ) := by exact_mod_cast u
      push_cast at this; norm_num at this ⊢; linarith
    rw [abs_of_pos (by linarith : 0 < real y.hi)] at n
    replace n := abs_le.mp n
    rw [d, abs_le]; constructor <;> norm_num at * <;> linarith [n.1, n.2]
  have z := (size_two o b).up
  have i := near_two o b (by rw [d]; exact lo)
  rw [d, show 2 + (X - 2) = X by ring] at i z
  rw [d] at b
  refine ⟨Cost.of (E := 26 * |lgam X|) (by rw [show 26 * |lgam X| / 2^48 = 26/2^48 * |lgam X| by ring]; exact i) (by push_cast; linarith), z.trans ?_⟩
  norm_num [-abs_nonneg] at b ⊢; linarith

/-- From 5/2 to 10. -/
theorem cost_upper (h : Arg X y) (l : 5*2^148 < val y.hi) (l' : val y.hi < 10*2^149) {n : ℕ} (u : val y.hi < (2*n+5)*2^148)
    (hk : 603/100*n + 22 ≤ (k:ℝ)) : Cost (asif_lgamma_pos_df y) X 14 k ∧ 1/25 ≤ lgam X := by
  obtain ⟨m, m1, m8, ml, mu, e⟩ := steps_word h.ok.hi l l'
  rw [at_upper h.ok.hi l l', e]
  obtain ⟨i, g⟩ := upper_near h m1 m8 ml mu
  have mn : m ≤ n := by omega
  have mn : (m:ℝ) ≤ n := by exact_mod_cast mn
  refine ⟨Cost.of i ?_, g⟩
  rw [abs_of_pos (by linarith)]; push_cast; linarith

/-! ### From 10 on -/

/-- The function is at least `x*(log x - 1.032)`. -/
theorem large_ratio (h : 9999/1000 ≤ X) : X*(log X - 1032/1000) ≤ lgam X := by
  have p : 0 < X := by linarith
  have s := abs_le.mp (ser_small (x := X) (by linarith))
  have r := root_size
  have t : 1/(11*X) ≤ 1/100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have a := Real.log_le_sub_one_of_pos (show 0 < X/17 by positivity)
  have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 17/16 by norm_num)
  rw [Real.log_div p.ne' (by norm_num)] at a
  rw [Real.log_div (by norm_num) (by norm_num), show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at b
  have c := Real.log_two_lt_d9
  push_cast at b
  have e : (X - 1/2)*log X = X*log X - log X/2 := by ring
  rw [e] at s
  rw [mul_sub]
  linarith [s.1]

theorem cost_large (h : Arg X y) (l : 10*2^149 ≤ val y.hi) (u : val y.hi < 2^70*2^149) {q : ℝ} (hq : q ≤ log X) (hs : 28 ≤ (s:ℝ))
    (e : 30 ≤ (s-28)*(q - 1032/1000)) : Cost (asif_lgamma_pos_df y) X s 0 ∧ 1/25 ≤ lgam X := by
  obtain ⟨-, X0, X1, L0, L1⟩ := large_sum h l u
  obtain ⟨i, g⟩ := large_near h l u
  rw [at_large h.ok.hi l]
  have r := large_ratio X0
  have s0 : 0 ≤ (s:ℝ)-28 := by linarith
  have p : 0 < X := by linarith
  have m : 30*X ≤ (s-28)*lgam X := by
    calc 30*X ≤ (s-28)*(q - 1032/1000)*X := by gcongr
      _ ≤ (s-28)*(log X - 1032/1000)*X := by gcongr
      _ = (s-28)*(X*(log X - 1032/1000)) := by ring
      _ ≤ _ := by gcongr
  refine ⟨Cost.of i ?_, by linarith⟩
  rw [abs_of_pos (by linarith)]; push_cast; linarith

/-- The logarithm from a power of 2 on. -/
theorem log_from {n : ℕ} (h : 2^n ≤ X) : 6931/10000*(n:ℝ) ≤ log X := by
  have a := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at a
  have b := Real.log_two_gt_d9
  have : (0:ℝ) ≤ n := by positivity
  have : (6931/10000:ℝ)*n ≤ n*log 2 := by rw [mul_comm]; gcongr; linarith
  linarith

theorem cost_top (f : finite x) (x0 : 2^70 ≤ real x) (x1 : real x ≤ 2^122) (top : lgam (real x) ≤ (1 - 1/2^19)*2^128) :
    Cost (asif_lgamma_pos_df ⟨x, 0x00000000#32⟩) (real x) 28 0 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 2^70*2^149 ≤ val x := by
    unfold real at x0; rw [le_div_iff₀ T] at x0
    exact_mod_cast x0
  have b : finite 0x4b800000#32 ∧ val 0x4b800000#32 = 2^24*2^149 := by unfold finite; decide +kernel
  obtain ⟨i, g⟩ := large_top f x0 x1 top
  rw [at_large f (by dsimp only; omega), AsIf.MathCore.flt_eq f b.1, b.2, decide_eq_false (by omega), Bool.cond_false]
  refine Cost.of (E := 28*lgam (real x)) (by rw [show 28*lgam (real x)/2^48 = 28/2^48*lgam (real x) by ring]; exact i) ?_
  have : (0:ℝ) < 2^70 := by positivity
  rw [abs_of_pos (by linarith)]; push_cast; linarith

/-! ### Below `-1/2` -/

/-- The error below `-1/2` from the one above 3/2. -/
theorem cost_left (f : finite x) (a0 : 1/2 ≤ -real x) (a1 : -real x < 2^23) (ni : ∀ n : ℤ, -real x ≠ n)
    (h : Cost (asif_lgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x))) (1 + -real x) s k) (hs : s ≤ 60) (hk : (k:ℝ) ≤ 2^19 * |lgam (1 + -real x)|)
    (top : |lgam (1 + -real x)| ≤ 2^40) :
    finite (AsIf.Lgamma.left x).hi ∧ finite (AsIf.Lgamma.left x).lo ∧
      |dv (AsIf.Lgamma.left x) - lgam (real x)| ≤ (58*gap (-real x) + (s+4)*|lgam (1 + -real x)| + (k+1))/2^48 := by
  have q := abs_nonneg (lgam (1 + -real x))
  have hs : (s:ℝ) ≤ 60 := by exact_mod_cast hs
  have hs' : (s:ℝ)*|lgam (1 + -real x)| ≤ 60*|lgam (1 + -real x)| := by gcongr
  obtain ⟨f1, f2, e⟩ := left_near f a0 a1 ni h (by linarith) top
  exact ⟨f1, f2, e.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

end AsIfReal.Lgamma
