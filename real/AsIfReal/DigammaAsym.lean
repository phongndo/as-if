import AsIfReal.DigammaRoot
import AsIfReal.DigammaLog

/-! The error of `asif_digamma_ge1_df` from 10 on: a logarithm and a series. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma (lossTop gapTop)
open AsIfReal.Trigamma (pair_const pair_one lit)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r x : DF} {X w W0 τ γ e g E : ℝ} {a b t c : W}

/-! ### Minus one half of a pair -/

theorem minus_half : finite (fneg 0x3f000000#32) ∧ val (fneg 0x3f000000#32) = -2^148 := by unfold finite; decide +kernel

/-- Halving a word is exact, except for the smallest odd ones. -/
theorem half_word' (f : finite a) : finite (fmul (fneg 0x3f000000#32) a) ∧ 2*(val (fmul (fneg 0x3f000000#32) a)).natAbs ≤ (val a).natAbs + 3 ∧
    (2*val (fmul (fneg 0x3f000000#32) a) + val a).natAbs ≤ 3 ∧ (2^24 ≤ (val a).natAbs → 2*val (fmul (fneg 0x3f000000#32) a) = -val a) := by
  by_cases even : ∃ c : ℤ, val a = 2*c
  · obtain ⟨c, hc⟩ := even
    have fc : Fits F (-c) := by
      obtain ⟨k, k1, k2⟩ := fits_half f hc
      exact ⟨k, k1, by rw [k2, Int.natAbs_neg]⟩
    obtain ⟨g, v⟩ : finite (fmul (fneg 0x3f000000#32) a) ∧ val (fmul (fneg 0x3f000000#32) a) = -c :=
      EFT.Lane.mul_exact minus_half.1 f (by rw [minus_half.2, hc]; ring) fc
    rw [v, hc]
    exact ⟨g, by omega, by omega, fun _ => by ring⟩
  · obtain ⟨m, s, e, m1, k, -⟩ := mantissa f
    have s0 : s = 0 := by
      by_contra n
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero n
      rw [pow_succ] at e
      obtain ⟨q, hq⟩ : ∃ q, q = m*2^s' := ⟨_, rfl⟩
      rw [← mul_assoc, ← hq] at e
      exact even ⟨val a/2, by omega⟩
    subst s0
    rw [pow_zero, mul_one] at e
    have T : (0:ℝ) < 2^149 := by positivity
    have small : |real a| ≤ 1/2^125 := by
      unfold real; rw [abs_div, abs_int, abs_of_pos T, div_le_iff₀ T, e]
      have : (m:ℝ) ≤ 2^24 := by exact_mod_cast m1.le
      refine this.trans (by norm_num)
    have rh : real (fneg 0x3f000000#32) = -1/2 := by unfold real; rw [minus_half.2]; push_cast; norm_num
    obtain ⟨g, v⟩ := mul_real minus_half.1 f (by
      rw [rh, abs_mul]; norm_num [abs_div, -abs_nonneg] at *; linarith)
    rw [rh] at v
    have v2 : |2*(val (fmul (fneg 0x3f000000#32) a) : ℝ) + val a| < 4 := by
      have p : |-1/2*real a| ≤ 1/2^126 := by
        rw [abs_mul]; norm_num [abs_div, -abs_nonneg] at *; linarith
      have q : |real (fmul (fneg 0x3f000000#32) a) - -1/2*real a| < 4/2^150 := by
        refine lt_of_le_of_lt v ?_
        have := mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 8388609/2^47)
        refine lt_of_le_of_lt (add_le_add_left this _) (by norm_num)
      have s : 2*(val (fmul (fneg 0x3f000000#32) a) : ℝ) + val a = (real (fmul (fneg 0x3f000000#32) a) - -1/2*real a)*2^150 := by
        unfold real; field_simp; ring
      rw [s, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^150)]
      calc _ < 4/2^150*(2:ℝ)^150 := mul_lt_mul_of_pos_right q (by positivity)
        _ = 4 := by norm_num
    have v3 : |2*val (fmul (fneg 0x3f000000#32) a) + val a| < 4 := by exact_mod_cast v2
    rw [Int.abs_eq_natAbs] at v3
    exact ⟨g, by omega, by omega, fun h => by omega⟩

theorem half_pair (o : Ok r) (big : 1/2^60 ≤ |real r.hi|) :
    Ok ⟨fmul (fneg 0x3f000000#32) r.hi, fmul (fneg 0x3f000000#32) r.lo⟩ ∧
      |dv ⟨fmul (fneg 0x3f000000#32) r.hi, fmul (fneg 0x3f000000#32) r.lo⟩ - -(dv r/2)| ≤ 1/2^148 := by
  obtain ⟨f1, -, -, e1⟩ := half_word' o.hi
  obtain ⟨f2, s2, e2, x2⟩ := half_word' o.lo
  have l := low_nat o
  have T : (0:ℝ) < 2^149 := by positivity
  have B : 2^89 ≤ (val r.hi).natAbs := by
    refine le_nat.mp (le_trans (le_of_eq ?_) big); push_cast; norm_num
  have e1 := e1 (by omega)
  refine ⟨⟨f1, f2, natAbs_real ?_⟩, ?_⟩
  · dsimp only
    by_cases c : 2^24 ≤ (val r.lo).natAbs
    · have := x2 c; omega
    · omega
  have s : dv ⟨fmul (fneg 0x3f000000#32) r.hi, fmul (fneg 0x3f000000#32) r.lo⟩ - -(dv r/2) =
      ((2*val (fmul (fneg 0x3f000000#32) r.lo) + val r.lo : ℤ) : ℝ)/2^150 := by
    have e1 : (val (fmul (fneg 0x3f000000#32) r.hi) : ℝ) = -val r.hi/2 := by
      have : 2*(val (fmul (fneg 0x3f000000#32) r.hi) : ℝ) = -val r.hi := by exact_mod_cast e1
      linarith
    unfold dv real; dsimp only; rw [e1]; push_cast; field_simp; ring
  rw [s, abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^150)]
  have : ((2*val (fmul (fneg 0x3f000000#32) r.lo) + val r.lo).natAbs : ℝ) ≤ 3 := by exact_mod_cast e2
  calc _ ≤ (3:ℝ)/2^150 := by gcongr
    _ ≤ _ := by norm_num

/-! ### The series -/

/-- `c + w*t` in one rounding, for small numbers. -/
theorem fma_small (fw : finite a) (ft : finite t) (fc : finite c) (hw : |real a - W0| ≤ W0/2^23) (w0 : 0 < W0)
    (w1 : W0 ≤ 1/98) (ht : |real t - τ| ≤ e) (hc : |real c - γ| ≤ g) (T : |τ| ≤ 1/10) (G : |γ| ≤ 1/40) (e1 : e ≤ 1/2^20)
    (g1 : g ≤ 1/2^20) (hE : g + e/97 + |γ|/2^23 + 1/2^32 ≤ E) :
    finite (fmaf a t c) ∧ |real (fmaf a t c) - (γ + W0*τ)| ≤ E := by
  have e0 := (abs_nonneg _).trans ht
  have g0 := (abs_nonneg _).trans hc
  have q : |real a*real t - W0*τ| ≤ e/97 + 1/98/2^23*(11/100) := by
    have s : real a*real t - W0*τ = (real a - W0)*real t + W0*(real t - τ) := by ring
    have a1 := abs_add_le ((real a - W0)*real t) (W0*(real t - τ))
    have b : |real t| ≤ 1/10 + e := by have := abs_near ht; linarith
    have m1 : |(real a - W0)*real t| ≤ 1/98/2^23*(11/100) := by
      rw [abs_mul]
      calc |real a - W0| * |real t| ≤ W0/2^23*(1/10+e) := by gcongr
        _ ≤ 1/98/2^23*(11/100) := by gcongr; norm_num at *; linarith
    have m2 : |W0*(real t - τ)| ≤ 1/98*e := by
      rw [abs_mul, abs_of_pos w0]
      calc W0 * |real t - τ| ≤ W0*e := by gcongr
        _ ≤ _ := by gcongr
    rw [s]; linarith
  have q2 : |real a*real t + real c - (γ + W0*τ)| ≤ e/97 + 1/98/2^23*(11/100) + g := by
    have a1 := abs_add_le (real a*real t - W0*τ) (real c - γ)
    rw [show real a*real t + real c - (γ + W0*τ) = real a*real t - W0*τ + (real c - γ) by ring]; linarith
  have q3 : |γ + W0*τ| ≤ |γ| + 1/980 := by
    have a1 := abs_add_le γ (W0*τ)
    have b : |W0*τ| ≤ 1/98*(1/10) := by rw [abs_mul, abs_of_pos w0]; gcongr
    linarith
  have q4 := abs_near q2
  obtain ⟨f, m⟩ := fma_real fw ft fc (by norm_num at *; linarith)
  refine ⟨f, ?_⟩
  have a1 := abs_add_le (real (fmaf a t c) - (real a*real t + real c)) (real a*real t + real c - (γ + W0*τ))
  rw [sub_add_sub_cancel] at a1
  norm_num at *; linarith [abs_nonneg γ]

/-- A quotient of two words with integer values. -/
theorem quot (fa : finite a) (fb : finite b) {m n : ℤ} {y : ℝ} (ha : real a = m) (hb : real b = n) (n0 : 0 < n) (hy : (m:ℝ)/n = y)
    (small : |y| ≤ 1/10) (hE : 1/2^23 * |y| + 1/2^149 ≤ E) : finite (fdiv a b) ∧ |real (fdiv a b) - y| ≤ E := by
  have N : (0:ℝ) < n := by exact_mod_cast n0
  have aN : |(n:ℝ)| = n := abs_of_pos N
  have em : (m:ℝ) = n*y := by rw [← hy]; field_simp
  have hm : |(m:ℝ)| ≤ n*2^100 := by
    rw [em, abs_mul, aN]; gcongr; exact small.trans (by norm_num)
  obtain ⟨f, e⟩ := div_real fa fb (by rw [hb]; exact N.ne') (by rw [ha, hb, aN]; exact hm)
  refine ⟨f, ?_⟩
  rw [ha, hb, aN] at e
  have k : |real (fdiv a b) - y| ≤ 1/2^24 * |real (fdiv a b)| + 1/2^150 := by
    have : (n:ℝ)*real (fdiv a b) - m = n*(real (fdiv a b) - y) := by rw [em]; ring
    rw [this, abs_mul, aN] at e
    exact le_of_mul_le_mul_left e N
  have t := abs_near k
  have := abs_nonneg y
  norm_num [-abs_nonneg] at *; linarith

theorem const_words : (finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1) ∧ (finite (fneg 0x3f800000#32) ∧ real (fneg 0x3f800000#32) = -1) ∧
    (finite 0x41400000#32 ∧ real 0x41400000#32 = 12) ∧ (finite 0x442cc000#32 ∧ real 0x442cc000#32 = 691) ∧
    (finite 0x46fff000#32 ∧ real 0x46fff000#32 = 32760) ∧ (finite 0x43040000#32 ∧ real 0x43040000#32 = 132) ∧
    (finite 0x43700000#32 ∧ real 0x43700000#32 = 240) ∧ (finite 0x437c0000#32 ∧ real 0x437c0000#32 = 252) := by
  have f : (finite 0x3f800000#32 ∧ val 0x3f800000#32 = 1*2^149) ∧ (finite (fneg 0x3f800000#32) ∧ val (fneg 0x3f800000#32) = -1*2^149) ∧
    (finite 0x41400000#32 ∧ val 0x41400000#32 = 12*2^149) ∧ (finite 0x442cc000#32 ∧ val 0x442cc000#32 = 691*2^149) ∧
    (finite 0x46fff000#32 ∧ val 0x46fff000#32 = 32760*2^149) ∧ (finite 0x43040000#32 ∧ val 0x43040000#32 = 132*2^149) ∧
    (finite 0x43700000#32 ∧ val 0x43700000#32 = 240*2^149) ∧ (finite 0x437c0000#32 ∧ val 0x437c0000#32 = 252*2^149) := by
    unfold finite; decide +kernel
  obtain ⟨a, b, c, d, e, g, h, i⟩ := f
  refine ⟨⟨a.1, ?_⟩, ⟨b.1, ?_⟩, ⟨c.1, ?_⟩, ⟨d.1, ?_⟩, ⟨e.1, ?_⟩, ⟨g.1, ?_⟩, ⟨h.1, ?_⟩, ⟨i.1, ?_⟩⟩
  · simpa using real_of (n := 1) a.2
  · simpa using real_of (n := -1) b.2
  · simpa using real_of (n := 12) c.2
  · simpa using real_of (n := 691) d.2
  · simpa using real_of (n := 32760) e.2
  · simpa using real_of (n := 132) g.2
  · simpa using real_of (n := 240) h.2
  · simpa using real_of (n := 252) i.2

theorem pair_12 : Is ⟨0xbdaaaaab#32, 0x312aaaab#32⟩ (-1/12) (1/2^53) := by
  have := pair_const (h := 0xbdaaaaab#32) (l := 0x312aaaab#32) (y := -1/12) (e := 1/2^53) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at this; exact this

/-- The low word of the code is `-2.4835e-10`, where `1/120` needs `-4.3462e-10`. -/
theorem pair_120 : Is ⟨0x3c088889#32, 0xaf888889#32⟩ (1/120) (19/10^11) := by
  have := pair_const (h := 0x3c088889#32) (l := 0xaf888889#32) (y := 1/120) (e := 19/10^11) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  push_cast at this; exact this

/-- The polynomial in one precision. -/
def single (s : DF) : W :=
  fmaf s.hi (fmaf s.hi (fmaf s.hi (fmaf s.hi (fdiv (fneg 0x3f800000#32) 0x41400000#32) (fdiv 0x442cc000#32 0x46fff000#32))
    (fdiv (fneg 0x3f800000#32) 0x43040000#32)) (fdiv 0x3f800000#32 0x43700000#32)) (fdiv (fneg 0x3f800000#32) 0x437c0000#32)

/-- The terms after `1/x^2`. -/
def series (s : DF) : DF := asif_df_mul (asif_df_add ⟨0xbdaaaaab#32, 0x312aaaab#32⟩
  (asif_df_mul (asif_df_add ⟨0x3c088889#32, 0xaf888889#32⟩ (asif_df_mul_f s (single s))) s)) s

theorem single_near {s : DF} (h : Is s W0 e) (w0 : 0 < W0) (w1 : W0 ≤ 1/98) (e1 : e ≤ W0/2^40) :
    finite (single s) ∧ |real (single s) - (-1/252 + W0*(1/240 + W0*(-1/132 + W0*(691/32760 + W0*(-1/12)))))| ≤ 12/10^10 := by
  have hw : |real s.hi - W0| ≤ W0/2^23 := by
    have m := h.1.small
    have n := h.2
    have a1 := abs_add_le (dv s - W0) (-real s.lo)
    rw [abs_neg, show dv s - W0 + -real s.lo = real s.hi - W0 by unfold dv; ring] at a1
    have a2 := abs_near (le_refl |real s.hi - W0|)
    rw [abs_of_pos w0] at a2
    linarith
  obtain ⟨c1, cm, c12, c691, c327, c132, c240, c252⟩ := const_words
  obtain ⟨f5, m5⟩ := quot (E := 1/10^8) (m := -1) (n := 12) (y := -1/12) cm.1 c12.1 (by simpa using cm.2) (by simpa using c12.2)
    (by norm_num) (by norm_num) (by norm_num [abs_div]) (by norm_num [abs_div])
  obtain ⟨g4, n4⟩ := quot (E := 26/10^10) (m := 691) (n := 32760) (y := 691/32760) c691.1 c327.1 (by simpa using c691.2)
    (by simpa using c327.2) (by norm_num) (by norm_num) (by norm_num [abs_div]) (by norm_num [abs_div])
  obtain ⟨g3, n3⟩ := quot (E := 91/10^11) (m := -1) (n := 132) (y := -1/132) cm.1 c132.1 (by simpa using cm.2)
    (by simpa using c132.2) (by norm_num) (by norm_num) (by norm_num [abs_div]) (by norm_num [abs_div])
  obtain ⟨g2, n2⟩ := quot (E := 5/10^10) (m := 1) (n := 240) (y := 1/240) c1.1 c240.1 (by simpa using c1.2)
    (by simpa using c240.2) (by norm_num) (by norm_num) (by norm_num [abs_div]) (by norm_num [abs_div])
  obtain ⟨g1, n1⟩ := quot (E := 48/10^11) (m := -1) (n := 252) (y := -1/252) cm.1 c252.1 (by simpa using cm.2)
    (by simpa using c252.2) (by norm_num) (by norm_num) (by norm_num [abs_div]) (by norm_num [abs_div])
  have aw : |W0| = W0 := abs_of_pos w0
  have prod {τ c : ℝ} (t : |τ| ≤ c) (c0 : 0 ≤ c) : |W0*τ| ≤ 1/98*c := by
    rw [abs_mul, aw]; exact mul_le_mul w1 t (abs_nonneg _) (by norm_num)
  obtain ⟨f4, m4⟩ := fma_small (E := 6/10^9) h.1.hi f5 g4 hw w0 w1 m5 n4 (by norm_num [abs_div]) (by norm_num [abs_div])
    (by norm_num) (by norm_num) (by norm_num [abs_div])
  have p4 := abs_le.mp (prod (τ := -1/12) (c := 1/12) (by norm_num [abs_div]) (by norm_num))
  have t4 : |691/32760 + W0*(-1/12)| ≤ 1/40 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  obtain ⟨f3, m3⟩ := fma_small (E := 22/10^10) h.1.hi f4 g3 hw w0 w1 m4 n3 (by linarith) (by norm_num [abs_div])
    (by norm_num) (by norm_num) (by norm_num [abs_div])
  have p3 := abs_le.mp (prod t4 (by norm_num))
  have t3 : |-1/132 + W0*(691/32760 + W0*(-1/12))| ≤ 1/40 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  obtain ⟨f2, m2⟩ := fma_small (E := 13/10^10) h.1.hi f3 g2 hw w0 w1 m3 n2 (by linarith) (by norm_num [abs_div])
    (by norm_num) (by norm_num) (by norm_num [abs_div])
  have p2 := abs_le.mp (prod t3 (by norm_num))
  have t2 : |1/240 + W0*(-1/132 + W0*(691/32760 + W0*(-1/12)))| ≤ 1/40 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  exact fma_small h.1.hi f2 g1 hw w0 w1 m2 n1 (by linarith) (by norm_num [abs_div]) (by norm_num) (by norm_num) (by norm_num [abs_div])

/-- The value of the last factor. -/
noncomputable def rowOf (W : ℝ) : ℝ := -1/252 + W*(1/240 + W*(-1/132 + W*(691/32760 + W*(-1/12))))

theorem rowOf_size (w0 : 0 < W0) (w1 : W0 ≤ 1/98) : -4/1000 ≤ rowOf W0 ∧ rowOf W0 ≤ -39/10000 := by
  unfold rowOf
  have a1 : 0 ≤ 691/32760 + W0*(-1/12) ∧ 691/32760 + W0*(-1/12) ≤ 22/1000 := by constructor <;> linarith
  generalize 691/32760 + W0*(-1/12) = t1 at *
  have a2 : -1/132 ≤ -1/132 + W0*t1 ∧ -1/132 + W0*t1 ≤ 0 := by constructor <;> nlinarith
  generalize -1/132 + W0*t1 = t2 at *
  have a3 : 0 ≤ 1/240 + W0*t2 ∧ 1/240 + W0*t2 ≤ 1/240 := by constructor <;> nlinarith
  generalize 1/240 + W0*t2 = t3 at *
  constructor <;> nlinarith

theorem series_near {S : DF} (i2 : Is S W0 (203/10/2^48*W0)) (w2 : 1/2^50 ≤ W0) (w1 : W0 ≤ 1/98) :
    Is (series S) (W0*(-1/12 + W0*(1/120 + W0*rowOf W0))) (16/10^14*W0 + 193/10^12*(W0*W0)) := by
  have w0 : 0 < W0 := lt_of_lt_of_le (by positivity) w2
  have aw : |W0| = W0 := abs_of_pos w0
  obtain ⟨fq, eq⟩ := single_near i2 w0 w1 (by norm_num at *; linarith)
  obtain ⟨V0, V1⟩ := rowOf_size w0 w1
  change |real (single S) - rowOf W0| ≤ _ at eq
  generalize rowOf W0 = V at *
  unfold series
  generalize single S = q at *
  have eq' := abs_le.mp eq
  have aq : |real q| = -real q := abs_of_neg (by linarith)
  have small : 203/10/2^48*W0 ≤ |W0|/2^20 := by rw [aw]; norm_num at *; linarith
  have q1 : W0*(389/100000) ≤ W0*(-real q) := mul_le_mul_of_nonneg_left (by linarith) w0.le
  have q2 : W0*(-real q) ≤ W0*(401/100000) := mul_le_mul_of_nonneg_left (by linarith) w0.le
  have i3 := i2.mulf (E := 1/10^14*W0) fq small (by rw [aw, aq]; norm_num at *; linarith) (by rw [aw, aq]; norm_num at *; linarith) (by
    rw [aw, aq]
    have : 203/10/2^48*W0*(-real q) = 203/10/2^48*(W0*(-real q)) := by ring
    rw [this]; norm_num at *; linarith)
  have i3 : Is (asif_df_mul_f S q) (W0*V) (14/10^10*W0) := by
    refine ⟨i3.1, ?_⟩
    have t := abs_add_le (dv (asif_df_mul_f S q) - W0*real q) (W0*(real q - V))
    rw [show dv (asif_df_mul_f S q) - W0*real q + W0*(real q - V) = dv (asif_df_mul_f S q) - W0*V by ring] at t
    have m : |W0*(real q - V)| ≤ W0*(13/10^10) := by rw [abs_mul, aw]; gcongr; linarith
    have := i3.2
    norm_num [-abs_nonneg] at *; linarith
  generalize asif_df_mul_f S q = A at *
  have v1 : W0*V ≤ W0*(-39/10000) := mul_le_mul_of_nonneg_left V1 w0.le
  have v2 : W0*(-4/1000) ≤ W0*V := mul_le_mul_of_nonneg_left V0 w0.le
  have av : |W0*V| = -(W0*V) := abs_of_neg (by linarith)
  have c120 : |(1/120:ℝ)| = 1/120 := abs_of_pos (by norm_num)
  have a1 : |1/120 + W0*V| = 1/120 + W0*V := abs_of_pos (by linarith)
  have i4 := pair_120.add (E := 14/10^10*W0 + 191/10^12) i3 (by rw [c120]; norm_num) (by rw [av]; norm_num at *; linarith)
    (by rw [a1, c120, av]; linarith) (by rw [c120, av]; linarith) (by rw [a1, c120, av]; norm_num at *; linarith)
  have U0 : 82/10000 ≤ 1/120 + W0*V := by linarith
  have U1 : 1/120 + W0*V ≤ 84/10000 := by linarith
  generalize asif_df_add ⟨0x3c088889#32, 0xaf888889#32⟩ A = B at *
  generalize 1/120 + W0*V = U at *
  have aU : |U| = U := abs_of_pos (by linarith)
  have sq : W0*W0 ≤ 1/98*W0 := by gcongr
  have sq0 : 0 ≤ W0*W0 := by positivity
  have u1 : W0*(82/10000) ≤ W0*U := mul_le_mul_of_nonneg_left U0 w0.le
  have u2 : W0*U ≤ W0*(84/10000) := mul_le_mul_of_nonneg_left U1 w0.le
  have i5 := i4.mul (E := 141/10^11*(W0*W0) + 192/10^12*W0) i2 (by rw [aU]; norm_num at *; linarith) small
    (by rw [aU, aw]; norm_num at *; linarith) (by rw [aU, aw]; norm_num at *; linarith) (by
      rw [aU, aw]
      have : (14/10^10*W0 + 191/10^12)*W0 + 203/10/2^48*W0*U = 14/10^10*(W0*W0) + 191/10^12*W0 + 203/10/2^48*(W0*U) := by ring
      rw [this, mul_comm U W0]; norm_num at *; linarith)
  rw [mul_comm U] at i5
  generalize asif_df_mul B S = C at *
  have aWU : |W0*U| = W0*U := abs_of_pos (by linarith)
  have c12 : |(-1/12:ℝ)| = 1/12 := by norm_num [abs_div]
  have a2 : |-1/12 + W0*U| = -(-1/12 + W0*U) := abs_of_neg (by linarith)
  have i6 := pair_12.add (E := 141/10^11*(W0*W0) + 192/10^12*W0 + 13/10^16) i5 (by rw [c12]; norm_num) (by rw [aWU]; norm_num at *; linarith)
    (by rw [a2, c12, aWU]; linarith) (by rw [c12, aWU]; linarith) (by rw [a2, c12, aWU]; norm_num at *; linarith)
  have R0 : -1/12 ≤ -1/12 + W0*U := by linarith
  have R1 : -1/12 + W0*U ≤ -83/1000 := by linarith
  generalize asif_df_add ⟨0xbdaaaaab#32, 0x312aaaab#32⟩ C = D at *
  generalize -1/12 + W0*U = R at *
  have aR : |R| = -R := abs_of_neg (by linarith)
  have r1 : W0*(83/1000) ≤ W0*(-R) := mul_le_mul_of_nonneg_left (by linarith) w0.le
  have r2 : W0*(-R) ≤ W0*(1/12) := mul_le_mul_of_nonneg_left (by linarith) w0.le
  have cube : W0*W0*W0 ≤ 1/98*(1/98*W0) := by
    calc W0*W0*W0 ≤ 1/98*W0*W0 := by gcongr
      _ = 1/98*(W0*W0) := by ring
      _ ≤ _ := by gcongr
  have i7 := i6.mul (E := 16/10^14*W0 + 193/10^12*(W0*W0)) i2 (by rw [aR]; norm_num at *; linarith) small
    (by rw [aR, aw]; norm_num at *; linarith) (by rw [aR, aw]; norm_num at *; linarith) (by
      rw [aR, aw]
      have : (141/10^11*(W0*W0) + 192/10^12*W0 + 13/10^16)*W0 + 203/10/2^48*W0*(-R) = 141/10^11*(W0*W0*W0) + 192/10^12*(W0*W0) + 13/10^16*W0 + 203/10/2^48*(W0*(-R)) := by ring
      rw [this, mul_comm (-R) W0]; norm_num at *; linarith)
  rwa [mul_comm R] at i7

end AsIfReal.Digamma
