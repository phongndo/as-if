import AsIfReal.Expm1
import AsIf.MathCore.Exp2m1Link

/-!
The real side of the checks of `as_if_exp2m1f_cr`: `ln 2` to 102 bits, rounding near a grid of
midpoints, the point checks with the base `ln 2`, and the spans, patches and lines of `AsIf.Power`.
-/

namespace AsIfReal.Exp2m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIf.Exp (LN LN2 taylor offset inCell units gapOf precise)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-! `ln 2`. -/

/-- `rate/2^100` is `ln 2` within `2^-102`. -/
theorem rate_tight : |log 2 - (AsIf.Exp2m1.rate:ℝ)/2^100| ≤ 1/2^102 := by
  have h := abs_log_sub_add_sum_range_le (show |(1/2:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 110
  have half : log (1 - 1/2) = -log 2 := by
    rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, log_inv]
  have sum : |(∑ i ∈ Finset.range 110, (1/2:ℚ)^(i+1)/(i+1)) -
      878668439483319573618263538048/2^100| ≤ 2470/10000/2^100 := by decide +kernel
  have sum : |(∑ i ∈ Finset.range 110, (1/2:ℝ)^(i+1)/(i+1)) - (AsIf.Exp2m1.rate:ℝ)/2^100| ≤
      2470/10000/2^100 := by
    have := (Rat.cast_le (K := ℝ)).mpr sum
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at this
    unfold AsIf.Exp2m1.rate
    rw [Nat.cast_ofNat]
    exact this
  rw [half, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)] at h
  have e : ((1:ℝ)/2)^(110+1)/(1-1/2) ≤ 1/2^110 := by norm_num
  generalize ∑ i ∈ Finset.range 110, (1/2:ℝ)^(i+1)/(i+1) = s at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, sum.1, sum.2]

/-- The multiplier of the patches, `ln 2` in units of `2^-60`. -/
theorem mul_tight : |log 2 - (799144290325165979:ℝ)/2^60| ≤ 27/100/2^60 := by
  have a := abs_le.mp rate_tight
  have b : |(AsIf.Exp2m1.rate:ℝ)/2^100 - 799144290325165979/2^60| ≤ 2633/10000/2^60 := by
    unfold AsIf.Exp2m1.rate; rw [Nat.cast_ofNat, abs_le]; constructor <;> norm_num
  have b := abs_le.mp b
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The pair `ln2` of the C code. -/
theorem pair_tight : |(11629080/2^24 - 8577800/2^52 : ℝ) - log 2| ≤ 25/1000/2^48 := by
  have a := abs_le.mp rate_tight
  have b : |(11629080/2^24 - 8577800/2^52 : ℝ) - (AsIf.Exp2m1.rate:ℝ)/2^100| ≤ 2473/100000/2^48 := by
    unfold AsIf.Exp2m1.rate; rw [Nat.cast_ofNat, abs_le]; constructor <;> norm_num
  have b := abs_le.mp b
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem rate_le : (AsIf.Exp2m1.rate:ℝ)/2^100 ≤ 7/10 := by
  unfold AsIf.Exp2m1.rate; rw [Nat.cast_ofNat]; norm_num

/-! The exponential near 0. -/

theorem exp_bent {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |exp t - 1 - (t + t^2/2)| ≤ 2/9*t^3 ∧ |1 - exp (-t) - (t - t^2/2)| ≤ 2/9*t^3 := by
  have s (x : ℝ) : ∑ i ∈ Finset.range 3, x^i/(i.factorial : ℝ) = 1 + x + x^2/2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have c : |t|^3*((Nat.succ 3 : ℕ)/((Nat.factorial 3 : ℕ)*(3:ℕ)) : ℝ) ≤ 2/9*t^3 := by
    rw [abs_of_nonneg t0]; norm_num [Nat.factorial]; linarith
  have c' : |-t|^3*((Nat.succ 3 : ℕ)/((Nat.factorial 3 : ℕ)*(3:ℕ)) : ℝ) ≤ 2/9*t^3 := by
    rw [abs_neg]; exact c
  have a := exp_bound (x := t) (by rw [abs_of_nonneg t0]; exact t1) (show 0 < 3 by norm_num)
  have b := exp_bound (x := -t) (by rw [abs_neg, abs_of_nonneg t0]; exact t1) (show 0 < 3 by norm_num)
  rw [s] at a b
  constructor
  · rw [show exp t - 1 - (t + t^2/2) = exp t - (1 + t + t^2/2) by ring]; exact a.trans c
  · rw [show 1 - exp (-t) - (t - t^2/2) = -(exp (-t) - (1 + -t + (-t)^2/2)) by ring, abs_neg]
    exact b.trans c'

theorem exp_quarter {X : ℝ} (h : X ≤ 1/4) : exp X ≤ 13/10 := by
  have b := (abs_le.mp (exp_bent (t := 1/4) (by norm_num) (by norm_num)).1).2
  have b' : exp (1/4) ≤ 13/10 := by norm_num at b ⊢; linarith
  exact (exp_le_exp.mpr h).trans b'

theorem exp_small {X : ℝ} (h : X ≤ 18/100) : exp X ≤ 12/10 := by
  have b := (abs_le.mp (exp_bent (t := 18/100) (by norm_num) (by norm_num)).1).2
  have b' : exp (18/100) ≤ 12/10 := by norm_num at b ⊢; linarith
  exact (exp_le_exp.mpr h).trans b'

theorem exp_sub_exp {X Y d E : ℝ} (hE : exp X ≤ E) (h : |Y - X| ≤ d) (d1 : d ≤ 1) :
    |exp Y - exp X| ≤ E*(d + d^2) := by
  have a := abs_exp_sub_one_sub_id_le (h.trans d1)
  have sq : (Y - X)^2 ≤ d^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have b : |exp (Y - X) - 1| ≤ d + d^2 := by
    rw [show exp (Y - X) - 1 = (exp (Y - X) - 1 - (Y - X)) + (Y - X) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  have e : exp X*exp (Y - X) = exp Y := by rw [← exp_add]; congr 1; ring
  rw [show exp Y - exp X = exp X*(exp (Y - X) - 1) by rw [mul_sub, e, mul_one], abs_mul, abs_of_pos (exp_pos X)]
  exact mul_le_mul hE b (abs_nonneg _) (le_trans (exp_pos X).le hE)

/-! Rounding near a grid of midpoints. -/

theorem half_low {K : ℤ} (h : K ≤ -126) : (2:ℝ)^K*half K = 1/2^150 := by
  unfold half gapOf
  rw [show ((524 + (-126 - K).toNat : ℕ) : ℤ) - 548 = -150 - K by omega, ← zpow_add₀ (by norm_num),
    show K + (-150 - K) = -150 by ring]
  norm_num

/-- `V` rounds to `y`. `F` lies between `2^K` and `2^(K+1)`, near `V`, and every midpoint there is
farther from `F` than `V` is: `F` rounds to `y` too. -/
theorem grid_transfer {K : ℤ} {F V : ℝ} {y : BitVec 32} (N : Nearest V y) (lo : 2^K ≤ F) (hi : F ≤ 2^(K+1))
    (close : |V - F| ≤ 2^K/2^27) (sep : ∀ z : ℤ, z % 2 = 1 → |V - F| < |F - 2^K*(z*half K)|) :
    Nearest F y := by
  have K0 : (0:ℝ) < 2^K := by positivity
  have two : (2:ℝ)^(K+1) = 2*2^K := by rw [zpow_add_one₀ (by norm_num)]; ring
  rw [two] at hi
  obtain ⟨c1, c2⟩ := abs_le.mp close
  have side (i : ℕ) : (cut i < V ↔ cut i < F) ∧ cut i ≠ V ∧ cut i ≠ F := by
    rcases cut_shape K i with ⟨z, odd, -, e⟩ | low | high
    · have s := sep z odd
      rw [← e] at s
      have v1 := neg_abs_le (V - F)
      have v2 := le_abs_self (V - F)
      rcases lt_trichotomy (cut i) F with h | h | h
      · rw [abs_of_pos (show 0 < F - cut i by linarith)] at s
        exact ⟨⟨fun _ => h, fun _ => by linarith⟩, fun q => by linarith, fun q => by linarith⟩
      · rw [h, _root_.sub_self, abs_zero] at s; linarith [abs_nonneg (V - F)]
      · rw [abs_of_neg (show F - cut i < 0 by linarith)] at s
        exact ⟨⟨fun q => by linarith, fun q => by linarith⟩, fun q => by linarith, fun q => by linarith⟩
    · exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, fun q => by linarith, fun q => by linarith⟩
    · exact ⟨⟨fun q => by linarith, fun q => by linarith⟩, fun q => by linarith, fun q => by linarith⟩
  refine ⟨N.1, fun i hi' => ?_⟩
  obtain ⟨k1, k2, k3⟩ := side i
  rw [N.2 i hi']
  constructor
  · rintro (h | h)
    · exact .inl (k1.mp h)
    · exact absurd h.1 k2
  · rintro (h | h)
    · exact .inl (k1.mpr h)
    · exact absurd h.1 k3

/-! Point checks with the base `ln 2`. -/

/-- The exponent `s*ln 2/2^g` against the one of the point checks. -/
theorem scale_of {g : ℕ} {s : ℤ} (g1 : 17 ≤ g) (g2 : g ≤ 60) (hs : s.natAbs ≤ 2^24) :
    |s*log 2/2^g - s*(AsIf.Exp2m1.rate*2^(60-g) : ℕ)/2^160| ≤ 1/2^90 := by
  have r := rate_tight
  have G : (0:ℝ) < 2^g := by positivity
  have e : (s:ℝ)*log 2/2^g - s*(AsIf.Exp2m1.rate*2^(60-g) : ℕ)/2^160 =
      s/2^g*(log 2 - (AsIf.Exp2m1.rate:ℝ)/2^100) := by
    rw [show (2:ℝ)^160 = 2^100*(2^(60-g)*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
    push_cast; field_simp
  rw [e, abs_mul]
  have a : |(s:ℝ)/2^g| ≤ 2^24/2^17 := by
    rw [abs_div, abs_of_pos G]
    have : |(s:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hs
    calc |(s:ℝ)|/2^g ≤ 2^24/2^g := by gcongr
      _ ≤ 2^24/2^17 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) g1)
  calc _ ≤ 2^24/2^17*(1/2^102) := mul_le_mul a r (abs_nonneg _) (by positivity)
    _ ≤ _ := by norm_num

theorem ppoint_term {base g : ℕ} {s c : ℤ} {X : ℝ} (h : |X| ≤ 128)
    (scale : |X - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90) (cell : inCell (offset base g s c) = true)
    (c1 : -256 ≤ c/32) :
    |((precise base g s c*((2^(256 + c/32).toNat : ℕ) : ℤ) : ℤ) : ℝ) - exp X*(3628800*2^1956)| ≤
      3628800*2^1615*(2^256*2^(c/32)) := by
  have p := (point_near h scale cell).2.2
  have h1 : (((2^(256 + c/32).toNat : ℕ) : ℤ) : ℝ) = 2^256*2^(c/32) := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact split_power (by push_cast; ring) (by omega)
  have h2 : (2:ℝ)^1956 = 2^1700*2^256 := by rw [← pow_add]
  have h3 : (2:ℝ)^1615*2^85 = 2^1700 := by rw [← pow_add]
  rw [Int.cast_mul, h1, exp_split c X, h2]
  generalize ((precise base g s c : ℤ) : ℝ) = P at *
  generalize fraction c X = f at *
  have e (A B Q : ℝ) (hA : 0 < A) (hB : 0 < B) (hQ : 0 < Q) : |P*(B*Q) - Q*f*(3628800*(A*B))| =
      |P/(3628800*A) - f| * (3628800*A*(B*Q)) := by
    rw [show P*(B*Q) - Q*f*(3628800*(A*B)) = (P/(3628800*A) - f)*(3628800*A*(B*Q)) by field_simp, abs_mul,
      abs_of_pos (show 0 < 3628800*A*(B*Q) by positivity)]
  rewrite [e _ _ _ (by positivity) (by positivity) (by positivity)]
  calc |P/(3628800*2^1700) - f| * (3628800*2^1700*(2^256*2^(c/32))) ≤
        1/2^85*(3628800*2^1700*(2^256*2^(c/32))) := by
        gcongr; exact p.trans (by norm_num)
    _ = 1/2^85*(3628800*(2^1615*2^85)*(2^256*2^(c/32))) := by rw [h3]
    _ = _ := by field_simp

/-- The kernel's value of a mix, within its slack. -/
theorem pmix_point {m : Mix} {base g : ℕ} {s c : ℤ} {X : ℝ} (h : |X| ≤ 128)
    (scale : |X - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90) (cell : inCell (offset base g s c) = true)
    (c1 : -256 ≤ c/32) (c2 : c/32 ≤ 255) :
    |((Power.value base m g s c : ℤ) : ℝ) - mixAt m X*(3628800*2^1956)| ≤ ((m.slack c : ℤ) : ℝ) := by
  have p := ppoint_term h scale cell c1
  have q := ppoint_term (X := -X) (s := -s) (c := -c-1) (le_of_eq_of_le (abs_neg X) h)
    (by
      rw [show -X - ((-s : ℤ) : ℝ)*(base*2^(60-g) : ℕ)/2^160 = -(X - s*(base*2^(60-g) : ℕ)/2^160) by
        push_cast; ring, abs_neg]
      exact scale)
    (by
      have e : offset base g (-s) (-c-1) = -offset base g s c := by unfold offset; ring
      unfold inCell at *
      rwa [e, Int.natAbs_neg]) (by omega)
  rw [slack_real m c1 c2]
  unfold Power.value mixAt
  rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul m.b, Int.cast_mul m.c, units_real]
  generalize ((precise base g s c*((2^(256 + c/32).toNat : ℕ) : ℤ) : ℤ) : ℝ) = u at *
  generalize ((precise base g (-s) (-c-1)*((2^(256 + (-c-1)/32).toNat : ℕ) : ℤ) : ℤ) : ℝ) = v at *
  generalize (3628800:ℝ)*2^1956 = U at *
  rw [show m.a*u + m.b*v + m.c*U - (m.a*exp X + m.b*exp (-X) + m.c)*U =
    m.a*(u - exp X*U) + m.b*(v - exp (-X)*U) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

/-- **A single input**: the exact value lies between the midpoints next to `y`. -/
theorem pnearest_of_between {m : Mix} {base g : ℕ} {s : ℤ} {X : ℝ} {y : BitVec 32} (h : |X| ≤ 128)
    (scale : |X - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90) (ok : Power.between base m g s y.toNat = true) :
    Nearest (mixAt m X) y := by
  unfold Power.between at ok
  extract_lets c P d at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hg, cell⟩, c1⟩, c2⟩, pos⟩, top⟩, lo⟩, hi⟩ := ok
  have near := abs_le.mp (pmix_point (m := m) h scale cell c1 c2)
  change -((d:ℤ):ℝ) ≤ (P:ℝ) - _ ∧ (P:ℝ) - _ ≤ (d:ℝ) at near
  have lo := (Int.cast_lt (R := ℝ)).mpr lo
  have hi := (Int.cast_lt (R := ℝ)).mpr hi
  rw [Int.cast_add, Int.cast_mul, units_real, Int.cast_natCast] at lo hi
  have e (i : ℕ) : (mid i : ℝ)*(3628800*2^1806) = cut i*(3628800*2^1956) := by
    unfold cut
    rw [show (2:ℝ)^1956 = 2^1806*2^150 by rw [← pow_add]]; field_simp
  rw [e] at lo hi
  have U0 : (0:ℝ) < 3628800*2^1956 := by positivity
  generalize (3628800:ℝ)*2^1956 = U at *
  refine nearest_between top pos ?_ ?_
  · exact lt_of_mul_lt_mul_right (by linarith [near.2]) U0.le
  · exact lt_of_mul_lt_mul_right (by linarith [near.1]) U0.le

set_option exponentiation.threshold 2000 in
theorem psits_real {m : Mix} {base g : ℕ} {s K : ℤ} {X : ℝ} (h : |X| ≤ 128)
    (scale : |X - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90) (ok : Power.sits base m g s K = true) :
    -125 ≤ K ∧ 2^K*(1 - 1/2^28) ≤ mixAt m X ∧ mixAt m X ≤ 2^K*(2*(1 + 1/2^28)) := by
  unfold Power.sits at ok
  extract_lets c P d at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hg, cell⟩, c1⟩, c2⟩, hK⟩, lo⟩, hi⟩ := ok
  have near := abs_le.mp (pmix_point (m := m) h scale cell c1 c2)
  change -((d:ℤ):ℝ) ≤ (P:ℝ) - _ ∧ (P:ℝ) - _ ≤ (d:ℝ) at near
  have lo := (Int.cast_le (R := ℝ)).mpr lo
  have hi := (Int.cast_le (R := ℝ)).mpr hi
  have h1 : (2:ℝ)^(1928+K).toNat = 2^1928*2^K := split_power (by push_cast; ring) (by omega)
  have h2 : (2:ℝ)^(1929+K).toNat = 2^1929*2^K := split_power (by push_cast; ring) (by omega)
  rw [Int.cast_add, Int.cast_mul, units_real, Int.cast_natCast, h1] at lo
  rw [Int.cast_add, Int.cast_mul, units_real, Int.cast_natCast, h2] at hi
  have a : (3628800:ℝ)*(2^1928*2^K)*((2^28-1 : ℕ) : ℝ) = 2^K*(1 - 1/2^28)*(3628800*2^1956) := by
    rw [show (2:ℝ)^1956 = 2^1928*2^28 by rw [← pow_add]]; push_cast; ring
  have b : (3628800:ℝ)*(2^1929*2^K)*((2^28+1 : ℕ) : ℝ) = 2^K*(2*(1 + 1/2^28))*(3628800*2^1956) := by
    rw [show (2:ℝ)^1956 = 2^1928*2^28 by rw [← pow_add], show (2:ℝ)^1929 = 2^1928*2 by rw [← pow_succ]]
    push_cast; ring
  rw [a] at lo
  rw [b] at hi
  have U0 : (0:ℝ) < 3628800*2^1956 := by positivity
  generalize (3628800:ℝ)*2^1956 = U at *
  exact ⟨hK, le_of_mul_le_mul_right (by linarith [near.2]) U0, le_of_mul_le_mul_right (by linarith [near.1]) U0⟩

/-- A range whose ends lie in a binade. `X` is `s*ln 2/2^g`. -/
theorem prange_of_ends {m : Mix} {g : ℕ} {lo hi s K : ℤ} (g1 : 17 ≤ g) (g2 : g ≤ 60) (h1 : lo ≤ s) (h2 : s < hi)
    (la : lo.natAbs ≤ 2^24) (lb : (hi-1).natAbs ≤ 2^24)
    (a : Power.sits AsIf.Exp2m1.rate m g lo K = true) (b : Power.sits AsIf.Exp2m1.rate m g (hi-1) K = true)
    (mono : Straight m ((lo:ℝ)*log 2/2^g) (((hi-1 : ℤ) : ℝ)*log 2/2^g)) : -125 ≤ K ∧
      2^K*(1 - 1/2^27) ≤ mixAt m (s*log 2/2^g) ∧ mixAt m (s*log 2/2^g) ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40) := by
  have l := ln2_bounds
  have G0 : (0:ℝ) < 2^g := by positivity
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have small {z : ℤ} (hz : z.natAbs ≤ 2^24) : |(z:ℝ)*log 2/2^g| ≤ 128 := by
    have : |(z:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hz
    rw [abs_div, abs_mul, abs_of_pos G0, abs_of_pos L0, div_le_iff₀ G0]
    have g17 : (2:ℝ)^17 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
    calc |(z:ℝ)| * log 2 ≤ 2^24*1 := mul_le_mul this (by linarith [l.2]) L0.le (by norm_num)
      _ = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨hK, a1, a2⟩ := psits_real (small la) (scale_of g1 g2 la) a
  obtain ⟨-, b1, b2⟩ := psits_real (small lb) (scale_of g1 g2 lb) b
  have x1 : (lo:ℝ)*log 2/2^g ≤ s*log 2/2^g := by
    have : (lo:ℝ) ≤ s := by exact_mod_cast h1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this L0.le) G0.le
  have x2 : (s:ℝ)*log 2/2^g ≤ ((hi-1 : ℤ) : ℝ)*log 2/2^g := by
    have : (s:ℝ) ≤ ((hi-1 : ℤ) : ℝ) := by exact_mod_cast (by omega : s ≤ hi-1)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this L0.le) G0.le
  have n1 : (2:ℝ)^K*(1 - 1/2^27) ≤ 2^K*(1 - 1/2^28) := by gcongr <;> norm_num
  have n2 : (2:ℝ)^K*(2*(1 + 1/2^28)) ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40) := by gcongr 2^K*?_; norm_num
  refine ⟨hK, ?_⟩
  rcases mono with mono | mono
  · have u := mono _ _ le_rfl x1 x2
    have v := mono _ _ x1 x2 le_rfl
    constructor <;> linarith
  · have u := mono _ _ le_rfl x1 x2
    have v := mono _ _ x1 x2 le_rfl
    constructor <;> linarith

/-- The sign of a computed value that is close to `e^X - 1`. -/
theorem sign_of_rounds {X V : ℝ} {y : BitVec 32} (ne : X ≠ 0) (N : Rounds V y)
    (same : |V - (exp X - 1)| < |exp X - 1|) : 2^31 ≤ y.toNat ↔ X < 0 := by
  have a := abs_lt.mp same
  rcases lt_or_gt_of_ne ne with n | p
  · rw [abs_of_neg (by linarith [exp_below n])] at a
    rcases N with N | N
    · linarith [N.1, a.2]
    · exact ⟨fun _ => n, fun _ => N.2.1⟩
  · rw [abs_of_pos (by linarith [above_line X])] at a
    rcases N with N | N
    · exact ⟨fun h => by have := N.2.1; omega, fun h => by linarith⟩
    · linarith [N.1, a.1]

/-- A rounded magnitude with the sign of `X`. -/
theorem signed_of_mix {X : ℝ} {y : BitVec 32} {neg : Bool} (sign : neg = decide (X < 0)) (ne : X ≠ 0)
    (sy : 2^31 ≤ y.toNat ↔ X < 0) (b : Nearest (mixAt (Expm1.mixOf neg) X) (y &&& 0x7fffffff#32)) :
    Rounds (exp X - 1) y := by
  rcases lt_or_gt_of_ne ne with n | p
  · rw [decide_eq_true n] at sign
    subst sign
    right; refine ⟨by linarith [exp_below n], sy.mpr n, ?_⟩; rw [neg_sub]; rwa [mix_neg] at b
  · rw [decide_eq_false (not_lt.mpr p.le)] at sign
    subst sign
    left; refine ⟨by linarith [above_line X], ?_⟩
    have e : y &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq; rw [mag_eq]
      have : ¬ 2^31 ≤ y.toNat := fun h => absurd (sy.mp h) (not_lt.mpr p.le)
      omega
    rwa [mix_pos, e] at b

set_option exponentiation.threshold 2000 in
/-- **A single input near 0**, checked by the Maclaurin series of `betweenNear`. -/
theorem pnear_of_between {m : Mix} {g : ℕ} {s : ℤ} {y : BitVec 32} (ab : |(m.a:ℝ)| + |(m.b:ℝ)| ≤ 1)
    (ok : Power.betweenNear AsIf.Exp2m1.rate m g s y.toNat = true) :
    Nearest (mixAt m (s*log 2/2^g)) y := by
  unfold Power.betweenNear at ok
  extract_lets P d at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨g26, sabs⟩, pos⟩, top⟩, lo⟩, hi⟩ := ok
  have l := ln2_bounds
  have r := rate_tight
  have R1 := rate_le
  have G : (0:ℝ) < 2^g := by positivity
  have R0 : (0:ℝ) ≤ (AsIf.Exp2m1.rate:ℝ)/2^100 := by positivity
  have sa : |(s:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast sabs
  have G26 : (2:ℝ)^26 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g26
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (s:ℝ)*((AsIf.Exp2m1.rate:ℝ)/2^100)/2^g := ⟨_, rfl⟩
  have sg : |(s:ℝ)/2^g| ≤ 2^24/2^g := by
    rw [abs_div, abs_of_pos G]; gcongr
  have q : (2:ℝ)^24/2^g ≤ 1/4 := by
    rw [div_le_iff₀ G]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr
  have hXY : |Y - s*log 2/2^g| ≤ 1/2^(78+g) := by
    rw [hY, show (s:ℝ)*((AsIf.Exp2m1.rate:ℝ)/2^100)/2^g - s*log 2/2^g =
      s/2^g*((AsIf.Exp2m1.rate:ℝ)/2^100 - log 2) by ring, abs_mul, abs_sub_comm]
    calc _ ≤ 2^24/2^g*(1/2^102) := mul_le_mul sg r (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have Yb : |Y| ≤ 2^24/2^g := by
    rw [hY, mul_div_right_comm, abs_mul, abs_of_nonneg R0]
    calc _ ≤ 2^24/2^g*1 := mul_le_mul sg (by linarith) R0 (by positivity)
      _ = _ := mul_one _
  have Xb : |(s:ℝ)*log 2/2^g| ≤ 1/4 := by
    rw [mul_div_right_comm, abs_mul, abs_of_pos (by linarith [l.1] : (0:ℝ) < log 2)]
    calc _ ≤ 1/4*1 := mul_le_mul (sg.trans q) (by linarith [l.2]) (by linarith [l.1]) (by norm_num)
      _ = _ := mul_one _
  -- The value of the series.
  have hY' : Y*2^(g+100) = (((AsIf.Exp2m1.rate:ℤ)*s : ℤ) : ℝ) := by
    rw [hY, pow_add]; push_cast; field_simp
  have ser := series_real (m := m) hY' inverse 0
  have len : inverse.length = 15 := rfl
  rw [len] at ser
  have eP : ((P:ℤ):ℝ) = 2^(1500+14*g)*(macl m Y 0 inverse/2^100) := by
    have ser' : ((P:ℤ):ℝ)*2^(g+100) = 2^((g+100)*15)*macl m Y 0 inverse := ser
    have e1 : (2:ℝ)^((g+100)*15) = 2^(g+100)*2^(1400+14*g) := by rw [← pow_add]; congr 1; ring
    have e2 : (2:ℝ)^(1500+14*g) = 2^(1400+14*g)*2^100 := by rw [← pow_add]; congr 1; ring
    rw [e1] at ser'
    have : ((P:ℤ):ℝ) = 2^(1400+14*g)*macl m Y 0 inverse := by
      apply mul_right_cancel₀ (show (2:ℝ)^(g+100) ≠ 0 by positivity)
      rw [ser']; ring
    rw [this, e2]; field_simp
  have ed : ((d:ℤ):ℝ) = 2^(1500+14*g)*(2^15/2^(3*g) + 1/2^(75+g)) := by
    have : ((d:ℤ):ℝ) = (((2^(1515 + 11*g) + 2^(1425 + 13*g) : ℕ) : ℤ) : ℝ) := rfl
    rw [this]; push_cast
    rw [mul_add, show (2:ℝ)^(1500+14*g)*(2^15/2^(3*g)) = 2^(1515+11*g) by
        rw [mul_div_assoc', div_eq_iff (by positivity), ← pow_add, ← pow_add]; congr 1; ring,
      show (2:ℝ)^(1500+14*g)*(1/2^(75+g)) = 2^(1425+13*g) by
        rw [mul_one_div, div_eq_iff (by positivity), ← pow_add]; congr 1; ring]
  have em (i : ℕ) : ((mid i : ℤ) : ℝ)*(((2^(1350 + 14*g) : ℕ) : ℤ) : ℝ) = 2^(1500+14*g)*cut i := by
    unfold cut; push_cast
    rw [show (2:ℝ)^(1500+14*g) = 2^150*2^(1350+14*g) by rw [← pow_add]; congr 1; ring]
    field_simp
  have lo := (Int.cast_lt (R := ℝ)).mpr lo
  have hi := (Int.cast_lt (R := ℝ)).mpr hi
  rw [Int.cast_add, Int.cast_mul, em, ed, eP] at lo
  rw [Int.cast_add, Int.cast_mul, em, ed, eP] at hi
  have B0 : (0:ℝ) < 2^(1500+14*g) := by positivity
  generalize (2:ℝ)^(1500+14*g) = B at *
  have lo' : cut (y.toNat-1) + (2^15/2^(3*g) + 1/2^(75+g)) < macl m Y 0 inverse/2^100 :=
    lt_of_mul_lt_mul_left (by linarith) B0.le
  have hi' : macl m Y 0 inverse/2^100 + (2^15/2^(3*g) + 1/2^(75+g)) < cut y.toNat :=
    lt_of_mul_lt_mul_left (by linarith) B0.le
  -- The error of the series, and the change of `ln 2`.
  have n1 : |macl m Y 0 inverse/2^100 - mixAt m Y| ≤ |Y|^3/2^63 := by
    rw [macl_split]
    have p := macl_near (Yb.trans q)
    have q' := macl_near (X := -Y) (by rw [abs_neg]; exact Yb.trans q)
    rw [abs_neg] at q'
    unfold mixAt
    generalize macl ⟨1, 0, 0⟩ Y 0 inverse/2^100 = u at *
    generalize macl ⟨1, 0, 0⟩ (-Y) 0 inverse/2^100 = v at *
    rw [show m.a*u + m.b*v + m.c - (m.a*exp Y + m.b*exp (-Y) + m.c) = m.a*(u - exp Y) + m.b*(v - exp (-Y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ |(m.a:ℝ)| * (|Y|^3/2^63) + |(m.b:ℝ)| * (|Y|^3/2^63) := by gcongr
      _ = (|(m.a:ℝ)| + |(m.b:ℝ)|)*(|Y|^3/2^63) := by ring
      _ ≤ 1*(|Y|^3/2^63) := by gcongr
      _ = _ := one_mul _
  have d0 : (1:ℝ)/2^(78+g) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have n2 : |mixAt m Y - mixAt m (s*log 2/2^g)| ≤ 13/10*(2/2^(78+g)) := by
    unfold mixAt
    rw [show m.a*exp Y + m.b*exp (-Y) + m.c - (m.a*exp (s*log 2/2^g) + m.b*exp (-(s*log 2/2^g)) + m.c) =
      m.a*(exp Y - exp (s*log 2/2^g)) + m.b*(exp (-Y) - exp (-(s*log 2/2^g))) by ring]
    have sq : ((1:ℝ)/2^(78+g))^2 ≤ 1/2^(78+g) := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) d0
    have e1 := exp_sub_exp (exp_quarter (le_of_abs_le Xb)) hXY d0
    have e2 := exp_sub_exp (X := -(s*log 2/2^g)) (Y := -Y) (exp_quarter (by have := neg_le_abs ((s:ℝ)*log 2/2^g); linarith))
      (by rw [show -Y - -((s:ℝ)*log 2/2^g) = -(Y - s*log 2/2^g) by ring, abs_neg]; exact hXY) d0
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have two : (1:ℝ)/2^(78+g) + (1/2^(78+g))^2 ≤ 2/2^(78+g) := by
      rw [show (2:ℝ)/2^(78+g) = 1/2^(78+g) + 1/2^(78+g) by ring]; linarith
    have f1 : |exp Y - exp (s*log 2/2^g)| ≤ 13/10*(2/2^(78+g)) :=
      e1.trans (mul_le_mul_of_nonneg_left two (by norm_num))
    have f2 : |exp (-Y) - exp (-(s*log 2/2^g))| ≤ 13/10*(2/2^(78+g)) :=
      e2.trans (mul_le_mul_of_nonneg_left two (by norm_num))
    calc _ ≤ |(m.a:ℝ)| * (13/10*(2/2^(78+g))) + |(m.b:ℝ)| * (13/10*(2/2^(78+g))) := by gcongr
      _ = (|(m.a:ℝ)| + |(m.b:ℝ)|)*(13/10*(2/2^(78+g))) := by ring
      _ ≤ 1*(13/10*(2/2^(78+g))) := by gcongr
      _ = _ := one_mul _
  have Y3 : |Y|^3/2^63 ≤ 2^15/2^(3*g) := by
    have h3 : |Y|^3 ≤ (2^24/2^g)^3 := pow_le_pow_left₀ (abs_nonneg _) Yb 3
    have e : ((2:ℝ)^24/2^g)^3/2^63 = 2^9/2^(3*g) := by
      rw [div_pow, ← pow_mul, ← pow_mul]; field_simp; ring
    calc |Y|^3/2^63 ≤ (2^24/2^g)^3/2^63 := by gcongr
      _ = 2^9/2^(3*g) := e
      _ ≤ _ := by gcongr <;> norm_num
  have small : 13/10*(2/(2:ℝ)^(78+g)) ≤ 1/2^(75+g) := by
    rw [show (2:ℝ)^(78+g) = 8*2^(75+g) by rw [show 78+g = 3+(75+g) by ring, pow_add]; norm_num]
    have Q0 : (0:ℝ) < 2^(75+g) := by positivity
    generalize (2:ℝ)^(75+g) = Q at *
    rw [show 13/10*(2/(8*Q)) = (13/40)*(1/Q) by field_simp; ring]
    have : 0 < 1/Q := by positivity
    linarith
  have err := abs_le.mp ((abs_sub_le (macl m Y 0 inverse/2^100) (mixAt m Y) (mixAt m (s*log 2/2^g))).trans
    (add_le_add (n1.trans Y3) (n2.trans small)))
  refine nearest_between top pos ?_ ?_ <;> linarith [err.1, err.2]

/-! Spans. -/

set_option exponentiation.threshold 400 in
theorem pgap_real (r : Power.Span) (c : ℤ) :
    ((r.gap c : ℕ) : ℝ) = (((weight c : ℤ) : ℝ)*r.r1 + 2^164*r.r2)*2^398 := by
  unfold Power.Span.gap weight; push_cast; ring

/-- **An input that the sweep of a span clears**, for a mix without `e^-x`. The cells use the
exponent `X' = step*s/2^80`, the function the exact exponent `X`. `W` is the computed value. -/
theorem pspan_nearest {r : Power.Span} {s : ℤ} {X W e2 : ℝ} {y : BitVec 32} (hb : r.mix.b = 0)
    (ha : |(r.mix.a:ℝ)| = 1) (ok : r.sound = true) (swept : r.part 0 r.count = true) (lo : r.lo ≤ s)
    (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) (x1 : -40 ≤ (r.step:ℝ)*s/2^80)
    (x2 : (r.step:ℝ)*s/2^80 ≤ 128) (K0 : -125 ≤ r.K)
    (r1 : 2^r.K*(1 - 1/2^27) ≤ mixAt r.mix X) (r2 : mixAt r.mix X ≤ 2^r.K*(2*(1 + 1/2^27) + 1/2^40))
    (hW : |W - mixAt r.mix X| ≤ e2)
    (room : 0.9/2^48*exp ((r.step:ℝ)*s/2^80) + |exp ((r.step:ℝ)*s/2^80) - exp X| + e2 <
      (0.988*r.r1*exp ((r.step:ℝ)*s/2^80) + r.r2)/2^50)
    (small : e2 ≤ 2^r.K/2^28) (N : Nearest W y) : Nearest (mixAt r.mix X) y := by
  obtain ⟨c, c1, c2, far⟩ := Power.Span.clear ok swept lo hi soft
  have l := ln2_bounds
  generalize hX' : (r.step:ℝ)*s/2^80 = X' at *
  have hX'' : |X'| ≤ 128 := abs_le.mpr ⟨by linarith, x2⟩
  obtain ⟨inside, size', near⟩ := cell_at hX'' hX' c1 c2
  have cell : -64 ≤ c/32 := by
    have b := abs_le.mp (inside_bound inside)
    have c3 : (-4000:ℝ) < 2*c+1 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ log 2/64 by linarith [l.1])
      linarith [l.1]
    have c3 : (-4000:ℤ) < 2*c+1 := by exact_mod_cast c3
    omega
  have T := term_near inside size' near cell
  have T2 := T.2
  have hP : |((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612 - mixAt r.mix X| ≤
      0.9/2^48*exp X' + |exp X' - exp X| := by
    have e : ((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612 =
        r.mix.a*(((weight c : ℤ) : ℝ)/2^164*((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ)/2^448)) +
          r.mix.c := by
      rw [Mix.eval_line, hb]
      generalize weight c = w1
      generalize Poly.eval taylor (r.step*s - (2*c+1)*LN) = p1
      have s' : (2:ℝ)^612 = 2^164*2^448 := by rw [← pow_add]
      have n : (((2^612 : ℕ) : ℤ) : ℝ) = 2^612 := by rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      simp only [Int.cast_add, Int.cast_mul, zero_mul, add_zero, n]
      rw [s']
      field_simp
    rw [e]
    unfold mixAt
    rw [hb, Int.cast_zero, zero_mul, add_zero]
    generalize ((weight c : ℤ) : ℝ)/2^164*((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ)/2^448) = p at *
    rw [show r.mix.a*p + r.mix.c - (r.mix.a*exp X + r.mix.c) =
      r.mix.a*(p - exp X') + r.mix.a*(exp X' - exp X) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, ha, one_mul, one_mul]
    exact add_le_add T.1 le_rfl
  have far' : ∀ z : ℤ, z % 2 = 1 → (0.988*r.r1*exp X' + r.r2)/2^50 ≤
      |((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612 - z*(2^r.K/2^24)| := by
    intro z hz
    have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
    rw [Nat.cast_natAbs, Int.cast_abs, pgap_real] at f
    have hK : 0 ≤ 588 + r.K := by omega
    have h1 : (2:ℝ)^(588 + r.K).toNat = 2^588*2^r.K := split_power (by push_cast; ring) hK
    have h2 : (2:ℝ)^612 = 2^164*(2^398*2^50) := by rw [← pow_add, ← pow_add]
    have h3 : (2:ℝ)^588 = 2^164*(2^398*2^26) := by rw [← pow_add, ← pow_add]
    have h4 : (((2:ℤ)^(588 + r.K).toNat : ℤ) : ℝ) = 2^588*2^r.K := by rw [Int.cast_pow, Int.cast_ofNat, h1]
    rw [Int.cast_sub, Int.cast_mul, h4, h3] at f
    rw [h2]
    generalize ((Poly.eval (r.mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = P at *
    generalize ((weight c : ℤ) : ℝ) = w at *
    have A0 : (0:ℝ) < 2^164 := by positivity
    have B0 : (0:ℝ) < 2^398 := by positivity
    generalize (2:ℝ)^164 = A at *
    generalize (2:ℝ)^398 = B at *
    have e : P/(A*(B*2^50)) - z*(2^r.K/2^24) = (P - z*(A*(B*2^26)*2^r.K))/(A*(B*2^50)) := by
      field_simp
    rw [e, abs_div, abs_of_pos (show 0 < A*(B*2^50) by positivity), le_div_iff₀ (by positivity)]
    refine le_trans ?_ f
    have T' : 0.988*exp X'*A ≤ w := by rwa [le_div_iff₀ A0] at T2
    have : 0.988*exp X'*A*r.r1 ≤ w*r.r1 := by gcongr
    calc (0.988*r.r1*exp X' + r.r2)/2^50*(A*(B*2^50)) = (0.988*exp X'*A*r.r1 + A*r.r2)*B := by
          field_simp
      _ ≤ _ := by gcongr
  have key := transfer (j := 0) (D := (0.988*r.r1*exp X' + r.r2)/2^50) (by norm_num) K0 r1 r2 hP hW far'
    room small (by rwa [pow_zero, div_one])
  rwa [pow_zero, div_one] at key

/-! Patches. -/

/-- **An input that the sweep of a patch clears.** The polynomial uses the exponent `X'' = mul*s/2^h`,
the function the exact exponent `X`. -/
theorem ppatch_nearest {r : Power.Patch} {s : ℤ} {X W e2 : ℝ} {y : BitVec 32} (h26 : 26 ≤ r.h)
    (h : |(r.mul:ℝ)*s/2^r.h| ≤ 1/4) (ok : r.sound = true) (swept : r.swept = true) (lo : r.lo ≤ s)
    (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) (K0 : -125 ≤ r.K)
    (r1 : 2^r.K*(1 - 1/2^27) ≤ mixAt r.mix X) (r2 : mixAt r.mix X ≤ 2^r.K*(2*(1 + 1/2^27) + 1/2^40))
    (hW : |W - mixAt r.mix X| ≤ e2)
    (room : (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|(r.mul:ℝ)*s/2^r.h|^3/2^63) +
      |mixAt r.mix ((r.mul:ℝ)*s/2^r.h) - mixAt r.mix X| + e2 < r.rel*2^r.K/2^50)
    (small : e2 ≤ 2^r.K/2^28) (N : Nearest W y) : Nearest (mixAt r.mix X) y := by
  generalize hX'' : (r.mul:ℝ)*s/2^r.h = X'' at *
  have G0 : (0:ℝ) < 2^r.h := by positivity
  have hX : X''*2^r.h = ((r.mul*s : ℤ) : ℝ) := by rw [← hX'']; push_cast; field_simp
  have len : inverse.length = 15 := rfl
  have val : ((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ)/2^(100 + 14*r.h) =
      macl r.mix X'' 0 inverse/2^100 := by
    have h' := series_real (m := r.mix) hX inverse 0
    rw [len, show r.h*15 = 14*r.h + r.h by ring, pow_add] at h'
    have h' : ((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ) =
        2^(14*r.h)*macl r.mix X'' 0 inverse := by
      apply mul_right_cancel₀ G0.ne'; rw [h']; ring
    rw [h', pow_add]; field_simp
  have near : |((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ)/2^(100 + 14*r.h) -
      mixAt r.mix X| ≤ (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X''|^3/2^63) + |mixAt r.mix X'' - mixAt r.mix X| := by
    rw [val]
    have m1 : |macl r.mix X'' 0 inverse/2^100 - mixAt r.mix X''| ≤
        (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X''|^3/2^63) := by
      rw [macl_split]
      have p := macl_near h
      have q := macl_near (X := -X'') (by rwa [abs_neg])
      rw [abs_neg] at q
      unfold mixAt
      generalize macl ⟨1, 0, 0⟩ X'' 0 inverse/2^100 = u at *
      generalize macl ⟨1, 0, 0⟩ (-X'') 0 inverse/2^100 = v at *
      rw [show r.mix.a*u + r.mix.b*v + r.mix.c - (r.mix.a*exp X'' + r.mix.b*exp (-X'') + r.mix.c) =
        r.mix.a*(u - exp X'') + r.mix.b*(v - exp (-X'')) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul]
      gcongr
    calc _ ≤ |macl r.mix X'' 0 inverse/2^100 - mixAt r.mix X''| + |mixAt r.mix X'' - mixAt r.mix X| :=
          abs_sub_le _ _ _
      _ ≤ _ := by gcongr
  have ht : 0 ≤ 76 + 14*(r.h:ℤ) + r.K := by omega
  have far : ∀ z : ℤ, z % 2 = 1 → (r.rel:ℝ)*2^r.K/2^50 ≤
      |((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ)/2^(100 + 14*r.h) - z*(2^r.K/2^24)| := by
    intro z hz
    have f := (Nat.cast_le (α := ℝ)).mpr (Power.Patch.clear ok swept lo hi soft hz)
    rw [Nat.cast_natAbs, Int.cast_abs] at f
    have h1 : (2:ℝ)^(76 + 14*(r.h:ℤ) + r.K).toNat = 2^(76 + 14*r.h)*2^r.K := split_power (by push_cast; ring) ht
    have h4 : (((2:ℤ)^(76 + 14*(r.h:ℤ) + r.K).toNat : ℤ) : ℝ) = 2^(76 + 14*r.h)*2^r.K := by
      rw [Int.cast_pow, Int.cast_ofNat, h1]
    have h6 : (2:ℝ)^(50 + 14*(r.h:ℤ) + r.K).toNat = 2^(50 + 14*r.h)*2^r.K :=
      split_power (by push_cast; ring) (by omega)
    have h5 : ((r.rel*2^(50 + 14*(r.h:ℤ) + r.K).toNat : ℕ) : ℝ) = r.rel*2^r.K/2^50*2^(100 + 14*r.h) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h6,
        show (2:ℝ)^(100 + 14*r.h) = 2^50*2^(50 + 14*r.h) by rw [← pow_add]; congr 1; ring]
      field_simp
    rw [Int.cast_sub, Int.cast_mul, h4, h5] at f
    have S : (0:ℝ) < 2^(100 + 14*r.h) := by positivity
    have e (P : ℝ) : P/2^(100 + 14*r.h) - z*(2^r.K/2^24) = (P - z*(2^(76 + 14*r.h)*2^r.K))/2^(100 + 14*r.h) := by
      rw [show 100 + 14*r.h = 24 + (76 + 14*r.h) by ring, pow_add 2 24]; field_simp
    rw [e, abs_div, abs_of_pos S, le_div_iff₀ S]
    exact f
  have key := transfer (j := 0) (D := (r.rel:ℝ)*2^r.K/2^50) (by norm_num) K0 r1 r2 near hW far room small
    (by rwa [pow_zero, div_one])
  rwa [pow_zero, div_one] at key

/-! Lines. -/

/-- The integer check of a line, in real numbers: `bent` is `a ± a^2/2^(g+1)` for `a = mul*m/2^100`,
and the midpoints are the odd multiples of `2^h/2^100`. -/
theorem bent_real {a g h S : ℕ} {neg : Bool} {z : ℤ}
    (f : S*2^(101+g) ≤ (Power.bent a g neg - z*((2^(h+101+g) : ℕ) : ℤ)).natAbs) :
    (S:ℝ)/2^100 ≤ |(a:ℝ)/2^100 + (if neg then -1 else 1)*(((a:ℝ)/2^100)^2/2^(g+1)) - z*2^h/2^100| := by
  have key : ((Power.bent a g neg - z*((2^(h+101+g) : ℕ) : ℤ) : ℤ) : ℝ) =
      2^(201+g)*((a:ℝ)/2^100 + (if neg then -1 else 1)*(((a:ℝ)/2^100)^2/2^(g+1)) - z*2^h/2^100) := by
    unfold Power.bent
    have p1 : (2:ℝ)^(h+101+g) = 2^h*2^101*2^g := by rw [← pow_add, ← pow_add]
    have p2 : (2:ℝ)^(101+g) = 2^101*2^g := by rw [← pow_add]
    have p3 : (2:ℝ)^(201+g) = 2^201*2^g := by rw [← pow_add]
    have p4 : (2:ℝ)^(g+1) = 2^g*2 := by rw [pow_succ]
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ite_true, ite_false] <;>
      push_cast <;> rw [p1, p2, p3, p4] <;> field_simp
  have fr := (Nat.cast_le (α := ℝ)).mpr f
  rw [Nat.cast_natAbs, Int.cast_abs, key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(201+g)),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at fr
  have p : (2:ℝ)^(201+g) = 2^(101+g)*2^100 := by rw [← pow_add]; congr 1; ring
  rw [p] at fr
  rw [div_le_iff₀ (by positivity)]
  have P0 : (0:ℝ) < 2^(101+g) := by positivity
  generalize (2:ℝ)^(101+g) = P at *
  exact le_of_mul_le_mul_left (by linarith) P0

/-- `|2^x - 1|*2^g` for `|x| = m/2^g` against the value `a ± a^2/2^(g+1)` of a line. -/
theorem line_value {m g : ℕ} {t F : ℝ} (neg : Bool) (ht : t = m*log 2/2^g) (t1 : t ≤ 1)
    (hF : F = if neg then 1 - exp (-t) else exp t - 1) :
    |F*2^g - ((((AsIf.Exp2m1.rate*m : ℕ) : ℝ))/2^100 +
      (if neg then -1 else 1)*(((((AsIf.Exp2m1.rate*m : ℕ) : ℝ))/2^100)^2/2^(g+1)))| ≤
      2/9*t^3*2^g + m/2^102 + m^2/2^(102+g) := by
  have r := rate_tight
  have l := ln2_bounds
  have R1 := rate_le
  have G : (0:ℝ) < 2^g := by positivity
  have M0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (mul_nonneg M0 (by linarith [l.1])) G.le
  have tg : t*2^g = m*log 2 := by rw [ht]; field_simp
  have eq : ((AsIf.Exp2m1.rate*m : ℕ) : ℝ)/2^100 = m*((AsIf.Exp2m1.rate : ℝ)/2^100) := by push_cast; ring
  rw [eq]
  have R0 : (0:ℝ) ≤ (AsIf.Exp2m1.rate : ℝ)/2^100 := by positivity
  generalize (AsIf.Exp2m1.rate : ℝ)/2^100 = R at *
  have d1 : |m*log 2 - m*R| ≤ (m:ℝ)/2^102 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg M0]
    calc (m:ℝ)*|log 2 - R| ≤ m*(1/2^102) := by gcongr
      _ = _ := by ring
  have d2 : |(m*log 2)^2 - (m*R)^2| ≤ 2*(m:ℝ)^2/2^102 := by
    have e : (m*log 2)^2 - (m*R)^2 = (m*log 2 - m*R)*(m*log 2 + m*R) := by ring
    rw [e, abs_mul]
    have s1 : |m*log 2 + m*R| ≤ 2*m := by
      rw [abs_of_nonneg (add_nonneg (mul_nonneg M0 (by linarith [l.1])) (mul_nonneg M0 R0))]
      have a1 : (m:ℝ)*log 2 ≤ m*1 := mul_le_mul_of_nonneg_left (by linarith [l.2]) M0
      have a2 : (m:ℝ)*R ≤ m*1 := mul_le_mul_of_nonneg_left (by linarith) M0
      linarith
    calc |m*log 2 - m*R| * |m*log 2 + m*R| ≤ m/2^102*(2*m) := by gcongr
      _ = _ := by ring
  obtain ⟨e1, e2⟩ := exp_bent t0 t1
  have G1 : (0:ℝ) < 2^(g+1) := by positivity
  have split (σ : ℝ) (V : ℝ) : V*2^g - (m*R + σ*((m*R)^2/2^(g+1))) =
      (V - (t + σ*(t^2/2)))*2^g + (m*log 2 - m*R) + σ*(((m*log 2)^2 - (m*R)^2)/2^(g+1)) := by
    rw [← tg, pow_succ]; first | (field_simp; done) | (field_simp; ring)
  have b3 : |((m*log 2)^2 - (m*R)^2)/2^(g+1)| ≤ (m:ℝ)^2/2^(102+g) := by
    rw [abs_div, abs_of_pos G1, div_le_div_iff₀ G1 (by positivity)]
    have : (2:ℝ)^(102+g) = 2^101*2^(g+1) := by rw [← pow_add]; congr 1; ring
    rw [this]
    calc |(m*log 2)^2 - (m*R)^2| * (2^101*2^(g+1)) ≤ 2*(m:ℝ)^2/2^102*(2^101*2^(g+1)) := by gcongr
      _ = (m:ℝ)^2*2^(g+1) := by field_simp
  have b1 : |(F - (t + (if neg then -1 else 1)*(t^2/2)))*2^g| ≤ 2/9*t^3*2^g := by
    rw [abs_mul, abs_of_pos G]
    gcongr
    cases neg
    · rw [ite_eq_right Bool.false_ne_true] at hF
      rw [ite_eq_right Bool.false_ne_true, hF,
        show exp t - 1 - (t + 1*(t^2/2)) = exp t - 1 - (t + t^2/2) by ring]
      exact e1
    · rw [ite_eq_left rfl] at hF
      rw [ite_eq_left rfl, hF, show 1 - exp (-t) - (t + -1*(t^2/2)) = 1 - exp (-t) - (t - t^2/2) by ring]
      exact e2
  rw [split]
  have sg : |(if neg then (-1:ℝ) else 1)| = 1 := by cases neg <;> simp
  calc _ ≤ |(F - (t + (if neg then -1 else 1)*(t^2/2)))*2^g| + |m*log 2 - m*R| +
        |(if neg then (-1:ℝ) else 1)*(((m*log 2)^2 - (m*R)^2)/2^(g+1))| := abs_add_three _ _ _
    _ ≤ _ := by
      rw [abs_mul _ (((m*log 2)^2 - (m*R)^2)/2^(g+1)), sg, one_mul]
      gcongr

end AsIfReal.Exp2m1
