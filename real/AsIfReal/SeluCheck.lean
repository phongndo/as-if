import AsIfReal.SeluConst
import AsIfReal.Expm1
import AsIfReal.Exp2m1Real
import AsIf.MathCore.SeluGrid

/-! What the checks of `AsIf.MathCore.SeluGrid` say about the real function `lam*alpha*(1 - e^x)`. -/

namespace AsIfReal.Selu
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Selu Real AsIfReal.Expm1
open AsIf.Exp (offset inCell units wordOf cellOf LN taylor)

set_option maxRecDepth 100000
set_option exponentiation.threshold 2200

/-- The magnitude of the function below zero. -/
noncomputable def drop (X : ℝ) : ℝ := lam*alpha*(1 - exp X)

/-- `P` is far from every midpoint, and near the exact value `G`. The computed value `W` is near `G` too. -/
theorem sep_nearest {K : ℤ} {G W P D e1 e2 : ℝ} {y : BitVec 32} (N : Nearest W y) (K0 : -126 ≤ K) (lo : 2^K ≤ G)
    (hi : G ≤ 2^(K+1)) (hP : |P - G| ≤ e1) (hW : |W - G| ≤ e2) (far : ∀ z : ℤ, z % 2 = 1 → D ≤ |P - z*(2^K/2^24)|)
    (room : e1 + e2 < D) (small : e2 ≤ 2^K/2^27) : Nearest G y := by
  refine Exp2m1.grid_transfer N lo hi (hW.trans small) fun z hz => ?_
  rw [half_normal K0, show (2:ℝ)^K*(z*(1/2^24)) = z*(2^K/2^24) by ring]
  have t := abs_sub_le P G (z*(2^K/2^24))
  have := far z hz
  linarith

theorem sharp_mix (X : ℝ) : mixAt sharpMix X = sharp*(1 - exp X) := by
  unfold mixAt sharpMix; push_cast; ring
theorem coarse_mix (X : ℝ) : mixAt mix X = coarse*(1 - exp X) := by
  unfold mixAt mix; push_cast; ring

theorem one_sub {X : ℝ} (h : X ≤ 0) : 0 ≤ 1 - exp X ∧ 1 - exp X ≤ -X ∧ 1 - exp X ≤ 1 := by
  have a := add_one_le_exp X
  have b := exp_le_exp.mpr h
  rw [exp_zero] at b
  exact ⟨by linarith, by linarith, by linarith [exp_pos X]⟩

theorem sharp_near : |(sharp:ℝ) - lam*alpha*2^101| ≤ 2^11 := by
  have h := la_near
  have T : (0:ℝ) < 2^101 := by positivity
  rw [show (sharp:ℝ) - lam*alpha*2^101 = -((lam*alpha - laQ/2^101)*2^101) by unfold sharp laQ; ring, abs_neg, abs_mul, abs_of_pos T]
  exact (mul_le_mul_of_nonneg_right h T.le).trans (by norm_num)

theorem coarse_near : |(coarse:ℝ)/2^64 - lam*alpha| ≤ 1/2^64 := by
  have h := abs_le.mp la_near
  unfold laQ at h
  unfold coarse
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-! The polynomials. -/

theorem series_near {m : Mix} {g : ℕ} {s : ℤ} {X : ℝ} (h : |X| ≤ 1/4) (hX : X*2^g = s) :
    |((Poly.eval (m.series g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) - mixAt m X| ≤ (|(m.a:ℝ)| + |(m.b:ℝ)|)*(|X|^3/2^63) := by
  have G0 : (0:ℝ) < 2^g := by positivity
  have len : inverse.length = 15 := rfl
  have val : ((Poly.eval (m.series g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) = macl m X 0 inverse/2^100 := by
    have h := series_real (m := m) hX inverse 0
    rw [len, show g*15 = 14*g + g by ring, pow_add] at h
    have h : ((Poly.eval (m.series g 0 inverse) s : ℤ) : ℝ) = 2^(14*g)*macl m X 0 inverse := by
      apply mul_right_cancel₀ G0.ne'; rw [h]; ring
    rw [h, pow_add]; field_simp
  rw [val, macl_split]
  have p := macl_near h
  have q := macl_near (X := -X) (by rwa [abs_neg])
  rw [abs_neg] at q
  unfold mixAt
  generalize macl ⟨1, 0, 0⟩ X 0 inverse/2^100 = u at *
  generalize macl ⟨1, 0, 0⟩ (-X) 0 inverse/2^100 = v at *
  rw [show m.a*u + m.b*v + m.c - (m.a*exp X + m.b*exp (-X) + m.c) = m.a*(u - exp X) + m.b*(v - exp (-X)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  gcongr

variable {g : ℕ} {s : ℤ} {X : ℝ}

theorem abs_input (hX : X*2^g = s) : |X| = (s.natAbs : ℝ)/2^g := by
  have G0 : (0:ℝ) < 2^g := by positivity
  rw [eq_div_iff G0.ne', Nat.cast_natAbs, Int.cast_abs, ← hX, abs_mul, abs_of_pos G0]

theorem near_at (hX : X*2^g = s) (ok : nearIn g s = true) :
    |((nearAt g s : ℤ) : ℝ) - drop X*2^(201+14*g)| ≤ ((nearErr g s : ℤ) : ℝ) := by
  unfold nearIn at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨s0, s1⟩ := ok
  have G0 : (0:ℝ) < 2^g := by positivity
  have ax := abs_input hX
  have X0 : X ≤ 0 := by
    have : X*2^g < 0 := by rw [hX]; exact_mod_cast s0
    by_contra n
    have := mul_pos (not_le.mp n) G0
    linarith
  have X1 : |X| ≤ 1/4 := by
    have : (4*s.natAbs : ℝ) ≤ 2^g := by exact_mod_cast s1
    rw [ax, div_le_iff₀ G0]; linarith
  have n := series_near (m := sharpMix) X1 hX
  rw [sharp_mix] at n
  have o := one_sub X0
  have c : |(sharp - lam*alpha*2^101)*(1 - exp X)| ≤ 2^11*|X| := by
    rw [abs_mul, abs_of_nonneg o.1, abs_of_nonpos X0]
    exact mul_le_mul sharp_near o.2.1 o.1 (by positivity)
  have T : (0:ℝ) < 2^(100+14*g) := by positivity
  have t := abs_add_le (((nearAt g s : ℤ) : ℝ)/2^(100+14*g) - sharp*(1 - exp X)) ((sharp - lam*alpha*2^101)*(1 - exp X))
  rw [show ((nearAt g s : ℤ) : ℝ)/2^(100+14*g) - sharp*(1 - exp X) + (sharp - lam*alpha*2^101)*(1 - exp X) =
    (((nearAt g s : ℤ) : ℝ) - drop X*2^(201+14*g))/2^(100+14*g) by
      unfold drop
      rw [show 201+14*g = 101+(100+14*g) by ring, pow_add 2 101, sub_div, ← mul_assoc, mul_div_cancel_right₀ _ T.ne']; ring,
    abs_div, abs_of_pos T] at t
  have t := t.trans (add_le_add n c)
  rw [div_le_iff₀ T] at t
  refine t.trans (le_of_eq ?_)
  unfold nearErr sharpMix
  rw [ax]
  generalize s.natAbs = n
  push_cast
  rw [abs_neg, Nat.abs_cast, abs_zero, add_zero, show 100+14*g = 100+14*g from rfl, pow_add 2 100, pow_add 2 37, pow_add 2 111,
    show 14*g = g+13*g by ring, show 13*g = 11*g+(g+g) by ring, pow_add 2 g, pow_add 2 (11*g), pow_add 2 g]
  field_simp

theorem far_at {c : ℤ} (hX : X*2^g = s) (ok : farIn g s c = true) :
    |((farAt g s c : ℤ) : ℝ) - drop X*(3628800*2^2057)| ≤ ((farErr c : ℤ) : ℝ) := by
  unfold farIn at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨s0, s1⟩, hg⟩, cell⟩, c1⟩, c2⟩ := ok
  have G0 : (0:ℝ) < 2^g := by positivity
  have ax := abs_input hX
  have X0 : X ≤ 0 := by
    have : X*2^g < 0 := by rw [hX]; exact_mod_cast s0
    by_contra n
    have := mul_pos (not_le.mp n) G0
    linarith
  have X1 : |X| ≤ 128 := by
    have : (s.natAbs : ℝ) ≤ 128*2^g := by exact_mod_cast s1
    rw [ax, div_le_iff₀ G0]; exact this
  have n := mix_point (m := sharpMix) hg hX X1 cell c1 c2
  rw [sharp_mix] at n
  have o := one_sub X0
  have c : |(sharp - lam*alpha*2^101)*(1 - exp X)| ≤ 2^11*1 := by
    rw [abs_mul, abs_of_nonneg o.1]
    exact mul_le_mul sharp_near o.2.2 o.1 (by positivity)
  have T : (0:ℝ) < 3628800*2^1956 := by positivity
  have p : (2:ℝ)^2057 = 2^101*2^1956 := by rw [← pow_add]
  have p' : (2:ℝ)^1967 = 2^11*2^1956 := by rw [← pow_add]
  unfold farErr farAt
  rw [Int.cast_add, units_real, p, p']
  generalize ((sharpMix.precise g s _ : ℤ) : ℝ) = P at *
  generalize ((sharpMix.slack _ : ℤ) : ℝ) = E at *
  generalize (2:ℝ)^1956 = U at *
  have t := abs_add_le (P - sharp*(1 - exp X)*(3628800*U)) ((sharp - lam*alpha*2^101)*(1 - exp X)*(3628800*U))
  rw [abs_mul _ (3628800*U), abs_of_pos T] at t
  have c' := mul_le_mul_of_nonneg_right c T.le
  unfold drop
  rw [show P - lam*alpha*(1 - exp X)*(3628800*(2^101*U)) =
    P - sharp*(1 - exp X)*(3628800*U) + (sharp - lam*alpha*2^101)*(1 - exp X)*(3628800*U) by ring]
  linarith

/-- **A single input**: the exact value lies between the midpoints next to `y`. -/
theorem ok_nearest {y : BitVec 32} (hX : X*2^g = s) (h : ok g s y.toNat = true) : Nearest (drop X) y := by
  unfold ok at h
  cases c : Nat.ble 29 g with
  | true =>
    rw [c, cond_t] at h
    unfold nearOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨i, pos⟩, top⟩, lo⟩, hi⟩ := h
    have n := abs_le.mp (near_at hX i)
    have lo := (Int.cast_lt (R := ℝ)).mpr lo
    have hi := (Int.cast_lt (R := ℝ)).mpr hi
    rw [Int.cast_add, Int.cast_natCast] at lo hi
    have e (i : ℕ) : ((mid i*2^(51+14*g) : ℕ) : ℝ) = cut i*2^(201+14*g) := by
      unfold cut; push_cast
      rw [show 201+14*g = 150+(51+14*g) by ring, pow_add 2 150]; field_simp
    rw [e] at lo hi
    have U : (0:ℝ) < 2^(201+14*g) := by positivity
    exact nearest_between top pos (lt_of_mul_lt_mul_right (by linarith [n.2]) U.le) (lt_of_mul_lt_mul_right (by linarith [n.1]) U.le)
  | false =>
    rw [c, cond_f] at h
    unfold farOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨i, pos⟩, top⟩, lo⟩, hi⟩ := h
    have n := abs_le.mp (far_at hX i)
    have lo := (Int.cast_lt (R := ℝ)).mpr lo
    have hi := (Int.cast_lt (R := ℝ)).mpr hi
    rw [Int.cast_add, Int.cast_mul, units_real, Int.cast_natCast] at lo
    rw [Int.cast_add, Int.cast_mul, units_real, Int.cast_natCast] at hi
    have e (i : ℕ) : (mid i : ℝ)*(3628800*2^1907) = cut i*(3628800*2^2057) := by
      unfold cut
      rw [show (2:ℝ)^2057 = 2^150*2^1907 by rw [← pow_add]]; field_simp
    rw [e] at lo hi
    have U : (0:ℝ) < 3628800*2^2057 := by positivity
    clear e
    generalize (3628800*2^2057 : ℝ) = u at *
    exact nearest_between top pos (lt_of_mul_lt_mul_right (by linarith [n.2]) U.le) (lt_of_mul_lt_mul_right (by linarith [n.1]) U.le)

/-! The binade of the value. -/

theorem near_lo {K : ℤ} (hK : -126 ≤ K) (hX : X*2^g = s) (h : nearLo g s K = true) : 2^K ≤ drop X := by
  unfold nearLo at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have n := abs_le.mp (near_at hX h.1)
  have l := (Int.cast_le (R := ℝ)).mpr h.2
  rw [Int.cast_add, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
    split_power (E := 201+14*(g:ℤ)+K) (m := 201+14*g) (F := K) (by push_cast; ring) (by omega)] at l
  have U : (0:ℝ) < 2^(201+14*g) := by positivity
  exact le_of_mul_le_mul_right (by linarith [n.2]) U
theorem near_hi {K : ℤ} (hK : -126 ≤ K) (hX : X*2^g = s) (h : nearHi g s K = true) : drop X ≤ 2^(K+1) := by
  unfold nearHi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have n := abs_le.mp (near_at hX h.1)
  have l := (Int.cast_le (R := ℝ)).mpr h.2
  rw [Int.cast_add, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
    split_power (E := 202+14*(g:ℤ)+K) (m := 201+14*g) (F := K+1) (by push_cast; ring) (by omega)] at l
  have U : (0:ℝ) < 2^(201+14*g) := by positivity
  exact le_of_mul_le_mul_right (by linarith [n.1]) U
theorem far_lo {K : ℤ} (hK : -126 ≤ K) (hX : X*2^g = s) (h : farLo g s K = true) : 2^K ≤ drop X := by
  unfold farLo at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have n := abs_le.mp (far_at hX h.1)
  have l := (Int.cast_le (R := ℝ)).mpr h.2
  rw [Int.cast_add, units_real, split_power (E := 2057+K) (m := 2057) (F := K) (by push_cast; ring) (by omega)] at l
  have U : (0:ℝ) < 3628800*2^2057 := by positivity
  generalize (2:ℝ)^2057 = u at *
  exact le_of_mul_le_mul_right (by linarith [n.2]) U
theorem far_hi {K : ℤ} (hK : -126 ≤ K) (hX : X*2^g = s) (h : farHi g s K = true) : drop X ≤ 2^(K+1) := by
  unfold farHi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have n := abs_le.mp (far_at hX h.1)
  have l := (Int.cast_le (R := ℝ)).mpr h.2
  rw [Int.cast_add, units_real, split_power (E := 2058+K) (m := 2057) (F := K+1) (by push_cast; ring) (by omega)] at l
  have U : (0:ℝ) < 3628800*2^2057 := by positivity
  generalize (2:ℝ)^2057 = u at *
  exact le_of_mul_le_mul_right (by linarith [n.1]) U

theorem drop_mono {a b : ℝ} (h : a ≤ b) : drop b ≤ drop a := by
  unfold drop
  have := exp_le_exp.mpr h
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos lam_pos alpha_pos).le

/-- A range whose ends lie in a binade. -/
theorem in_binade {lo hi K : ℤ} (hX : X*2^g = s) (h1 : lo ≤ s) (h2 : s < hi)
    (a : ∀ Y : ℝ, Y*2^g = lo → drop Y ≤ 2^(K+1)) (b : ∀ Y : ℝ, Y*2^g = ((hi-1 : ℤ) : ℝ) → 2^K ≤ drop Y) :
    2^K ≤ drop X ∧ drop X ≤ 2^(K+1) := by
  have G0 : (0:ℝ) < 2^g := by positivity
  have x1 : (lo:ℝ)/2^g ≤ X := by rw [div_le_iff₀ G0, hX]; exact_mod_cast h1
  have x2 : X ≤ ((hi-1 : ℤ) : ℝ)/2^g := by rw [le_div_iff₀ G0, hX]; exact_mod_cast (by omega : s ≤ hi-1)
  exact ⟨(b _ (div_mul_cancel₀ _ G0.ne')).trans (drop_mono x2), (drop_mono x1).trans (a _ (div_mul_cancel₀ _ G0.ne'))⟩

/-! One input of a sweep. -/

/-- The error of the series branch, relative to `lam*alpha*|x|` and in units of `2^-48`. -/
noncomputable def nearError (a : ℝ) : ℝ := 912/100 + 74/10*a + 1803000*a^3

/-- The separation leaves room for it. -/
theorem near_room {g : ℕ} {a : ℝ} (g1 : 29 ≤ g) (a0 : 0 ≤ a) (ha : a ≤ 2^24/2^g) : nearError a + 1/4 ≤ relOf g/4 ∧ a ≤ 1/32 := by
  have key {n : ℕ} {t : ℝ} (hn : n ≤ g) (t0 : 0 ≤ t) (e : t*2^n = 2^24) : a ≤ t := by
    refine ha.trans ?_
    rw [div_le_iff₀ (by positivity), ← e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) t0
  have mono {t : ℝ} (h : a ≤ t) : nearError a ≤ nearError t := by unfold nearError; gcongr
  have a32 := key (t := 1/32) g1 (by norm_num) (by norm_num)
  refine ⟨?_, a32⟩
  unfold relOf
  by_cases h1 : g = 29
  · rw [ite_eq_left h1]; refine (add_le_add (mono a32) le_rfl).trans ?_; unfold nearError; norm_num
  rw [ite_eq_right h1]
  by_cases h2 : g = 30
  · rw [ite_eq_left h2]
    refine (add_le_add (mono (key (n := 30) (t := 1/64) (by omega) (by norm_num) (by norm_num))) le_rfl).trans ?_; unfold nearError; norm_num
  rw [ite_eq_right h2]
  by_cases h3 : g = 31
  · rw [ite_eq_left h3]
    refine (add_le_add (mono (key (n := 31) (t := 1/128) (by omega) (by norm_num) (by norm_num))) le_rfl).trans ?_; unfold nearError; norm_num
  rw [ite_eq_right h3]
  refine (add_le_add (mono (key (n := 32) (t := 1/256) (by omega) (by norm_num) (by norm_num))) le_rfl).trans ?_; unfold nearError; norm_num

theorem coarse_size : 1758/1000 ≤ (coarse:ℝ)/2^64 ∧ (coarse:ℝ)/2^64 ≤ 17582/10000 := by
  unfold coarse; norm_num

/-- **An input that the sweep of a patch clears.** `W` is the computed value. -/
theorem patch_step {r : Patch} (fits : patchFits r = true) (swept : r.swept = true) {s : ℤ} (lo : r.lo ≤ s) (hi : s < r.hi)
    (soft : (s - r.lo).toNat ∉ r.skip) {X W a : ℝ} (hX : X*2^r.g = s) (ha : |X| = a) {y : BitVec 32} (N : Nearest W y)
    (hW : |W - drop X| ≤ lam*alpha*(a*nearError a/2^48)) : Nearest (drop X) y := by
  unfold patchFits at fits
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fits
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rmix, rd⟩, rrel⟩, ok⟩, g1⟩, g2⟩, l1⟩, l2⟩, k1⟩, e1⟩, e2⟩ := fits
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = r.K - 64 := ⟨_, rfl⟩
  have rK : r.K = K + 64 := by omega
  rw [← hK] at k1 e1 e2
  obtain ⟨b1, b2⟩ := in_binade (K := K) hX lo hi (fun Y hY => near_hi (by omega) hY e1) (fun Y hY => near_lo (by omega) hY e2)
  have G0 : (0:ℝ) < 2^r.g := by positivity
  have a0 : 0 ≤ a := ha ▸ abs_nonneg _
  have at' : a ≤ 2^24/2^r.g := by
    rw [← ha, abs_input hX]
    have : ((s.natAbs : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast (by omega : s.natAbs ≤ 2^24)
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    gcongr
  obtain ⟨room, a32⟩ := near_room g1 a0 at'
  have X0 : X ≤ 0 := by
    have : X*2^r.g < 0 := by rw [hX]; exact_mod_cast (by omega : s < 0)
    by_contra n
    have := mul_pos (not_le.mp n) G0
    linarith
  have an : a = -X := by rw [← ha, abs_of_nonpos X0]
  have ap : 0 < a := by
    refine lt_of_le_of_ne a0 fun z => ?_
    have x0 : X = 0 := by linarith
    rw [x0, zero_mul] at hX
    have : s = 0 := by exact_mod_cast hX.symm
    omega
  have o := one_sub X0
  obtain ⟨c1, c2⟩ := coarse_size
  have cn := coarse_near
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = (coarse:ℝ)/2^64 := ⟨_, rfl⟩
  rw [← hcc] at c1 c2 cn
  have T64 : (0:ℝ) < 2^64 := by positivity
  have ec : (coarse:ℝ) = cc*2^64 := by rw [hcc]; field_simp
  -- The polynomial against the exact value.
  have n := series_near (m := r.mix) (by rw [ha]; linarith) hX
  rw [rmix, coarse_mix, ha] at n
  have ab : |((mix.a : ℤ) : ℝ)| + |((mix.b : ℤ) : ℝ)| = cc*2^64 := by
    unfold mix; push_cast; rw [abs_neg, Nat.abs_cast, abs_zero, add_zero, ec]
  rw [ab] at n
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((Poly.eval (mix.series r.g 0 inverse) s : ℤ) : ℝ)/2^(100+14*r.g)/2^64 := ⟨_, rfl⟩
  have n : |P - drop X| ≤ cc*(a^3/2^63) + 1/2^64*a := by
    have t1 : |P - cc*(1 - exp X)| ≤ cc*(a^3/2^63) := by
      rw [show P - cc*(1 - exp X) = (((Poly.eval (mix.series r.g 0 inverse) s : ℤ) : ℝ)/2^(100+14*r.g) - coarse*(1 - exp X))/2^64 by
        rw [hP, ec]; field_simp, abs_div, abs_of_pos T64, div_le_iff₀ T64]
      linarith
    have t2 : |(cc - lam*alpha)*(1 - exp X)| ≤ 1/2^64*a := by
      rw [abs_mul, abs_of_nonneg o.1]
      exact mul_le_mul cn (by rw [an]; exact o.2.1) o.1 (by positivity)
    have t := abs_add_le (P - cc*(1 - exp X)) ((cc - lam*alpha)*(1 - exp X))
    rw [show P - cc*(1 - exp X) + (cc - lam*alpha)*(1 - exp X) = P - drop X by unfold drop; ring] at t
    linarith
  -- The separation.
  have far : ∀ z : ℤ, z % 2 = 1 → relOf r.g*cc*(2^24/2^r.g)/2^50 ≤ |P - z*(2^K/2^24)| := by
    intro z hz
    have f := (Nat.cast_le (α := ℝ)).mpr (Patch.clear ok swept lo hi soft hz)
    rw [Nat.cast_natAbs, Int.cast_abs, rmix, rd, rrel, rK] at f
    have h4 : (((2:ℤ)^(76 + 14*(r.g:ℤ) + (K+64)).toNat : ℤ) : ℝ) = 2^(140 + 14*r.g)*2^K := by
      rw [Int.cast_pow, Int.cast_ofNat]
      exact split_power (by push_cast; ring) (by omega)
    rw [Int.cast_sub, Int.cast_mul, h4] at f
    have S : (0:ℝ) < 2^(100+14*r.g)*2^64 := by positivity
    have e : P - z*(2^K/2^24) = (((Poly.eval (mix.series r.g 0 inverse) s : ℤ) : ℝ) - z*(2^(140+14*r.g)*2^K))/(2^(100+14*r.g)*2^64) := by
      rw [hP, show 140+14*r.g = 40+(100+14*r.g) by ring, pow_add 2 40]; field_simp
    rw [e, abs_div, abs_of_pos S, le_div_iff₀ S]
    refine le_trans (le_of_eq ?_) f
    push_cast
    rw [ec, show 50+24*1+(14-1)*r.g = 74+13*r.g by omega, show 100+14*r.g = 100+(r.g+13*r.g) by ring, pow_add 2 100, pow_add 2 r.g,
      pow_add 2 74]
    field_simp
  -- The size of the errors.
  have A0 : 0 < lam*alpha := mul_pos lam_pos alpha_pos
  have cn' := abs_le.mp cn
  have ne0 : 0 ≤ nearError a := by unfold nearError; positivity
  have ne1 : nearError a ≤ 66 := by
    have : (relOf r.g : ℝ) ≤ 264 := by unfold relOf; split_ifs <;> norm_num
    linarith
  refine sep_nearest N (by omega) b1 b2 n hW far ?_ ?_
  · have h1 : lam*alpha*(a*nearError a/2^48) ≤ (cc + 1/2^64)*(a*nearError a/2^48) :=
      mul_le_mul_of_nonneg_right (by linarith [cn'.1]) (by positivity)
    have h2 : relOf r.g*cc*a/2^50 ≤ relOf r.g*cc*(2^24/2^r.g)/2^50 := by gcongr
    have h3 : cc*a*(nearError a + 1/4) ≤ cc*a*(relOf r.g/4) := mul_le_mul_of_nonneg_left room (by positivity)
    have h4 : 1/2^64*(a*nearError a/2^48) ≤ 1/2^64*(a*66/2^48) := by gcongr
    have h5 : cc*(a^3/2^63) ≤ 17582/10000*(a/2^63) := by
      have : a^3 ≤ a := by
        calc a^3 = a*a^2 := by ring
          _ ≤ a*1 := by gcongr; exact pow_le_one₀ a0 (by linarith)
          _ = a := mul_one a
      gcongr
    have h6 : 1758/1000*a ≤ cc*a := mul_le_mul_of_nonneg_right c1 a0
    have e1 : (cc + 1/2^64)*(a*nearError a/2^48) = cc*a*nearError a/2^48 + 1/2^64*(a*nearError a/2^48) := by ring
    have e2 : relOf r.g*cc*a/2^50 = cc*a*(relOf r.g/4)/2^48 := by ring
    have e3 : cc*a*(nearError a + 1/4) = cc*a*nearError a + cc*a/4 := by ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    generalize cc*a*nearError a = u at *
    generalize cc*a*(relOf r.g/4) = v at *
    generalize cc*(a^3/2^63) = w at *
    generalize cc*a = q at *
    refine lt_of_lt_of_le ?_ h2
    refine lt_of_le_of_lt (add_le_add le_rfl h1) ?_
    have : u/2^48 + q/4/2^48 ≤ v/2^48 := by rw [← add_div]; gcongr
    norm_num at *; linarith
  · have half : a/2 ≤ 1 - exp X := by
      rw [an]; exact below_line (by linarith) (by linarith)
    have d : lam*alpha*(a/2) ≤ 2^(K+1) := le_trans (mul_le_mul_of_nonneg_left half A0.le) b2
    rw [zpow_add_one₀ (by norm_num)] at d
    have K0 : (0:ℝ) < 2^K := by positivity
    calc lam*alpha*(a*nearError a/2^48) ≤ lam*alpha*(a*66/2^48) := by gcongr
      _ = lam*alpha*(a/2)*(132/2^48) := by ring
      _ ≤ 2^K*2*(132/2^48) := mul_le_mul_of_nonneg_right d (by positivity)
      _ = 2^K*(264/2^48) := by ring
      _ ≤ 2^K*(1/2^27) := mul_le_mul_of_nonneg_left (by norm_num) K0.le
      _ = _ := by ring

/-- **An input that the sweep of a span clears.** -/
theorem span_step {r : Span} (fits : spanFits r = true) (swept : r.part 0 r.count = true) {s : ℤ} (lo : r.lo ≤ s) (hi : s < r.hi)
    (soft : (s - r.lo).toNat ∉ r.skip) {X W : ℝ} (hX : X*2^r.g = s) {y : BitVec 32} (N : Nearest W y)
    (hW : |W - drop X| ≤ lam*alpha*(((1095/100 + 5*2^(24-r.g))*exp X + 71/10)/2^48)) : Nearest (drop X) y := by
  unfold spanFits at fits
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fits
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rmix, r1⟩, r2⟩, ok⟩, g1⟩, g2⟩, l1⟩, l2⟩, k1⟩, -⟩, e1⟩, e2⟩ := fits
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = r.K - 64 := ⟨_, rfl⟩
  have rK : r.K = K + 64 := by omega
  rw [← hK] at k1 e1 e2
  obtain ⟨b1, b2⟩ := in_binade (K := K) hX lo hi (fun Y hY => far_hi (by omega) hY e1) (fun Y hY => far_lo (by omega) hY e2)
  have G0 : (0:ℝ) < 2^r.g := by positivity
  have x32 : |X| ≤ 32 := by
    rw [abs_input hX, div_le_iff₀ G0]
    have : ((s.natAbs : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast (by omega : s.natAbs ≤ 2^24)
    refine this.trans ?_
    calc ((2^24 : ℕ) : ℝ) = 32*2^19 := by norm_num
      _ ≤ 32*2^r.g := by gcongr; norm_num
  have away : X ≤ -(1/32) := by
    have a : (s:ℝ) ≤ -2^23 := by exact_mod_cast (by omega : s ≤ -2^23)
    have b : (2:ℝ)^r.g ≤ 2^28 := pow_le_pow_right₀ (by norm_num) g2
    rw [← hX] at a
    by_contra n
    have : -(1/32)*2^r.g < X*2^r.g := mul_lt_mul_of_pos_right (not_le.mp n) G0
    norm_num at *; linarith
  have E0 := exp_pos X
  have E1 : exp X ≤ 97/100 := by
    have a := add_one_le_exp (-X)
    have b : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
    by_contra m
    have m := mul_lt_mul_of_pos_right (not_le.mp m) (exp_pos (-X))
    rw [b] at m
    linarith
  obtain ⟨c1, c2⟩ := coarse_size
  have cn := coarse_near
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = (coarse:ℝ)/2^64 := ⟨_, rfl⟩
  rw [← hcc] at c1 c2 cn
  have T64 : (0:ℝ) < 2^64 := by positivity
  have ec : (coarse:ℝ) = cc*2^64 := by rw [hcc]; field_simp
  have step : (r.step:ℝ)*s/2^80 = X := by
    unfold Span.step
    rw [← hX, show (2:ℝ)^80 = 2^(80-r.g)*2^r.g by rw [← pow_add]; congr 1; omega]
    push_cast; field_simp
  obtain ⟨c, d1, d2, far⟩ := Span.clear ok swept lo hi soft
  obtain ⟨inside, size', near⟩ := cell_at (x32.trans (by norm_num)) step d1 d2
  have l := ln2_bounds
  have cell : -64 ≤ c/32 ∧ c/32 ≤ 63 := by
    have b := abs_le.mp (inside_bound inside)
    have x := abs_le.mp x32
    have c3 : (-4000:ℝ) < 2*c+1 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ log 2/64 by linarith [l.1])
      linarith [l.1]
    have c4 : (2*c+1 : ℝ) < 4000 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ log 2/64 by linarith [l.1])
      linarith [l.1]
    have c3 : (-4000:ℤ) < 2*c+1 := by exact_mod_cast c3
    have c4 : (2*c+1 : ℤ) < 4000 := by exact_mod_cast c4
    omega
  have T := (term_near inside size' near cell.1).2
  have n := Expm1.line_near (m := r.mix) inside size' near cell.1 cell.2
  rw [rmix, coarse_mix] at n
  have ab : |((mix.a : ℤ) : ℝ)| * exp X + |((mix.b : ℤ) : ℝ)| * exp (-X) = cc*2^64*exp X := by
    unfold mix; push_cast; rw [abs_neg, Nat.abs_cast, abs_zero, zero_mul, add_zero, ec]
  rw [ab] at n
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((Poly.eval (mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612/2^64 := ⟨_, rfl⟩
  have o := one_sub (by linarith : X ≤ 0)
  have n : |P - drop X| ≤ 9/10/2^48*(cc*exp X) + 1/2^64*1 := by
    have t1 : |P - cc*(1 - exp X)| ≤ 9/10/2^48*(cc*exp X) := by
      rw [show P - cc*(1 - exp X) = (((Poly.eval (mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^612 - coarse*(1 - exp X))/2^64 by
        rw [hP, ec]; field_simp, abs_div, abs_of_pos T64, div_le_iff₀ T64]
      norm_num at n ⊢; linarith
    have t2 : |(cc - lam*alpha)*(1 - exp X)| ≤ 1/2^64*1 := by
      rw [abs_mul, abs_of_nonneg o.1]
      exact mul_le_mul cn o.2.2 o.1 (by positivity)
    have t := abs_add_le (P - cc*(1 - exp X)) ((cc - lam*alpha)*(1 - exp X))
    rw [show P - cc*(1 - exp X) + (cc - lam*alpha)*(1 - exp X) = P - drop X by unfold drop; ring] at t
    linarith
  have far : ∀ z : ℤ, z % 2 = 1 → cc*(988/1000*slopeOf r.g*exp X + 30)/2^50 ≤ |P - z*(2^K/2^24)| := by
    intro z hz
    have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
    rw [Nat.cast_natAbs, Int.cast_abs, gap_real, rmix, r1, r2, rK] at f
    have h4 : (((2:ℤ)^(588 + (K+64)).toNat : ℤ) : ℝ) = 2^652*2^K := by
      rw [Int.cast_pow, Int.cast_ofNat]
      exact split_power (by push_cast; ring) (by omega)
    rw [Int.cast_sub, Int.cast_mul, h4] at f
    have p1 : (2:ℝ)^612 = 2^164*(2^398*2^50) := by rw [← pow_add, ← pow_add]
    have p2 : (2:ℝ)^652 = 2^164*(2^398*2^90) := by rw [← pow_add, ← pow_add]
    rw [p2] at f
    rw [p1] at hP
    generalize ((Poly.eval (mix.line c) (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = V at *
    generalize ((weight c : ℤ) : ℝ) = w at *
    have A0 : (0:ℝ) < 2^164 := by positivity
    have B0 : (0:ℝ) < 2^398 := by positivity
    generalize (2:ℝ)^164 = A at *
    generalize (2:ℝ)^398 = B at *
    have S : 0 < A*(B*2^50)*2^64 := by positivity
    have e : P - z*(2^K/2^24) = (V - z*(A*(B*2^90)*2^K))/(A*(B*2^50)*2^64) := by
      rw [hP]; field_simp
    rw [e, abs_div, abs_of_pos S, le_div_iff₀ S]
    refine le_trans ?_ f
    have T' : 988/1000*exp X*A ≤ w := by
      rw [le_div_iff₀ A0] at T; norm_num at T ⊢; linarith
    push_cast
    rw [ec]
    have k0 : (0:ℝ) ≤ slopeOf r.g*(cc*2^64) := by positivity
    have T2 := mul_le_mul_of_nonneg_right T' k0
    calc cc*(988/1000*slopeOf r.g*exp X + 30)/2^50*(A*(B*2^50)*2^64) =
          (988/1000*exp X*A*(slopeOf r.g*(cc*2^64)) + A*(30*(cc*2^64)))*B := by field_simp
      _ ≤ _ := by gcongr
  -- The size of the errors.
  have cn' := abs_le.mp cn
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2^(24-r.g) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have p1 : p ≤ 32 := by
    rw [hp]
    calc _ ≤ (2:ℝ)^5 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have sl : (slopeOf r.g : ℝ) = 50 + 21*p := by unfold slopeOf; push_cast; rw [hp]
  rw [← hp] at hW
  rw [sl] at far
  have pE : 0 ≤ p*exp X := by positivity
  have pE1 : p*exp X ≤ 32*1 := mul_le_mul p1 (by linarith) E0.le (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1095/100 + 5*p)*exp X + 71/10 := ⟨_, rfl⟩
  rw [← hQ] at hW
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have Q1 : Q ≤ 180 := by rw [hQ]; linarith
  have h1 : lam*alpha*(Q/2^48) ≤ (cc + 1/2^64)*(Q/2^48) := mul_le_mul_of_nonneg_right (by linarith [cn'.1]) (by positivity)
  refine sep_nearest N (by omega) b1 b2 n hW far ?_ ?_
  · refine lt_of_le_of_lt (add_le_add le_rfl h1) ?_
    have h2 : 1/2^64*(Q/2^48) ≤ 1/2^64*(180/2^48) := by gcongr
    have e1 : (cc + 1/2^64)*(Q/2^48) = cc*((1095/100 + 5*p)*exp X + 71/10)/2^48 + 1/2^64*(Q/2^48) := by rw [hQ]; ring
    rw [e1]
    have h3 : cc*(9/10*exp X + ((1095/100 + 5*p)*exp X + 71/10) + 4/10) ≤ cc*(988/1000*(50 + 21*p)*exp X + 30)/4 := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      linarith
    have e2 : 9/10/2^48*(cc*exp X) + 1/2^64*1 + (cc*((1095/100 + 5*p)*exp X + 71/10)/2^48 + 1/2^64*(Q/2^48)) =
      cc*(9/10*exp X + ((1095/100 + 5*p)*exp X + 71/10) + 4/10)/2^48 + (1/2^64 + 1/2^64*(Q/2^48) - cc*(4/10)/2^48) := by ring
    have e3 : cc*(988/1000*(50 + 21*p)*exp X + 30)/2^50 = cc*(988/1000*(50 + 21*p)*exp X + 30)/4/2^48 := by ring
    rw [e2, e3]
    have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 2^48)
    have h5 : 1/2^64 + 1/2^64*(Q/2^48) - cc*(4/10)/2^48 < 0 := by norm_num at *; linarith
    linarith
  · have d : 175/100*(3/100) ≤ (2:ℝ)^(K+1) := by
      refine le_trans ?_ b2
      unfold drop
      refine mul_le_mul ?_ (by linarith) (by norm_num) (mul_pos lam_pos alpha_pos).le
      norm_num at cn' ⊢; linarith [cn'.2]
    rw [zpow_add_one₀ (by norm_num)] at d
    refine h1.trans ?_
    have : (cc + 1/2^64)*(Q/2^48) ≤ 2*(180/2^48) := by
      refine mul_le_mul ?_ (by gcongr) (by positivity) (by norm_num)
      norm_num; linarith
    refine this.trans ?_
    norm_num at d ⊢; linarith

end AsIfReal.Selu
