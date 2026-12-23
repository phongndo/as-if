import AsIfReal.SeluLine
import AsIfReal.SeluValue
import AsIfReal.SeluCheck
import AsIf.MathCore.SeluBranch
import AsIf.MathCore.SeluTable
import Mathlib.Analysis.Complex.ExponentialBounds

/-! **The C function `as_if_seluf_cr` rounds the scaled exponential linear unit correctly for every binary32
input**: `lam*x` for positive `x`, and `lam*alpha*(e^x - 1)` below. The constants `lam` and `alpha` are the exact
real numbers of `AsIfReal.SeluConst`. -/

namespace AsIfReal.Selu
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Selu Real
open Sqrt1pm1 (real_code finite_of)
open Softsign (dv Ok)

set_option maxRecDepth 10000

variable {x : W}

theorem mag_pos (h : x.toNat % 2^31 ≠ 0) : 0 < |real x| := by
  have := val_code x
  have pos : value F.n 0 < value F.n (x.toNat % 2^31) := value_strict (Nat.pos_of_ne_zero h)
  rw [value_low (by norm_num)] at pos
  unfold real
  refine abs_pos.mpr (div_ne_zero ?_ (by positivity))
  exact_mod_cast (by omega : val x ≠ 0)

/-- A negative value and its word. -/
theorem neg_rounds {X : ℝ} {y : W} (X0 : X < 0) (sy : 2^31 ≤ y.toNat) (N : Nearest (drop X) (y &&& 0x7fffffff#32)) :
    Rounds (lam*alpha*(exp X - 1)) y := by
  have e : -(lam*alpha*(exp X - 1)) = drop X := by unfold drop; ring
  refine .inr ⟨?_, sy, by rw [e]; exact N⟩
  exact mul_neg_of_pos_of_neg (mul_pos lam_pos alpha_pos) (by linarith [Expm1.exp_below X0])

/-! Positive inputs. -/

theorem lam_sum : ((val 0x3f867d5f#32 + val 0xb3156eed#32 + val 0x260b7e3f#32) - (lamQ:ℤ)*2^48).natAbs ≤ 2^75 := by decide +kernel
theorem la_sum : ((val 0x3fe10966#32 + val 0x32c81e06#32 + val 0x258828b1#32) - (laQ:ℤ)*2^48).natAbs ≤ 2^75 := by decide +kernel

/-- A subnormal input whose product lies near a midpoint. -/
theorem low_point {c T : ℝ} {m : ℕ} {y : W} (y0 : 0 < y.toNat) (y1 : y.toNat < 2^23) (n : |T - c*(m/2^149)| ≤ 1/2^240)
    (lo : (2*y.toNat - 1 : ℝ)/2 + 1/2^60 ≤ c*m) (hi : c*m + 1/2^60 ≤ (2*y.toNat + 1 : ℝ)/2) : Nearest T y := by
  have cu (i : ℕ) (h : i + 1 < 2^24) : cut i = ((2*i+1 : ℕ) : ℝ)/2^150 := by
    unfold cut mid; rw [value_low (by omega), value_low (by omega)]; congr 2; omega
  obtain ⟨n1, n2⟩ := abs_le.mp n
  have e : c*(m/2^149) = c*m/2^149 := by ring
  rw [e] at n1 n2
  clear n e
  have l := div_le_div_of_nonneg_right lo (by positivity : (0:ℝ) ≤ 2^149)
  have h := div_le_div_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2^149)
  refine nearest_between (by omega) y0 ?_ ?_
  · rw [cu _ (by omega), show 2*(y.toNat-1)+1 = 2*y.toNat-1 by omega, Nat.cast_sub (by omega)]
    push_cast
    generalize (y.toNat : ℝ) = Y at *
    generalize c*m = q at *
    norm_num at *; linarith
  · rw [cu _ (by omega)]
    push_cast
    generalize (y.toNat : ℝ) = Y at *
    generalize c*m = q at *
    norm_num at *; linarith

theorem positive_rounds (h0 : 0 < x.toNat) (hi : x.toNat < 0x7f800000) : Rounds (lam*real x) (as_if_seluf_cr x) := by
  have m : x.toNat % 2^31 = x.toNat := Nat.mod_eq_of_lt (by omega)
  have fx := finite_of (x := x) (by omega)
  have rx := (real_code x).1 (by omega)
  have sgn : (2^31 ≤ (127#32 <<< 23 : W).toNat ↔ 2^31 ≤ x.toNat) := by
    rw [show (127#32 <<< 23 : W).toNat = 0x3f800000 by decide]; omega
  have va : (val x).natAbs = value F.n x.toNat := by rw [(val_code x).1, m]
  by_cases p : x.toNat = 3510691
  · -- The one input close to a midpoint.
    have ex : x = 0x003591a3#32 := BitVec.eq_of_toNat_eq p
    have r : real x = (3510691 : ℕ)/2^149 := by
      rw [ex]; unfold real; rw [show val 0x003591a3#32 = (3510691 : ℕ) by decide +kernel]; norm_num
    rw [ex, low_points.2, ← ex, r]
    have n := abs_le.mp lam_near
    unfold lamQ at n
    refine .inl ⟨mul_pos lam_pos (by positivity), low_point (c := lam) (m := 3510691) (by decide) (by decide) ?_ ?_ ?_⟩
    · rw [_root_.sub_self, abs_zero]; positivity
    · rw [show (0x003848ee#32 : W).toNat = 3688686 by decide]; norm_num at *; linarith
    · rw [show (0x003848ee#32 : W).toNat = 3688686 by decide]; norm_num at *; linarith
  have done {y : W} {E : ℕ} (O : Once 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 x y E) (hE : E ≤ 838861)
      (hE' : 2^23 ≤ x.toNat → E ≤ 1) : Rounds (lam*real x) y :=
    once_rounds lam_lines O lam_sum (by omega) (by omega) (by omega) (s := 0) le_rfl (fun _ => ⟨hE, by positivity⟩)
      (fun h => ⟨hE' (by omega), by norm_num⟩) (by rw [_root_.sub_self, abs_zero, zero_mul])
  rw [of_positive h0 hi.le, positive, mag_beq_f (by change _ ≠ 0x7f800000; omega), cond_f]
  by_cases c1 : 0x7f700000 ≤ x.toNat
  · rw [ule_mag_t (by change 0x7f700000 ≤ _; omega), cond_t]
    exact done (top_once c1 hi) (by norm_num) (fun _ => le_rfl)
  rw [ule_mag_f (by change _ < 0x7f700000; omega), cond_f]
  by_cases c2 : x.toNat < 2^23
  · rw [mag_ult_t (by change _ < 0x800000; omega), cond_t]
    exact done (low_once lam_words (.inl (by decide)) sgn (by omega) (by omega)) le_rfl (fun h => by omega)
  rw [mag_ult_f (by change 0x800000 ≤ _; omega), cond_f]
  by_cases c3 : x.toNat < 0x1c000000
  · rw [mag_ult_t (by change _ < 0x1c000000; omega), cond_t]
    exact done (scaled_once lam_words (.inl (by decide)) sgn (by omega) (by omega)) (by norm_num) (fun _ => le_rfl)
  rw [mag_ult_f (by change 0x1c000000 ≤ _; omega), cond_f]
  have v1 : value F.n 0x1c000000 ≤ value F.n x.toNat := value_le.mpr (by omega)
  have v2 : value F.n x.toNat ≤ value F.n 0x7f700000 := value_le.mpr (by omega)
  rw [show value F.n 0x1c000000 = 2^78 by decide +kernel] at v1
  rw [show value F.n 0x7f700000 = 15*2^273 by decide +kernel] at v2
  refine done (direct lam_words fx (by omega) ?_ ?_) (by norm_num) (fun _ => le_rfl)
  · rw [va, show (val 0x3f867d5f#32).natAbs = 0x867d5f*2^126 by decide +kernel]
    exact (Nat.mul_le_mul_left _ v2).trans (by decide +kernel)
  · rw [va]; exact v2.trans (by decide +kernel)

/-! Negative inputs. -/

/-- `e^x - 1` is `x` for tiny `x`. -/
theorem tiny_near {t : ℝ} (h : |real x| ≤ t) (t1 : t ≤ 1) :
    |lam*alpha*(exp (real x) - 1) - lam*alpha*real x| ≤ 2*t*|real x| := by
  have b := abs_exp_sub_one_sub_id_le (h.trans t1)
  have A := la_pair
  rw [show lam*alpha*(exp (real x) - 1) - lam*alpha*real x = lam*alpha*(exp (real x) - 1 - real x) by ring, abs_mul,
    abs_of_pos (mul_pos lam_pos alpha_pos)]
  have s : real x^2 ≤ t*|real x| := by
    rw [← sq_abs, pow_two]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  calc lam*alpha*|exp (real x) - 1 - real x| ≤ 2*(t*|real x|) :=
        mul_le_mul (by linarith [A.2.2.2.2.2]) (b.trans s) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

theorem mag_le {n : ℕ} {t : ℝ} (h : x.toNat % 2^31 ≤ n) (e : (value F.n n : ℝ)/2^149 ≤ t) : |real x| ≤ t := by
  refine le_trans ?_ e
  unfold real
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), Softsign.abs_int, (val_code x).1]
  have : (value F.n (x.toNat % 2^31) : ℝ) ≤ value F.n n := by exact_mod_cast value_le.mpr h
  gcongr
theorem mag_ge {n : ℕ} {t : ℝ} (h : n ≤ x.toNat % 2^31) (e : t ≤ (value F.n n : ℝ)/2^149) : t ≤ |real x| := by
  refine le_trans e ?_
  unfold real
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), Softsign.abs_int, (val_code x).1]
  have : (value F.n n : ℝ) ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast value_le.mpr h
  gcongr

/-- `-2^-51 < x < 0`. -/
theorem tiny_rounds (neg : 2^31 ≤ x.toNat) (h0 : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x26000000) (soft : x.toNat % 2^31 ≠ 3758917) :
    Rounds (lam*alpha*(exp (real x) - 1)) (negative x) := by
  have fx := finite_of (x := x) (by omega)
  have sgn : (2^31 ≤ (0x80000000#32 ||| (127#32 <<< 23) : W).toNat ↔ 2^31 ≤ x.toNat) := by
    rw [show (0x80000000#32 ||| (127#32 <<< 23) : W).toNat = 0xbf800000 by decide]; omega
  have va : (val x).natAbs = value F.n (x.toNat % 2^31) := (val_code x).1
  unfold negative
  by_cases c2 : x.toNat % 2^31 < 2^23
  · rw [mag_ult_t (by change _ < 0x800000; omega), cond_t]
    have t := mag_le (x := x) (t := 1/2^126) (n := 2^23) (by omega) (by rw [show value F.n (2^23) = 2^23 by decide +kernel]; norm_num)
    exact once_rounds la_lines (low_once la_words (.inr (by decide)) sgn h0 (by omega)) la_sum h0 (by omega) soft (s := 2*(1/2^126)) (by positivity)
      (fun _ => ⟨le_rfl, by norm_num⟩) (fun h => by omega) (tiny_near t (by norm_num))
  rw [mag_ult_f (by change 0x800000 ≤ _; omega), cond_f]
  have t := mag_le (x := x) (t := 1/2^51) (n := 0x26000000) (by omega) (by rw [show value F.n 0x26000000 = 2^98 by decide +kernel]; norm_num)
  have done {y : W} (O : Once 0x3fe10966#32 0x32c81e06#32 0x258828b1#32 x y 1) : Rounds (lam*alpha*(exp (real x) - 1)) y :=
    once_rounds la_lines O la_sum h0 (by omega) soft (s := 2*(1/2^51)) (by positivity)
      (fun h => by omega) (fun _ => ⟨le_rfl, by norm_num⟩) (tiny_near t (by norm_num))
  by_cases c3 : x.toNat % 2^31 < 0x1c000000
  · rw [mag_ult_t (by change _ < 0x1c000000; omega), cond_t]
    exact done (scaled_once la_words (.inr (by decide)) sgn (by omega) (by omega))
  rw [mag_ult_f (by change 0x1c000000 ≤ _; omega), cond_f, mag_ult_t (by change _ < 0x26000000; omega), cond_t]
  have v1 : value F.n 0x1c000000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
  have v2 : value F.n (x.toNat % 2^31) ≤ value F.n 0x26000000 := value_le.mpr (by omega)
  rw [show value F.n 0x1c000000 = 2^78 by decide +kernel] at v1
  rw [show value F.n 0x26000000 = 2^98 by decide +kernel] at v2
  exact done (direct la_words fx (by omega) (no_top la_words.words (by omega)) (by omega))

/-- The input as `s/2^g`. -/
theorem scale_of (neg : 2^31 ≤ x.toNat) (lo : 76*2^23 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x41a00000) :
    real x*2^(150 - x.toNat % 2^31 / 2^23) = ((-((2^23 + x.toNat % 2^23 : ℕ) : ℤ) : ℤ) : ℝ) ∧
      AsIf.Exp.wordOf (150 - x.toNat % 2^31 / 2^23) (-((2^23 + x.toNat % 2^23 : ℕ) : ℤ)) = x := by
  constructor
  · have f := Hypot1.abs_fields (x := x) (by omega)
    rw [(real_code x).2 neg]
    obtain ⟨g, hg⟩ : ∃ g, x.toNat % 2^31 / 2^23 + g = 150 := ⟨150 - x.toNat % 2^31 / 2^23, by omega⟩
    rw [show 150 - x.toNat % 2^31 / 2^23 = g by omega]
    generalize x.toNat % 2^31 / 2^23 = b at *
    rw [← hg, pow_add] at f
    have P : (0:ℝ) < 2^b := by positivity
    have : |real x| *2^g = ((2^23 + x.toNat % 2^23 : ℕ) : ℝ) := mul_right_cancel₀ P.ne' (by rw [← f]; ring)
    rw [neg_mul, this, Int.cast_neg, Int.cast_natCast]
  · have := x.isLt
    unfold AsIf.Exp.wordOf
    apply BitVec.eq_of_toNat_eq
    rw [decide_eq_true (by omega), cond_t, BitVec.toNat_ofNat, Int.natAbs_neg, Int.natAbs_natCast]
    omega

/-- `-20 < x ≤ -2^-51`, outside the table. -/
theorem main_rounds (neg : 2^31 ≤ x.toNat) (lo : 76*2^23 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x41a00000) (soft : x ∉ hardWords) :
    Rounds (lam*alpha*(exp (real x) - 1)) (outcome x) := by
  have fx := finite_of (x := x) (by omega)
  obtain ⟨hX, w⟩ := scale_of neg lo hi
  have X0 : real x < 0 := by rw [(real_code x).2 neg]; linarith [mag_pos (x := x) (by omega)]
  have A0 : 0 < lam*alpha := mul_pos lam_pos alpha_pos
  obtain ⟨g, hg⟩ : ∃ g, g = 150 - x.toNat % 2^31 / 2^23 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = -((2^23 + x.toNat % 2^23 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hg, ← hs] at hX w
  -- What remains when the value is known.
  have finish {r : DF} {e2 : ℝ} (o : outcome x = fadd r.hi r.lo) (or : Ok r) (n : |dv r - lam*alpha*(exp (real x) - 1)| ≤ e2)
      (small : e2 < drop (real x)) (step : ∀ y : W, ∀ W : ℝ, |W - drop (real x)| ≤ e2 → Nearest W y →
        ((outcome x).toNat % 2^31 = y.toNat) → Nearest (drop (real x)) y) : Rounds (lam*alpha*(exp (real x) - 1)) (outcome x) := by
    have d : lam*alpha*(exp (real x) - 1) = -drop (real x) := by unfold drop; ring
    rw [d, sub_neg_eq_add] at n
    have n' := abs_le.mp n
    have v : dv r < 0 := by linarith [n'.2]
    have N := Softsign.nearest_sum or.hi or.lo (ne_of_lt v)
    rw [← o] at N
    rcases N with N | N
    · exact absurd N.1 (not_lt.mpr v.le)
    · refine neg_rounds X0 N.2.1 (step _ (-(real r.hi + real r.lo)) ?_ N.2.2 (by rw [mag_eq]))
      rw [show -(real r.hi + real r.lo) - drop (real x) = -(dv r + drop (real x)) by unfold dv; ring, abs_neg]; exact n
  by_cases c : x.toNat % 2^31 < 0x3d000000
  · -- The series.
    have o : outcome x = fadd (near x).hi (near x).lo := by
      unfold outcome; rw [mag_ult_t (by change _ < 0x3d000000; exact c), cond_t]
    have a1 := mag_le (x := x) (t := 1/32) (n := 0x3d000000) (by omega) (by rw [show value F.n 0x3d000000 = 2^144 by decide +kernel]; norm_num)
    have a2 := mag_ge (x := x) (t := 1/2^51) (n := 76*2^23) (by omega) (by rw [show value F.n (76*2^23) = 2^98 by decide +kernel]; norm_num)
    obtain ⟨or, n⟩ := near_value fx rfl a1 a2
    change _ ≤ lam*alpha*(|real x| *nearError |real x|/2^48) at n
    obtain ⟨r, mem, rg, rlo, rhi⟩ := find_patch (g := g) (s := s) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨swept, pts⟩ := all_patches r mem
    have fit := List.all_eq_true.mp patches_fit r mem
    have half : |real x|/2 ≤ 1 - exp (real x) := by
      rw [abs_of_neg X0]; rw [abs_of_neg X0] at a1; exact Expm1.below_line X0 (by linarith)
    have a0 := abs_nonneg (real x)
    refine finish o or n ?_ fun y W hW N e => ?_
    · unfold drop
      refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ half) A0
      have : nearError |real x| ≤ nearError (1/32) := by unfold nearError; gcongr
      have h2 : nearError (1/32) ≤ 100 := by unfold nearError; norm_num
      have h3 : |real x| *nearError |real x| ≤ |real x| *100 := mul_le_mul_of_nonneg_left (this.trans h2) a0
      have : (0:ℝ) < 1/2^51 := by positivity
      norm_num at *; linarith
    · by_cases sk : (s - r.lo).toNat ∈ r.skip
      · have p := Power.of_pointRange pts sk rlo rhi
        rw [rg] at p
        have b := point_sound w soft p
        rw [e] at b
        exact ok_nearest hX b
      · exact patch_step fit swept rlo rhi sk (by rw [rg]; exact hX) rfl N hW
  · -- The exponential function.
    have o : outcome x = fadd (far x).hi (far x).lo := by
      unfold outcome; rw [mag_ult_f (by change 0x3d000000 ≤ _; omega), cond_f]
    have g2 : g ≤ 28 := by omega
    have g1 : 19 ≤ g := by omega
    have a1 : |real x| < 20 := by
      refine lt_of_le_of_lt (mag_le (x := x) (n := 0x419fffff) (by omega) le_rfl) ?_
      rw [show value F.n 0x419fffff = 10485759*2^130 by decide +kernel]; norm_num
    have a2 := mag_ge (x := x) (t := 1/32) (n := 0x3d000000) (by omega) (by rw [show value F.n 0x3d000000 = 2^144 by decide +kernel]; norm_num)
    rw [abs_of_neg X0] at a1 a2
    have size : (val x).natAbs ≤ 2^(149+(24-g)) := by
      rw [(val_code x).1, value_fields (by omega)]
      calc _ ≤ 2^24*2^(x.toNat % 2^31/2^23 - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2^(24 + (x.toNat % 2^31/2^23 - 1)) := by rw [pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨or, n⟩ := far_value fx (e := 24-g) (by omega) size (by linarith) (by linarith)
    obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span (g := g) (s := s) g1 g2 (by omega) (by omega) (fun h => by omega)
    obtain ⟨swept, pts⟩ := all_spans r mem
    have fit := List.all_eq_true.mp spans_fit r mem
    refine finish o or n ?_ fun y W hW N e => ?_
    · unfold drop
      refine mul_lt_mul_of_pos_left ?_ A0
      have E0 := exp_pos (real x)
      have p1 : (2:ℝ)^(24-g) ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (by omega)
      have e1 : exp (real x) ≤ 97/100 := by
        have a := add_one_le_exp (-real x)
        have b : exp (real x)*exp (-real x) = 1 := by rw [← exp_add]; simp
        by_contra m
        have m := mul_lt_mul_of_pos_right (not_le.mp m) (exp_pos (-real x))
        rw [b] at m
        linarith
      have h : (1095/100 + 5*2^(24-g))*exp (real x) ≤ (1095/100 + 5*2^5)*1 := mul_le_mul (by linarith) (by linarith) E0.le (by norm_num)
      norm_num at h ⊢; linarith
    · by_cases sk : (s - r.lo).toNat ∈ r.skip
      · have p := Power.of_pointRange pts sk rlo rhi
        rw [rg] at p
        have b := point_sound w soft p
        rw [e] at b
        exact ok_nearest hX b
      · exact span_step fit swept rlo rhi sk (by rw [rg]; exact hX) N (by rw [rg]; exact hW)

/-- The word next to `lam*alpha` serves every value that is up to `2^-27` smaller. -/
theorem bottom_nearest {t v : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1/2^27) (e : v = lam*alpha - t) : Nearest v 0x3fe10966#32 := by
  have n := abs_le.mp la_near
  unfold laQ at n
  subst e
  refine nearest_between (by decide) (by decide) ?_ ?_
  · unfold cut
    rw [show mid ((0x3fe10966#32 : W).toNat - 1) = 29496011*2^126 by decide +kernel]
    norm_num at *; linarith [n.1]
  · unfold cut
    rw [show mid ((0x3fe10966#32 : W).toNat) = 29496013*2^126 by decide +kernel]
    norm_num at *; linarith [n.2]

/-- `x ≤ -20`, where the result is the word next to `-lam*alpha`. -/
theorem bottom_rounds (h : real x ≤ -20) : Rounds (lam*alpha*(exp (real x) - 1)) 0xbfe10966#32 := by
  have E0 := exp_pos (real x)
  have E1 : exp (real x) ≤ 1/2^28 := by
    refine (exp_le_exp.mpr h).trans ?_
    rw [exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [show (20:ℝ) = ((20:ℕ):ℝ)*1 by norm_num, exp_natCast_mul]
    calc (2:ℝ)^28 ≤ 2.7^20 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by have := exp_one_gt_d9; norm_num at *; linarith) 20
  have A := la_pair.2.2.2.2
  have p : lam*alpha*exp (real x) ≤ 17581/10000*(1/2^28) := mul_le_mul A.2 E1 E0.le (by norm_num)
  refine neg_rounds (by linarith) (by decide) ?_
  rw [show (0xbfe10966#32 &&& 0x7fffffff#32 : W) = 0x3fe10966#32 by decide]
  exact bottom_nearest (mul_pos (mul_pos lam_pos alpha_pos) E0).le (p.trans (by norm_num)) (by unfold drop; ring)

/-- The inputs of the table. -/
theorem table_rounds (h : x ∈ hardWords) (neg : 2^31 ≤ x.toNat) : Rounds (lam*alpha*(exp (real x) - 1)) (as_if_seluf_cr x) := by
  have e := List.all_eq_true.mp entries_ok x h
  rw [Bool.or_eq_true, decide_eq_true_eq] at e
  rcases e with ex | e
  · -- The subnormal one.
    have r : real x = -((3758917 : ℕ)/2^149) := by
      rw [ex]; unfold real; rw [show val 0x80395b45#32 = -(3758917 : ℕ) by decide +kernel]; norm_num
    have ax : |real x| = (3758917 : ℕ)/2^149 := by rw [r, abs_neg]; exact abs_of_pos (by positivity)
    have t := tiny_near (x := x) (t := 1/2^127) (by rw [ax]; norm_num) (by norm_num)
    rw [ex, low_points.1, ← ex]
    refine neg_rounds (by rw [r]; exact neg_neg_of_pos (by positivity)) (by decide) ?_
    have n := abs_le.mp la_near
    unfold laQ at n
    rw [show (0x8064d6a5#32 &&& 0x7fffffff#32 : W) = 0x0064d6a5#32 by decide]
    refine low_point (c := lam*alpha) (m := 3758917) (by decide) (by decide) ?_ ?_ ?_
    · have d : drop (real x) - lam*alpha*((3758917 : ℕ)/2^149) = -(lam*alpha*(exp (real x) - 1) - lam*alpha*real x) := by
        unfold drop; rw [r]; ring
      rw [d, abs_neg]
      refine t.trans ?_
      rw [ax]; norm_num
    · rw [show (0x0064d6a5#32 : W).toNat = 6608549 by decide]; norm_num at *; linarith
    · rw [show (0x0064d6a5#32 : W).toNat = 6608549 by decide]; norm_num at *; linarith
  · unfold hardOk at e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨sy, lo⟩, hi⟩, k⟩ := e
    have X0 : real x < 0 := by rw [(real_code x).2 neg]; linarith [mag_pos (x := x) (by omega)]
    exact neg_rounds X0 sy (ok_nearest (scale_of neg lo hi).1 (by rw [mag_eq]; exact k))

end Selu

open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Selu Real

set_option maxRecDepth 10000

/-- **`as_if_seluf_cr` is correctly rounded.** For every finite input other than a zero, subnormals included, the result
is the binary32 number nearest to the real function, ties to even, with the sign of the exact value. From `2^128` on the
nearest number is infinity. A zero gives itself, with its sign. -/
theorem seluf_correct {x : BitVec 32} (fx : AsIf.EFT.Lane.finite x) : (real x = 0 ∧ as_if_seluf_cr x = x) ∨
    Rounds (if 0 < real x then Selu.lam*real x else Selu.lam*Selu.alpha*(exp (real x) - 1)) (as_if_seluf_cr x) := by
  have f := Exp.fields fx
  have lt := x.isLt
  by_cases z : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, of_zero z⟩
    have := (AsIf.EFT.Lane.val_code x).1
    rw [z, AsIf.EFT.Lane.value_low (by norm_num)] at this
    unfold real
    rw [Int.natAbs_eq_zero.mp this]; simp
  right
  have p := Selu.mag_pos z
  by_cases neg : 2^31 ≤ x.toNat
  · have r := (Sqrt1pm1.real_code x).2 neg
    rw [ite_eq_right (by rw [r]; linarith)]
    by_cases bot : 0x41a00000 ≤ x.toNat % 2^31
    · rw [of_bottom neg (by omega) bot]
      have := Selu.mag_ge (x := x) (t := 20) bot (by rw [show value F.n 0x41a00000 = 5*2^151 by decide +kernel]; norm_num)
      exact Selu.bottom_rounds (by rw [r]; linarith)
    by_cases hard : x ∈ hardWords
    · exact Selu.table_rounds hard neg
    rw [of_negative z neg (by omega) hard]
    by_cases t : x.toNat % 2^31 < 0x26000000
    · refine Selu.tiny_rounds neg z t fun e => hard ?_
      rw [show x = 0x80395b45#32 from BitVec.eq_of_toNat_eq (by change _ = 0x80395b45; omega)]
      decide +kernel
    · have o : negative x = outcome x := by
        unfold negative
        rw [mag_ult_f (by change 0x800000 ≤ _; omega), cond_f, mag_ult_f (by change 0x1c000000 ≤ _; omega), cond_f,
          mag_ult_f (by change 0x26000000 ≤ _; omega), cond_f]
      rw [o]
      exact Selu.main_rounds neg (by omega) (by omega) hard
  · have r := (Sqrt1pm1.real_code x).1 (by omega)
    rw [ite_eq_left (by rw [r]; exact p)]
    exact Selu.positive_rounds (by omega) (by omega)

/-- The statement leaves no choice: every other word fails it, so it rejects the wrong versions in
`AsIf.MathCore.SeluReject`. -/
theorem seluf_unique {x y : BitVec 32} (fx : AsIf.EFT.Lane.finite x) (ne : real x ≠ 0)
    (h : Rounds (if 0 < real x then Selu.lam*real x else Selu.lam*Selu.alpha*(exp (real x) - 1)) y) : y = as_if_seluf_cr x := by
  have c := (seluf_correct fx).resolve_left fun z => ne z.1
  generalize (if 0 < real x then Selu.lam*real x else Selu.lam*Selu.alpha*(exp (real x) - 1)) = v at *
  rcases h with ⟨p, h⟩ | ⟨n, s, h⟩ <;> rcases c with ⟨p', c⟩ | ⟨n', s', c⟩
  · exact h.unique c
  · linarith
  · linarith
  · have e := congrArg BitVec.toNat (h.unique c)
    rw [mag_eq, mag_eq] at e
    have := y.isLt
    have := (as_if_seluf_cr x).isLt
    exact BitVec.eq_of_toNat_eq (by omega)

/-- The remaining inputs: `seluf(+inf) = +inf`, `seluf(-inf)` is `-lam*alpha` rounded, and a NaN gives a NaN. -/
theorem seluf_special : as_if_seluf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    (as_if_seluf_cr 0xff800000#32 = 0xbfe10966#32 ∧ Rounds (-(Selu.lam*Selu.alpha)) 0xbfe10966#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_seluf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, ⟨of_bottom (by decide) (by decide) (by decide), .inr ⟨by linarith [Selu.la_pair.2.2.2.2.1], by decide, ?_⟩⟩, fun x h => ?_⟩
  · rw [neg_neg]; exact Selu.bottom_nearest (t := 0) le_rfl (by norm_num) (by ring)
  rw [of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
