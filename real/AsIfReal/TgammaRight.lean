import AsIfReal.TgammaPlus
import AsIf.MathCore.TgammaMain

/-!
The branches for `x >= 1/2` and for `2^-26 <= |x| < 1/2`.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg Softsign AsIfReal.Erf
open AsIfReal.Softplus (Rel rel_word)
open AsIfReal.Sigmoid1 (one_word zero_word)

set_option maxRecDepth 10000

/-- The computed value before the last rounding is within `E*2^-48` of `V`. -/
def Computed (V : ℝ) (y : W) (E : ℝ) : Prop := ∃ U, Rounds U y ∧ |U - V| ≤ E/2^48*|V|

theorem plusError_bound {n : ℕ} (h : n ≤ 42) : 0 ≤ plusError n ∧ plusError n ≤ 100 := by
  match n with
  | 0 => norm_num [plusError]
  | 1 => norm_num [plusError]
  | n+2 =>
    have : (n:ℝ) ≤ 40 := by exact_mod_cast (by omega : n ≤ 40)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg _
    simp only [plusError]
    constructor <;> linarith

/-- `x >= 1/2`. -/
theorem plus_near {x : W} (fx : finite x) {n : ℕ} (n42 : n ≤ 42) (half : 1/2 ≤ real x) (lo : (n:ℝ) ≤ real x) (hi : real x < n+1) :
    Computed (Gamma (real x)) (plus x) (plusError n) := by
  obtain ⟨m, m3, a, b, c, d, e⟩ := pos_word fx n42 half lo hi
  obtain ⟨E0, E1⟩ := plusError_bound n42
  have z : dv (⟨x, 0#32⟩ : DF) = real x := by unfold dv; dsimp only; rw [real_zero zero_word.2, _root_.add_zero]
  rw [z] at b d e
  have G0 : 0 < Gamma (real x)/2^(64*m) := lt_of_lt_of_le (by norm_num) d
  have err := b.err
  rw [abs_of_pos G0] at err
  have small : plusError n/2^48*(Gamma (real x)/2^(64*m)) ≤ 1/2*(Gamma (real x)/2^(64*m)) := by
    refine mul_le_mul_of_nonneg_right ?_ G0.le
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have k := abs_le.mp (err.trans small)
  unfold plus
  rw [a]
  generalize (asif_tgamma_pos_df ⟨x, 0#32⟩).1 = r at *
  have r0 : 0 < dv r := by linarith
  have R := scaled_rounds c (k := BitVec.ofNat 32 (64*m)) (p := 64*m) (q := 0) (by rw [abs_of_pos r0]; norm_num; linarith)
    (by rw [abs_of_pos r0]; linarith [show 3/2*(2^64*(1+1/2^20) : ℝ) ≤ 2^81 by norm_num]) (by rw [(shift_words m (by omega)).1]; push_cast; ring) (by omega) (by norm_num)
  refine ⟨_, R, ?_⟩
  rw [show Gamma (real x) = Gamma (real x)/2^(64*m)*(2^(64*m)/2^0) by field_simp, ← sub_mul, abs_mul, abs_mul, ← mul_assoc, abs_of_pos G0]
  exact mul_le_mul_of_nonneg_right err (abs_nonneg _)

theorem sum_rel {a b : W} (fa : finite a) (fb : finite b) (h : |real a| + |real b| ≤ 2^126) : Rel (asif_df_2sum a b) (real a + real b) 0 := by
  have := pair_rel (two_pair fa fb h)
  rwa [show ((val a + val b : ℤ) : ℝ)/2^149 = real a + real b by unfold real; push_cast; ring] at this

/-- The last sum of a quotient. -/
theorem quot_rounds {r : DF} {V E : ℝ} (h : Rel r V E) (E1 : E ≤ 2^12) (V0 : V ≠ 0) : Computed V (fadd r.hi r.lo) E := by
  have pV : 0 < |V| := abs_pos.mpr V0
  have ne : real r.hi + real r.lo ≠ 0 := by
    intro z
    have e := h.err
    unfold dv at e
    rw [z, zero_sub, abs_neg] at e
    have : E/2^48*|V| ≤ 1/2*|V| := by
      refine mul_le_mul_of_nonneg_right ?_ pV.le
      rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
    linarith
  exact ⟨_, nearest_sum h.ok.hi h.ok.lo ne, h.err⟩

theorem half_words : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 ∧ finite (fneg 0x3f000000#32) ∧ real (fneg 0x3f000000#32) = -1/2 ∧
    finite 0x40000000#32 ∧ real 0x40000000#32 = 2 := by
  have a : val 0x3f000000#32 = 2^148 := by decide +kernel
  have b : val (fneg 0x3f000000#32) = -2^148 := by decide +kernel
  have c : val 0x40000000#32 = 2^150 := by decide +kernel
  refine ⟨by unfold finite; decide, ?_, by unfold finite; decide, ?_, by unfold finite; decide, ?_⟩ <;> unfold real
  · rw [a]; push_cast; norm_num
  · rw [b]; push_cast; norm_num
  · rw [c]; push_cast; norm_num

/-- `2^-26 <= x < 1/2`. -/
theorem nearPlus_near {x : W} (fx : finite x) (lo : 1/2^26 ≤ real x) (hi : real x < 1/2) :
    Computed (Gamma (real x)) (nearPlus x) 16.98 := by
  obtain ⟨-, -, h1, h2, -, -⟩ := half_words
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  have ax : |real x| = real x := abs_of_pos x0
  have t := sum_rel h1 fx (by rw [h2, ax]; norm_num; linarith)
  have te := t.err
  rw [zero_div, zero_mul] at te
  have te : dv (asif_df_2sum (fneg 0x3f000000#32) x) = real x - 1/2 := by
    have := abs_nonpos_iff.mp te
    rw [h2] at this; linarith
  have R := (core_rel t.ok (by rw [te]; linarith) (by rw [te]; linarith)).1
  rw [te, show 5/2 + (real x - 1/2) = real x + 1 + 1 by ring] at R
  have o := sum_rel one_word.1 fx (by rw [one_word.2, ax]; norm_num; linarith)
  rw [one_word.2] at o
  have pos : 0 < (1 + real x)*real x := by positivity
  have low : 1/2^26 ≤ |(1 + real x)*real x| := by rw [abs_of_pos pos]; nlinarith
  have up : |(1 + real x)*real x| ≤ 1 := by rw [abs_of_pos pos]; nlinarith
  have D := o.mulf fx (Q := real x) (ε := 0) (by rw [_root_.sub_self, abs_zero, zero_div, zero_mul]) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) low) (up.trans (by norm_num)) (τ := 2.002) (by norm_num)
  obtain ⟨g1, g2⟩ := gamma_two_three (z := real x + 1 + 1) (by linarith) (by linarith)
  have ga : |Gamma (real x + 1 + 1)| = Gamma (real x + 1 + 1) := abs_of_pos (by linarith)
  obtain ⟨Q, -⟩ := quot_rel R D (by norm_num) (by norm_num) (le_trans (by norm_num) low) (up.trans (by norm_num))
    (by rw [ga]; norm_num; linarith) (by rw [ga]; norm_num; linarith) (τ := 16.98) (by norm_num)
  have e : Gamma (real x + 1 + 1)/((1 + real x)*real x) = Gamma (real x) := by
    rw [Gamma_add_one (by linarith), Gamma_add_one x0.ne']
    have : real x + 1 ≠ 0 := by linarith
    rw [add_comm 1 (real x)]; field_simp
  rw [e] at Q
  exact quot_rounds Q (by norm_num) (Gamma_pos_of_pos x0).ne'

/-- `-1/2 < x <= -2^-26`. -/
theorem nearMinus_near {x : W} (fx : finite x) (lo : -1/2 ≤ real x) (hi : real x ≤ -(1/2^26)) :
    Computed (Gamma (real x)) (nearMinus x) 22.98 := by
  obtain ⟨h1, h2, -, -, h3, h4⟩ := half_words
  have x0 : real x < 0 := lt_of_le_of_lt hi (by norm_num)
  have ax : |real x| = -real x := abs_of_neg x0
  have t := sum_rel h1 fx (by rw [h2, ax]; norm_num; linarith)
  have te := t.err
  rw [zero_div, zero_mul] at te
  have te : dv (asif_df_2sum 0x3f000000#32 x) = real x + 1/2 := by
    have := abs_nonpos_iff.mp te
    rw [h2] at this; linarith
  have R := (core_rel t.ok (by rw [te]; linarith) (by rw [te]; linarith)).1
  rw [te, show 5/2 + (real x + 1/2) = real x + 1 + 1 + 1 by ring] at R
  have o := sum_rel one_word.1 fx (by rw [one_word.2, ax]; norm_num; linarith)
  have w := sum_rel h3 fx (by rw [h4, ax]; norm_num; linarith)
  rw [one_word.2] at o
  rw [h4] at w
  have p1 : 0 < (1 + real x)*(2 + real x) := mul_pos (by linarith) (by linarith)
  have l1 : 3/4 ≤ (1 + real x)*(2 + real x) := by nlinarith
  have u1 : (1 + real x)*(2 + real x) ≤ 2 := by nlinarith
  have M := o.mul w (by norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos p1]; norm_num; linarith) (by rw [abs_of_pos p1]; norm_num; linarith) (τ := 6.002) (by norm_num)
  have a : |(1 + real x)*(2 + real x)*real x| = (1 + real x)*(2 + real x)*(-real x) := by rw [abs_mul, abs_of_pos p1, ax]
  have low : 1/2^27 ≤ |(1 + real x)*(2 + real x)*real x| := by
    rw [a]
    calc (1/2^27 : ℝ) ≤ 3/4*(1/2^26) := by norm_num
      _ ≤ _ := mul_le_mul l1 (by linarith) (by positivity) p1.le
  have up : |(1 + real x)*(2 + real x)*real x| ≤ 2 := by
    rw [a]
    calc _ ≤ 2*(1:ℝ) := mul_le_mul u1 (by linarith) (by linarith) (by norm_num)
      _ = 2 := by norm_num
  have D := M.mulf fx (Q := real x) (ε := 0) (by rw [_root_.sub_self, abs_zero, zero_div, zero_mul]) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) low) (up.trans (by norm_num)) (τ := 8.004) (by norm_num)
  obtain ⟨g1, g2⟩ := gamma_two_three (z := real x + 1 + 1 + 1) (by linarith) (by linarith)
  have ga : |Gamma (real x + 1 + 1 + 1)| = Gamma (real x + 1 + 1 + 1) := abs_of_pos (by linarith)
  obtain ⟨Q, -⟩ := quot_rel R D (by norm_num) (by norm_num) (le_trans (by norm_num) low) (up.trans (by norm_num))
    (by rw [ga]; norm_num; linarith) (by rw [ga]; norm_num; linarith) (τ := 22.98) (by norm_num)
  have n1 : real x + 1 ≠ 0 := by linarith
  have n2 : real x + 1 + 1 ≠ 0 := by linarith
  have e : Gamma (real x + 1 + 1 + 1)/((1 + real x)*(2 + real x)*real x) = Gamma (real x) := by
    rw [Gamma_add_one n2, Gamma_add_one n1, Gamma_add_one x0.ne, show 1 + real x = real x + 1 by ring, show 2 + real x = real x + 1 + 1 by ring]
    have := x0.ne
    field_simp
  rw [e] at Q
  refine quot_rounds Q (by norm_num) ?_
  rw [← e]
  exact div_ne_zero (by linarith) (by intro h; rw [h, abs_zero] at low; norm_num at low)

end AsIfReal.Tgamma
