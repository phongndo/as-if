import AsIfReal.Math64.DdRound
import AsIfReal.Math64.SinCos
import AsIfReal.Math64.TanSide
import AsIf.Math64.Source.TanCore

/-!
`kernels/math64/tan_core.h`: the tangent of an angle in the first quarter turn, as the quotient of
two values of `asif_m64_sine_core`. Also the midpoint for the exact step, and bounds of the tangent.
-/

namespace AsIfReal.Math64.TanCore
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineCore

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! The quotient -/

/-- The core as an approximation, if the reduction of the angle is close enough. -/
theorem core_approx {x y : W64} {j : W} {A : ℝ} (hj : j.toNat ≤ 256) (fx : finite x)
    (fy : finite y) (hx : |real64 x| ≤ 0.003068) (hy : |real64 y| ≤ |real64 x| /2^51)
    (h0 : j.toNat = 0 → 1/2^64 ≤ real64 x) (A0 : 0 ≤ A) (A1 : A ≤ π/2)
    (hA : |π * j.toNat/512 + real64 x + real64 y - A| ≤ A/2^72) :
    Approx (1/2^16) (33/40/2^66) (asif_m64_sine_core x y j) (sin A) := by
  obtain ⟨f, -, near, low⟩ := core_spec hj fx fy hx hy h0
  have d := (abs_sin_sub_sin_le _ _).trans hA
  have big := mul_le_sin A0 A1
  have p := pi_lt_d2
  have V0 : 0 ≤ sin A := sin_nonneg_of_nonneg_of_le_pi A0 (by linarith [pi_pos])
  have A2 : A ≤ sin A * 1.58 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at big
    nlinarith
  generalize sin (π * j.toNat/512 + real64 x + real64 y) = R at *
  generalize sin A = V at *
  have d' := abs_le.mp d
  have n' := abs_le.mp near
  refine ⟨⟨f, ?_⟩, ?_⟩
  · have hi : R * (1 - 1/2^16) ≤ |real64 (asif_m64_sine_core x y j).hi| := by
      refine le_trans ?_ (le_abs_self _)
      have := abs_le.mp low
      unfold realDD at n'
      have R0 : 0 ≤ R := by norm_num at d' ⊢; linarith [d'.1]
      norm_num at n' this ⊢
      linarith [n'.1, this.2]
    have R0 : 0 ≤ R := by norm_num at d' ⊢; linarith [d'.1]
    refine low.trans ?_
    norm_num at hi ⊢; linarith
  · rw [abs_of_nonneg V0, abs_le]
    norm_num at d' n' ⊢
    constructor <;> linarith [d'.1, d'.2, n'.1, n'.2]

/-- **The guess of the tangent.** The angle `A` has its error relative to the distance from both
ends of the quarter turn. -/
theorem tan_right {x y : W64} {j : W} {A : ℝ} (hj : j.toNat ≤ 256) (fx : finite x)
    (fy : finite y) (hx : |real64 x| ≤ 0.003068) (hy : |real64 y| ≤ |real64 x| /2^51)
    (h0 : j.toNat = 0 → 1/2^64 ≤ real64 x) (h1 : j.toNat = 256 → real64 x ≤ -(1/2^64))
    (A0 : 0 ≤ A) (A1 : A ≤ π/2)
    (hA : |π * j.toNat/512 + real64 x + real64 y - A| ≤ A/2^72)
    (hB : |π * j.toNat/512 + real64 x + real64 y - A| ≤ (π/2 - A)/2^72) :
    DdRound.Right (tan A) (asif_m64_tan_guess x y j) := by
  have other : (256#32 - j).toNat = 256 - j.toNat := SineTable.other hj
  have back : |π * (256#32 - j).toNat/512 + real64 (dneg x) + real64 (dneg y) - (π/2 - A)| ≤
      (π/2 - A)/2^72 := by
    rw [other, Nat.cast_sub hj, real64_dneg, real64_dneg]
    refine le_trans (le_of_eq ?_) hB
    rw [← abs_neg]
    congr 1
    push_cast; ring
  have hx' : |real64 (dneg x)| ≤ 0.003068 := by rwa [real64_dneg, abs_neg]
  have hy' : |real64 (dneg y)| ≤ |real64 (dneg x)| /2^51 := by
    rwa [real64_dneg, real64_dneg, abs_neg, abs_neg]
  have h1' : (256#32 - j).toNat = 0 → 1/2^64 ≤ real64 (dneg x) := by
    rw [other, real64_dneg]
    intro h
    linarith [h1 (by omega)]
  have S := core_approx hj fx fy hx hy h0 A0 A1 hA
  have C := core_approx (by omega) (finite_dneg.mpr fx) (finite_dneg.mpr fy) hx' hy' h1'
    (by linarith) (by linarith) back
  have s0 := SinCos.least hx hy h0 A0 A1 hA
  have c0 := SinCos.least hx' hy' h1' (by linarith) (by linarith) back
  have s1 := sin_le_one A
  have c1 := sin_le_one (π/2 - A)
  have e : tan A = sin A/sin (π/2 - A) := by rw [sin_pi_div_two_sub, tan_eq_sin_div_cos]
  unfold asif_m64_tan_guess
  extract_lets s c
  rw [e]
  generalize sin A = V at *
  generalize sin (π/2 - A) = U at *
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) s0
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) c0
  have one : (1:ℝ) ≤ 2^1000 := one_le_pow₀ (by norm_num)
  have mid {v : ℝ} (a : 0 < v) (b : 1/2^65 ≤ v) (c : v ≤ 1) : Mid v := by
    rw [Mid, abs_of_pos a]
    exact ⟨(one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans b,
      c.trans (one_le_pow₀ (by norm_num))⟩
  have S := S.norm (by norm_num) (by norm_num) (by rw [abs_of_pos V0]; linarith)
  have C := C.norm (by norm_num) (by norm_num) (by rw [abs_of_pos U0]; linarith)
  have Q := S.div C (mid V0 s0 s1) (mid U0 c0 c1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (μ := 1/2^51) (E := 9/10/2^65) (by norm_num) (by norm_num)
  refine DdRound.near_right (bits := 65#32) Q (by norm_num) (by
    rw [show (65#32).toNat = 65 from rfl]; norm_num) (by decide) (by decide) ?_ ?_
  · have : V ≤ V/U := by rw [le_div_iff₀ U0]; nlinarith
    exact ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans s0).trans this
  · rw [div_le_iff₀ U0]
    calc V ≤ 2^65 * (1/2^65) := by linarith
      _ ≤ 2^1000 * U := by
        gcongr
        · norm_num
        · norm_num

/-! Bounds of the tangent -/

theorem tan_upper {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1/2) : tan z ≤ z * (1 + z^2) := by
  have c := one_sub_sq_div_two_le_cos (x := z)
  have q : z^2 ≤ 1/4 := by nlinarith
  have c0 : 0 < cos z := by nlinarith
  rw [tan_eq_sin_div_cos, div_le_iff₀ c0]
  have s := (sin_lt z0).le
  have p : z ≤ z * (1 + z^2) * (1 - z^2/2) := by
    have : 0 ≤ z * (z^2 * (1/2 - z^2/2)) := by
      have : 0 ≤ 1/2 - z^2/2 := by linarith
      positivity
    linarith
  refine s.trans (p.trans ?_)
  gcongr

/-- An angle away from the end of the quarter turn has a tangent below `2^64`. -/
theorem tan_below {A : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ (1 - 1/2^64)*(π/2)) : tan A < 2^64 := by
  have p := pi_gt_three
  have D0 : 1.5/2^64 ≤ π/2 - A := by norm_num at A1 ⊢; linarith
  have D1 : 0 < π/2 - A := lt_of_lt_of_le (by norm_num) D0
  rcases A0.eq_or_lt with z | A0
  · rw [← z, tan_zero]; norm_num
  have t := lt_tan D1 (by linarith)
  rw [tan_pi_div_two_sub] at t
  have T : 0 < tan A := tan_pos_of_pos_of_lt_pi_div_two A0 (by linarith)
  rw [lt_inv_comm₀ D1 T] at t
  refine t.trans ?_
  rw [inv_lt_comm₀ D1 (by positivity)]
  refine lt_of_lt_of_le ?_ D0
  norm_num

/-! The exact step -/

/-- The midpoint after a number below `2^64`, as the arguments `z.m >> 10` and `-z.e` of the exact
step. The mask changes nothing. -/
theorem mid_args {c : W64} (hc : c.toNat < 0x7ff0000000000000)
    (lt : point .binary64 c.toNat < 2^64) :
    ((asif_m64_mid c).m >>> 10).toNat < 2^54 ∧
    (2:ℝ)^10 * ((((asif_m64_mid c).m >>> 10).toNat : ℝ)/
      2^((0#32 - (asif_m64_mid c).e) &&& 2047#32).toNat) = cut .binary64 c.toNat := by
  obtain ⟨-, m2, real, -, -⟩ := DdRound.cut_short hc
  obtain ⟨m1, e1, -, whole⟩ := DdRound.cut_point hc
  have top : cut .binary64 c.toNat < 2^64 := by
    obtain ⟨-, o⟩ := real64_power (w := 0x43f0000000000000#64) (b := 1087) (by decide)
      (by norm_num) (by norm_num)
    rw [real64_pos (by decide),
      show (0x43f0000000000000#64).toNat = 0x43f0000000000000 from rfl,
      show (2:ℝ)^(((1087:ℕ):ℤ) - 1023) = 2^64 by norm_num] at o
    rw [← o] at lt ⊢
    exact cut_lt_point (not_le.mp fun h => absurd (point_le (f := .binary64) h) (not_le.mpr lt))
  refine ⟨m2, ?_⟩
  rw [← real]
  rw [← whole] at top
  generalize asif_m64_mid c = p at *
  have e0 : p.e.toInt ≤ 0 := by
    by_contra n
    have a : (2:ℝ)^(1:ℤ) ≤ 2^p.e.toInt := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b : (2:ℝ)^63 ≤ p.m.toNat := by exact_mod_cast m1
    have := mul_le_mul b a (by positivity) (by positivity)
    norm_num at this top
    linarith
  have count : ((((0#32 - p.e) &&& 2047#32).toNat : ℕ) : ℤ) = -p.e.toInt := by
    have := BitVec.toInt_eq_toNat_cond p.e
    rw [BitVec.toNat_and, show (2047#32).toNat = 2^11-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_sub, show (0#32 : W).toNat = 0 from rfl]
    have := p.e.isLt
    split at * <;> omega
  rw [← zpow_natCast (2:ℝ) ((0#32 - p.e) &&& 2047#32).toNat, count, zpow_neg, div_inv_eq_mul,
    zpow_add₀ (by norm_num)]
  norm_num
  ring

end AsIfReal.Math64.TanCore
