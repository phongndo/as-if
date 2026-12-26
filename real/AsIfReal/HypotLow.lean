import AsIf.Optimizations.HypotMidpoint
import AsIfReal.Nearest

/-!
# Subnormal cuts cannot be hit by a widened two-input norm

In units of the smallest binary32 value the cut above code i is i+1/2.
Its square is strictly between the consecutive integers i(i+1) and
i(i+1)+1. Both of those sums are exactly representable in binary64.
Points one 2^-28 step to either side of the cut still have their squares
between these integers. Sandwich the two roundings separately.
-/

namespace AsIfReal.HypotLow

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

open AsIf AsIf.Grid AsIf.Format AsIf.Hypot AsIf.HypotExact AsIf.HypotMidpoint

private def image (S : ℕ) :=
  value binary64.n (wide binary64 (S * (2^925)^2))

private theorem ordered {a b : ℕ} (h : a ≤ b) : image a ≤ image b :=
  monotone binary64.nt (wide_mono binary64 (Nat.mul_le_mul_right _ h))

private theorem exactSum {a : ℕ} (lt : a < 2^53) :
    image a = value binary64.n (mag binary64 (a * (2^925)^2)) := by
  obtain ⟨w, hw, eq⟩ := exact_binary64 (E := 776) lt (by decide)
  have e : a * (2^925)^2 = value binary64.n w * 2^binary64.q := by
    rw [eq, mul_assoc, ← pow_add, ← pow_mul]
    rfl
  unfold image wide radicand
  rw [e, Nat.mul_comm (value binary64.n w),
    round_exact binary64 (Nat.two_pow_pos _) hw.le, Nat.mul_comm]

private theorem point {m : ℕ} (hm : m < 2^53) :
    value binary64.n (mag binary64 ((m * 2^897)^2)) = m * 2^897 := by
  obtain ⟨w, hw, eq⟩ := exact_binary64 (E := 897) hm (by decide)
  rw [← eq, mag_exact_sq binary64 hw.le]

private theorem bracket {i : ℕ} (hi : i < 2^23) :
    i*(i+1)*(2^925)^2 ≤ (((2*i+1)*2^27-1)*2^897)^2 ∧
    (((2*i+1)*2^27+1)*2^897)^2 ≤ (i*(i+1)+1)*(2^925)^2 := by
  have ratio : (2:ℕ)^925 = 2^28 * 2^897 := by rw [← pow_add]
  rw [ratio, mul_pow, ← mul_assoc, mul_pow, mul_pow, ← mul_assoc]
  have diff : (2*i+1)*2^27 - 1 = i*2^28 + 134217727 := by omega
  rw [diff]
  constructor <;> apply Nat.mul_le_mul_right <;> nlinarith

/-- No assumptions on the two limbs beyond an exact integral sum of
squares in squared binary32 subnormal units. -/
theorem avoided {i : ℕ} (hi : i < 2^23) (S : ℕ) :
    let r := wide binary64 (S * (2^f32ToF64Shift)^2)
    2 * value binary64.n r ≠
      (value binary32.n i + value binary32.n (i+1)) * 2^f32ToF64Shift := by
  have xi : value binary32.n i = i := EFT.Lane.value_low (by omega)
  have xj : value binary32.n (i+1) = i+1 := EFT.Lane.value_low (by omega)
  change 2 * image S ≠ (value binary32.n i + value binary32.n (i+1)) * 2^925
  rw [xi, xj]
  have size : i * (i+1) + 1 < 2^53 := by nlinarith
  obtain ⟨l, h⟩ := bracket hi
  rcases le_or_gt S (i*(i+1)) with lo | hi'
  · have le := ordered lo
    rw [exactSum (a := i*(i+1)) (by omega)] at le
    have e := monotone binary64.nt (mag_mono binary64 l)
    rw [point (by omega), Nat.sub_mul] at e
    omega
  · have le := ordered (show i*(i+1)+1 ≤ S from hi')
    rw [exactSum size] at le
    have e := monotone binary64.nt (mag_mono binary64 h)
    rw [point (by omega)] at e
    omega

end AsIfReal.HypotLow
