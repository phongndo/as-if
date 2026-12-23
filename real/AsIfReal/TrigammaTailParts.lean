import AsIfReal.TrigammaRight
import AsIf.MathCore.TrigammaTail

/-! Facts for `trigammaf` from `2^33` on: the first terms of the series, and the cuts next to an integer. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trigamma Real
open AsIfReal.Softsign AsIfReal.Stirling

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

/-- The first terms of the Stirling series are bounds. -/
theorem trigamma_large {t : ℝ} (h : 2^33 ≤ t) :
    1 + 1/(2*t) < trigamma t*t ∧ trigamma t*t ≤ 1 + 1/(2*t) + 1/(6*t^2) := by
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) h
  have near := abs_le.mp (trigamma_near t0)
  obtain ⟨w, hw⟩ : ∃ w, w = 1/t := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1/2^33 := by rw [hw]; gcongr
  have w2 : w^2 ≤ 1/1000 := by
    calc w^2 ≤ (1/2^33)^2 := by gcongr
      _ ≤ _ := by norm_num
  have next {n : ℕ} : w^(n+2) ≤ 1/1000*w^n := by rw [pow_add, mul_comm]; gcongr
  have p5 : w^5 ≤ 1/1000*w^3 := next
  have p7 : w^7 ≤ 1/1000*w^5 := next
  have p9 : w^9 ≤ 1/1000*w^7 := next
  have p11 : w^11 ≤ 1/1000*w^9 := next
  have p13 : w^13 ≤ 1/1000*w^11 := next
  have p15 : w^15 ≤ 1/1000*w^13 := next
  have p17 : w^17 ≤ 1/1000*w^15 := next
  have q3 : 0 < w^3 := by positivity
  have q5 : 0 < w^5 := by positivity
  have q17 : 0 < w^17 := by positivity
  have wt : w*t = 1 := by rw [hw]; field_simp
  rw [← hw] at near
  unfold AsIfReal.Stirling.tail at near
  have lo : w + w^2/2 < trigamma t := by linarith [near.1]
  have hi : trigamma t ≤ w + w^2/2 + w^3/6 := by linarith [near.2]
  have e1 : (w + w^2/2)*t = 1 + 1/(2*t) := by rw [hw]; field_simp
  have e2 : (w + w^2/2 + w^3/6)*t = 1 + 1/(2*t) + 1/(6*t^2) := by rw [hw]; field_simp
  exact ⟨by rw [← e1]; gcongr, by rw [← e2]; gcongr⟩

/-- The cuts times an integer significand. Above 1 they are at least `2^-48` above. -/
theorem cut_above {m k : ℕ} (hm : m ≤ 2^24) (i : ℕ) (h : 1 < cut i*(m*2^k)) : 1 + 1/2^48 ≤ cut i*(m*2^k) := by
  obtain ⟨M, e, eq, ub, -, -⟩ := mid_spec i
  have form : cut i*(m*2^k) = (((2*M+1)*m*2^(e+k) : ℕ) : ℝ)/2^150 := by
    unfold cut; rw [eq]; push_cast; rw [pow_add]; ring
  rw [form, one_lt_div (by positivity)] at h
  rw [form, le_div_iff₀ (by positivity)]
  have h : 2^150 < (2*M+1)*m*2^(e+k) := by exact_mod_cast h
  have small : (2*M+1)*m < 2^49 := by
    calc (2*M+1)*m ≤ (2^25-1)*2^24 := Nat.mul_le_mul (by omega) hm
      _ < 2^49 := by norm_num
  have room : 102 ≤ e+k := by
    by_contra n
    have a : 2^(e+k) ≤ 2^101 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b := Nat.mul_le_mul small.le a
    rw [show 2^49*2^101 = 2^150 by norm_num] at b
    exact absurd h (not_lt.mpr b)
  have : 2^150 + 2^102 ≤ (2*M+1)*m*2^(e+k) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le room
    have a : (2*M+1)*m*2^(e+k) = ((2*M+1)*m*2^d)*2^102 := by rw [hd, pow_add]; ring
    rw [a, show 2^150 = 2^48*2^102 by norm_num] at h
    rw [a, show 2^150 + 2^102 = (2^48+1)*2^102 by norm_num]
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)
  have : ((2^150 + 2^102 : ℕ) : ℝ) ≤ (((2*M+1)*m*2^(e+k) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this ⊢
  norm_num at *; linarith

theorem cut_ne {m k : ℕ} (hm : (m:ℝ)*2^k < 2^150) (i : ℕ) : cut i*(m*2^k) ≠ 1 := by
  obtain ⟨M, e, eq, ub, -, lb⟩ := mid_spec i
  intro h
  have form : cut i*(m*2^k) = (((2*M+1)*(m*2^(e+k)) : ℕ) : ℝ)/2^150 := by
    unfold cut; rw [eq]; push_cast; rw [pow_add]; ring
  rw [form, div_eq_one_iff_eq (by positivity)] at h
  have h : (2*M+1)*(m*2^(e+k)) = 2^150 := by exact_mod_cast h
  have c : Nat.Coprime (2*M+1) (2^150) := (Nat.coprime_two_right.mpr ⟨M, rfl⟩).pow_right 150
  have one := Nat.Coprime.eq_one_of_dvd c ⟨_, h.symm⟩
  obtain rfl : M = 0 := by omega
  obtain rfl : e = 0 := by omega
  rw [Nat.zero_add, Nat.one_mul, Nat.zero_add] at h
  have : (m:ℝ)*2^k = 2^150 := by exact_mod_cast h
  exact absurd hm (not_lt.mpr this.symm.le)

theorem value_next (c : ℕ) : (value F.n c : ℝ)*(1 + 1/2^24) ≤ value F.n (c+1) := by
  have s := step (n := F.n) (by decide) c
  have b : value F.n c ≤ (2^24-1) * spacing F.n c := by
    have := Division.mant_lt (n := 2^23) (by decide) c
    change Dyadic.mant (2^23) c * spacing (2^23) c ≤ (2^24-1) * spacing (2^23) c
    exact Nat.mul_le_mul_right _ (by omega)
  have : 2^24 * value F.n c + value F.n c ≤ 2^24 * value F.n (c+1) := by omega
  have : (2^24 * value F.n c + value F.n c : ℝ) ≤ 2^24 * value F.n (c+1) := by exact_mod_cast this
  norm_num at this ⊢; linarith

/-- The value and the cut above the word with the exponent field `f` and the significand `r`. -/
theorem word_cut {f r : ℕ} (f0 : 1 ≤ f) (r0 : 2^23 ≤ r) (r1 : r < 2^24) :
    value F.n (f*2^23 + (r-2^23)) = r*2^(f-1) ∧ cut (f*2^23 + (r-2^23)) = (2*r+1)*2^(f-1)/2^150 := by
  have v : value F.n (f*2^23 + (r-2^23)) = r*2^(f-1) := by
    rw [value_fields (by omega), show (f*2^23 + (r-2^23)) % 2^23 = r-2^23 by omega,
      show (f*2^23 + (r-2^23))/2^23 = f by omega, show 2^23 + (r-2^23) = r by omega]
  refine ⟨v, ?_⟩
  have s := step (n := F.n) (by decide) (f*2^23 + (r-2^23))
  have g : spacing F.n (f*2^23 + (r-2^23)) = 2^(f-1) := by
    unfold spacing; rw [F_n]; congr 1; omega
  unfold cut mid
  rw [s, g, v]; push_cast; ring

end AsIfReal.Trigamma
