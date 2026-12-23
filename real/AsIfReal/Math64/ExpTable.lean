import AsIfReal.Math64.Ops
import AsIf.Math64.Source.ExpCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The constants of the exponentials: the table of `2^(j/128)` in `kernels/math64/exp_core.h`, by
comparing 128th powers of integers, and `log 2` to 118 bits.
-/

namespace AsIfReal.Math64.ExpTable
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

def hi (j : ℕ) : W64 := (ASIF_M64_EXP2.getD j default).getD 0 default
def lo (j : ℕ) : W64 := (ASIF_M64_EXP2.getD j default).getD 1 default

/-- What the kernel checks for one entry, in units of `1/D`. With `V` the sum of both parts,
`(V-d)^128 ≤ 2^j ≤ (V+d)^128`. -/
def Check (D d j : ℕ) (h l : W64) : Prop :=
  finite h ∧ finite l ∧ (D:ℤ) ≤ val h ∧ 10000 * val h ≤ 19893 * D ∧ 2^53 * (val l).natAbs ≤ D ∧
    ((val h + val l).toNat - d)^128 ≤ 2^j * D^128 ∧ 2^j * D^128 ≤ ((val h + val l).toNat + d)^128

instance (D d j : ℕ) (h l : W64) : Decidable (Check D d j h l) := by
  unfold Check finite; infer_instance

theorem checked : ∀ j < 128, Check (2^1074) (2^968) j (hi j) (lo j) := by decide +kernel

theorem of_check {D d j : ℕ} {h l : W64} (D0 : 0 < D) (dD : 2^106 * d = D) (c : Check D d j h l) :
    finite h ∧ finite l ∧ 1 ≤ (val h : ℝ)/D ∧ (val h : ℝ)/D ≤ 1.9893 ∧ |(val l : ℝ)/D| ≤ 1/2^53 ∧
      |(val h : ℝ)/D + (val l : ℝ)/D - (2:ℝ)^((j:ℝ)/128)| ≤ 1/2^106 := by
  obtain ⟨fh, fl, h1, h2, h3, h4, h5⟩ := c
  have p : (0:ℝ) < D := by exact_mod_cast D0
  have pos : 0 ≤ val h + val l := by omega
  obtain ⟨V, hV⟩ : ∃ V : ℕ, val h + val l = V := ⟨_, (Int.toNat_of_nonneg pos).symm⟩
  rw [hV, Int.toNat_natCast] at h4 h5
  have dV : d ≤ V := by omega
  have eq : (val h : ℝ)/D + (val l : ℝ)/D = (V:ℝ)/D := by
    rw [← add_div, ← Int.cast_add, hV, Int.cast_natCast]
  have dr : (d:ℝ)/D = 1/2^106 := by
    have : (2:ℝ)^106 * d = D := by exact_mod_cast dD
    rw [div_eq_div_iff p.ne' (by positivity), ← this]; ring
  refine ⟨fh, fl, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ p, one_mul]; exact_mod_cast h1
  · rw [div_le_iff₀ p]
    have : (10000:ℝ) * val h ≤ 19893 * D := by exact_mod_cast h2
    linarith
  · have : (2:ℝ)^53 * ((val l).natAbs : ℝ) ≤ D := by exact_mod_cast h3
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    rw [abs_div, abs_of_pos p, div_le_div_iff₀ p (by positivity)]
    linarith
  · rw [eq, abs_le, ← dr]
    set T : ℝ := (2:ℝ)^((j:ℝ)/128) with hT
    have T0 : 0 < T := by positivity
    have T128 : T^128 = 2^j := by
      rw [hT, ← rpow_natCast, ← rpow_mul (by norm_num), Nat.cast_ofNat,
        div_mul_cancel₀ _ (by norm_num), rpow_natCast]
    have a4 : (((V:ℝ) - d)/D)^128 ≤ T^128 := by
      have : (((V - d : ℕ) : ℝ))^128 ≤ 2^j * (D:ℝ)^128 := by exact_mod_cast h4
      rw [Nat.cast_sub dV] at this
      rw [T128, div_pow, div_le_iff₀ (by positivity)]
      exact this
    have a5 : T^128 ≤ (((V:ℝ) + d)/D)^128 := by
      have : (2:ℝ)^j * (D:ℝ)^128 ≤ ((V + d : ℕ) : ℝ)^128 := by exact_mod_cast h5
      rw [Nat.cast_add] at this
      rw [T128, div_pow, le_div_iff₀ (by positivity)]
      exact this
    have b4 := le_of_pow_le_pow_left₀ (by norm_num) T0.le a4
    have b5 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) a5
    rw [sub_div] at b4
    rw [add_div] at b5
    constructor <;> linarith

/-- **The table.** Both parts of an entry are finite, and their sum is `2^(j/128)` up to `2^-106`. -/
theorem entry {j : ℕ} (h : j < 128) :
    finite (hi j) ∧ finite (lo j) ∧ 1 ≤ real64 (hi j) ∧ real64 (hi j) ≤ 1.9893 ∧
      |real64 (lo j)| ≤ 1/2^53 ∧
      |real64 (hi j) + real64 (lo j) - (2:ℝ)^((j:ℝ)/128)| ≤ 1/2^106 := by
  have := of_check (Nat.two_pow_pos 1074) (by rw [← pow_add]) (checked j h)
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  exact this

theorem get_hi (j : W) : get (get ASIF_M64_EXP2 j) 0#32 = hi j.toNat := rfl
theorem get_lo (j : W) : get (get ASIF_M64_EXP2 j) 1#32 = lo j.toNat := rfl

/-! The logarithm of two. -/

/-- `log 2` in units of `2^-120`. -/
def ln2 : ℕ := 921350637599661305226344307672478455

theorem ln2_sum : |(∑ i ∈ Finset.range 120, (1/2:ℚ)^(i+1)/(i+1)) - (ln2:ℚ)/2^120| ≤ 1/2^119 := by
  decide +kernel

theorem ln2_near : |log 2 - (ln2:ℝ)/2^120| ≤ 1/2^118 := by
  have h := abs_log_sub_add_sum_range_le (x := 1/2) (by rw [abs_of_pos] <;> norm_num) 120
  have s := (Rat.cast_le (K := ℝ)).mpr ln2_sum
  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at s
  have l : log (1 - 1/2) = -log 2 := by
    rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, log_inv]
  have e : |(1/2:ℝ)|^(120+1)/(1-|(1/2:ℝ)|) = 1/2^120 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  rw [l, e] at h
  generalize ∑ i ∈ Finset.range 120, (1/2:ℝ)^(i+1)/(i+1) = S at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, s.1, s.2]

theorem ln2_bounds : 0.6931 < log 2 ∧ log 2 < 0.6932 := by
  have h := abs_le.mp ln2_near
  unfold ln2 at h
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

end AsIfReal.Math64.ExpTable
