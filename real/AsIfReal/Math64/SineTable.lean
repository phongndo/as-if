import AsIfReal.Math64.Ops
import AsIfReal.Math64.TrigSeries
import AsIf.Math64.Source.TrigCore
import AsIfReal.Pi

/-!
The table of `sin(π j/512)` in `kernels/math64/trig_core.h`. The kernel compares each entry with the
series of the sine at a rational number close to `π j/512`.
-/

namespace AsIfReal.Math64.SineTable
open AsIf AsIf.Math64 AsIf.Math64.TrigSide AsIf.Float64 TrigSeries Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

def hi (j : ℕ) : W64 := (ASIF_M64_SINE.getD j default).getD 0 default
def lo (j : ℕ) : W64 := (ASIF_M64_SINE.getD j default).getD 1 default

/-! `π` to 188 bits. -/

/-- `π` in units of `2^-192`. -/
def pi192 : ℕ := 19720096697726538562396133364228268891463450865190089732560

theorem pi192_code : ((piNat 4 : ℤ) - pi192).natAbs ≤ 10 := by decide +kernel

theorem pi192_near : |π - (pi192:ℝ)/2^192| ≤ 1/2^188 := by
  have h := piNat_near (n := 4) (by norm_num)
  have c : |((piNat 4 : ℤ) - pi192 : ℤ)| ≤ 10 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast pi192_code
  have c : |(piNat 4 : ℝ) - pi192| ≤ 10 := by
    have : ((|((piNat 4 : ℤ) - pi192 : ℤ)| : ℤ) : ℝ) ≤ 10 := by exact_mod_cast c
    rwa [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  have o : ((one 4 : ℕ) : ℝ) = 2^192 := by
    rw [show one 4 = 2^192 from rfl]; norm_cast
  rw [o] at h
  generalize (piNat 4 : ℝ) = a at *
  generalize (pi192 : ℝ) = b at *
  rw [abs_le] at *
  rw [sub_div' (by positivity), le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> norm_num <;> linarith [h.1, h.2, c.1, c.2]

/-! The entries. -/

/-- The first 40 terms of the sine of `π j/512`. -/
def sum (j : ℕ) : ℚ := ∑ i ∈ Finset.range 40, coeff false i * ((pi192:ℚ)/2^192 * j/512)^i

/-- What the kernel checks for one entry. -/
def Check (j : ℕ) (h l : W64) : Prop :=
  finite h ∧ finite l ∧ 0 ≤ val h ∧ val h ≤ 2^1074 ∧ 2^53 * (val l).natAbs ≤ (val h).natAbs ∧
    |((val h + val l : ℤ) : ℚ)/2^1074 - sum j| ≤ sum j/2^106 ∧ (0 < j → 6135/1000000 ≤ sum j)

instance (j : ℕ) (h l : W64) : Decidable (Check j h l) := by
  unfold Check finite; infer_instance

theorem checked : ∀ j < 257, Check j (hi j) (lo j) := by decide +kernel

/-- The exact entry. -/
noncomputable def sine (j : ℕ) : ℝ := sin (π * j/512)

theorem sine_near {j : ℕ} (h : j < 257) :
    |sine j - (sum j : ℝ)| ≤ 1/2^130 ∧ (j = 0 → sum j = 0) := by
  have jr : (j:ℝ) ≤ 256 := by exact_mod_cast Nat.lt_succ_iff.mp h
  have p := pi192_near
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = (pi192:ℚ)/2^192 * j/512 := ⟨_, rfl⟩
  have xr : (x:ℝ) = (pi192:ℝ)/2^192 * j/512 := by rw [hx]; push_cast; rfl
  have q1 : (pi192:ℝ)/2^192 ≤ 3.15 := by unfold pi192; norm_num
  have q0 : (0:ℝ) ≤ (pi192:ℝ)/2^192 := by positivity
  have x1 : |(x:ℝ)| ≤ 1.6 := by
    rw [xr, abs_of_nonneg (by positivity)]
    calc (pi192:ℝ)/2^192 * j/512 ≤ 3.15 * 256/512 := by gcongr
      _ ≤ 1.6 := by norm_num
  have a := trig_near false (x := (x:ℝ)) (n := 40) (by
    rw [div_le_iff₀ (by norm_num)]; exact x1.trans (by norm_num))
  rw [series_cast, show (∑ i ∈ Finset.range 40, coeff false i * x^i) = sum j by rw [hx]; rfl] at a
  have a : |sin (x:ℝ) - (sum j : ℝ)| ≤ 1/2^131 := by
    refine (show |sin (x:ℝ) - (sum j : ℝ)| ≤ _ from a).trans ?_
    calc |(x:ℝ)|^40/((Nat.factorial 40 : ℕ) : ℝ)*2 ≤ 1.6^40/((Nat.factorial 40 : ℕ) : ℝ)*2 := by
          gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have b : |sine j - sin (x:ℝ)| ≤ 1/2^188 := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [xr, show π * j/512 - (pi192:ℝ)/2^192 * j/512 = (π - (pi192:ℝ)/2^192) * (j/512) by ring,
      abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ j/512 by positivity)]
    calc _ ≤ 1/2^188 * (256/512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨?_, ?_⟩
  · have := abs_sub_le (sine j) (sin (x:ℝ)) (sum j)
    linarith [show (1:ℝ)/2^188 + 1/2^131 ≤ 1/2^130 by norm_num]
  · rintro rfl
    decide +kernel

/-- **The table.** The two parts of an entry are finite, and their sum is `sin(π j/512)` with a
relative error below `2^-105`. -/
theorem entry {j : ℕ} (h : j ≤ 256) :
    finite (hi j) ∧ finite (lo j) ∧ 0 ≤ real64 (hi j) ∧ real64 (hi j) ≤ 1 ∧
      |real64 (lo j)| ≤ real64 (hi j)/2^53 ∧
      |real64 (hi j) + real64 (lo j) - sine j| ≤ sine j/2^105 := by
  obtain ⟨fh, fl, h0, h1, h2, h3, h4⟩ := checked j (by omega)
  obtain ⟨n, z⟩ := sine_near (show j < 257 by omega)
  have p := two_pow_pos 1074
  have e : ((((val (hi j) + val (lo j) : ℤ) : ℚ)/2^1074 : ℚ) : ℝ) =
      real64 (hi j) + real64 (lo j) := by
    unfold real64; push_cast; ring
  have h3 : |real64 (hi j) + real64 (lo j) - (sum j : ℝ)| ≤ (sum j : ℝ)/2^106 := by
    rw [← e]; exact_mod_cast h3
  refine ⟨fh, fl, ?_, ?_, ?_, ?_⟩
  · unfold real64
    have : (0:ℝ) ≤ val (hi j) := by exact_mod_cast h0
    positivity
  · unfold real64
    rw [div_le_one p]
    exact_mod_cast h1
  · have a : (2:ℝ)^53 * ((val (lo j)).natAbs : ℝ) ≤ ((val (hi j)).natAbs : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
      abs_of_nonneg (show (0:ℝ) ≤ val (hi j) by exact_mod_cast h0)] at a
    unfold real64
    rw [abs_div, abs_of_pos p, div_right_comm, div_le_div_iff_of_pos_right p,
      le_div_iff₀ (by positivity)]
    linarith
  · rcases Nat.eq_zero_or_pos j with j0 | j0
    · have s0 : sine j = 0 := by rw [j0]; simp [sine]
      rw [z j0, Rat.cast_zero, zero_div, sub_zero] at h3
      rw [s0, zero_div, sub_zero]; exact h3
    · have low : (6135:ℝ)/1000000 ≤ sum j := by
        have := (Rat.cast_le (K := ℝ)).mpr (h4 j0)
        push_cast at this; exact this
      generalize (sum j : ℝ) = s at *
      have k : (1:ℝ)/2^130 ≤ s/2^110 := by
        calc (1:ℝ)/2^130 ≤ 6135/1000000/2^110 := by norm_num
          _ ≤ s/2^110 := by gcongr
      obtain ⟨n1, n2⟩ := abs_le.mp n
      obtain ⟨m1, m2⟩ := abs_le.mp h3
      rw [abs_le]
      constructor <;> linarith

/-! The two reads of the table in the C code. -/

theorem get_hi (j : W) : get (get ASIF_M64_SINE j) 0#32 = hi j.toNat := rfl
theorem get_lo (j : W) : get (get ASIF_M64_SINE j) 1#32 = lo j.toNat := rfl

/-- The limit of the row changes nothing here. -/
theorem clamp {j : W} (h : j.toNat ≤ 256) : cond (BitVec.ult 256#32 j) 256#32 j = j := by
  rw [BitVec.ult, show (256#32).toNat = 256 from rfl, decide_eq_false (by omega), Bool.cond_false]

theorem other {j : W} (h : j.toNat ≤ 256) : (256#32 - j).toNat = 256 - j.toNat := by
  rw [BitVec.toNat_sub, show (256#32).toNat = 256 from rfl]; omega

/-- The entry `256-j` is the cosine. -/
theorem sine_other {j : ℕ} (h : j ≤ 256) : sine (256-j) = cos (π * j/512) := by
  unfold sine
  rw [Nat.cast_sub h, ← sin_pi_div_two_sub]
  congr 1; push_cast; ring

theorem sine_nonneg {j : ℕ} (h : j ≤ 256) : 0 ≤ sine j := by
  have jr : (j:ℝ) ≤ 256 := by exact_mod_cast h
  have p := pi_pos
  refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

theorem sine_le_one (j : ℕ) : sine j ≤ 1 := sin_le_one _

/-- All entries but the first are above `sin(π/512)`. -/
theorem sine_ge {j : ℕ} (h : j ≤ 256) (j0 : 0 < j) : 6134/1000000 ≤ sine j := by
  have n := (abs_le.mp (sine_near (show j < 257 by omega)).1).1
  have low := (Rat.cast_le (K := ℝ)).mpr ((checked j (by omega)).2.2.2.2.2.2 j0)
  push_cast at low
  norm_num at *
  linarith

end AsIfReal.Math64.SineTable
