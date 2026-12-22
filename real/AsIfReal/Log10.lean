import AsIfReal.Log2
import AsIf.MathCore.Log10Main
import AsIf.MathCore.Log10Ones
import AsIf.MathCore.Log10Cover

/-!
**The C function `as_if_log10f_cr` rounds `log10 x` correctly for every binary32 input.**

As for `logf`, the kernel walks over the midpoints of the results, and this module proves that the inputs whose
logarithm is close to a midpoint are in the lists of the walks. The polynomial is that of `log2f`.
-/

open AsIf AsIf.Log10 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.LogTools AsIf.Cross Real
open AsIf.Log2 (Decoded decoded word reciprocals cellLo cellHi)
open AsIfReal.Log
open AsIfReal.Log2 (log2_low decoded_value word_pos target_near)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

namespace AsIfReal.Log10

/-! `log 10`. -/

/-- `log 10`, in units of `2^-100`. -/
def ln10 : ℤ := 3*ln2 + lnTable.getD 50 0 - lnTable.getD 27 0

/-- `10 = 2^3*(180/256)/(144/256)`, and both numbers are centers of the table. -/
theorem ln10_near : |log 10 - (ln10 : ℝ)/2^100| ≤ 1/2^96 := by
  have a := table_near (j := 50) (by norm_num)
  have b := table_near (j := 27) (by norm_num)
  have c := ln2_near
  rw [show reciprocals.getD 50 0 = 144 by decide] at a
  rw [show reciprocals.getD 27 0 = 180 by decide] at b
  have e : log 10 = 3*log 2 + log ((180 : ℕ)/256) - log ((144 : ℕ)/256) := by
    rw [← show log ((2:ℝ)^3) = 3*log 2 by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  unfold ln10
  rw [e]
  push_cast at a b ⊢
  generalize log (180/256) = A at *
  generalize log (144/256) = B at *
  generalize ((lnTable.getD 50 0 : ℤ) : ℝ) = u at *
  generalize ((lnTable.getD 27 0 : ℤ) : ℝ) = v at *
  have n : (1:ℝ)/2^96 = 8*(1/2^99) := by norm_num
  rw [n]
  have pos : (0:ℝ) < 1/2^99 := by positivity
  generalize (1:ℝ)/2^99 = d at *
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem ln10_bounds : (2.3025:ℝ) ≤ log 10 ∧ log 10 ≤ 2.3026 := by
  have h := abs_le.mp ln10_near
  have a : (2.3025:ℚ) + 1/2^96 ≤ (ln10 : ℚ)/2^100 := by decide +kernel
  have b : (ln10 : ℚ)/2^100 + 1/2^96 ≤ 2.3026 := by decide +kernel
  have a := (Rat.cast_le (K := ℝ)).mpr a
  have b := (Rat.cast_le (K := ℝ)).mpr b
  push_cast at a b
  constructor <;> linarith [h.1, h.2]

theorem lg2_ratio : |(lg2 : ℚ)/2^100*((ln10 : ℚ)/2^100) - (ln2 : ℚ)/2^100| ≤ 1/2^99 ∧ 0 ≤ (lg2 : ℚ)/2^100 ∧
    (lg2 : ℚ)/2^100 ≤ 2/5 := by decide +kernel

theorem lg2_near : |log 2/log 10 - (lg2 : ℝ)/2^100| ≤ 1/2^96 := by
  obtain ⟨r, l0, l1⟩ := lg2_ratio
  have r := (Rat.cast_le (K := ℝ)).mpr r
  have l0 := (Rat.cast_le (K := ℝ)).mpr l0
  have l1 := (Rat.cast_le (K := ℝ)).mpr l1
  push_cast at r l0 l1
  have a := ln10_near
  have b := ln2_near
  have pos : 0 < log 10 := by linarith [ln10_bounds.1]
  generalize (lg2 : ℝ)/2^100 = L at *
  generalize (ln10 : ℝ)/2^100 = T at *
  generalize (AsIfReal.Log.ln2 : ℝ)/2^100 = N at *
  have e : log 2/log 10 - L = ((log 2 - N) - (L*T - N) - L*(log 10 - T))/log 10 := by field_simp; ring
  rw [e, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  have c : |L*(log 10 - T)| ≤ 2/5*(1/2^96) := by
    rw [abs_mul, abs_of_nonneg l0]; gcongr
  have s : |(log 2 - N) - (L*T - N) - L*(log 10 - T)| ≤ 1/2^99 + 1/2^99 + 2/5*(1/2^96) :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b r)) c)
  refine s.trans ?_
  have := mul_le_mul_of_nonneg_left ln10_bounds.1 (show (0:ℝ) ≤ 1/2^96 by positivity)
  refine le_trans ?_ this
  norm_num

/-! The target. -/

/-- The polynomial for an input is close to its logarithm. -/
theorem lg_target_near {x : BitVec 32} {e : ℤ} {m : ℕ} (d : Decoded x e m) (big : |logb 2 (real x)| ≤ 150) :
    |logb 10 (real x)*2^448 - (target ((m+2^16)/2^17) m e : ℤ)| ≤ 2^368 := by
  have h := target_near d
  have r := lg2_near
  obtain ⟨-, l0, l1⟩ := lg2_ratio
  have l0 := (Rat.cast_le (K := ℝ)).mpr l0
  have l1 := (Rat.cast_le (K := ℝ)).mpr l1
  push_cast at l0 l1
  unfold target
  generalize AsIf.Log2.target ((m+2^16)/2^17) m e = T at *
  have fl : |((T*lg2/2^100 : ℤ) : ℝ) - T*((lg2 : ℝ)/2^100)| ≤ 1 := by
    have a := Int.emod_add_mul_ediv (T*lg2) (2^100)
    have b := Int.emod_nonneg (T*lg2) (show (2^100 : ℤ) ≠ 0 by positivity)
    have c := Int.emod_lt_of_pos (T*lg2) (show (0:ℤ) < 2^100 by positivity)
    generalize T*lg2 % 2^100 = u at *
    generalize T*lg2/2^100 = v at *
    have a : (u:ℝ) + 2^100*v = T*lg2 := by exact_mod_cast a
    have b : (0:ℝ) ≤ u := by exact_mod_cast b
    have c : (u:ℝ) ≤ 2^100 := by exact_mod_cast c.le
    have e : (v:ℝ) - T*((lg2 : ℝ)/2^100) = -(u/2^100) := by
      rw [← mul_div_assoc, ← a]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_nonneg b, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ c (by positivity)
  generalize ((T*lg2/2^100 : ℤ) : ℝ) = F at *
  generalize (lg2 : ℝ)/2^100 = L at *
  have l2 : log 2 ≠ 0 := by have := log2_low; intro h; rw [h] at this; norm_num at this
  have v : logb 10 (real x) = logb 2 (real x)*(log 2/log 10) := by unfold logb; field_simp
  rw [v]
  generalize logb 2 (real x) = A at *
  generalize log 2/log 10 = R at *
  have e : A*R*2^448 - F = A*(R - L)*2^448 + (A*2^448 - T)*L - (F - T*L) := by ring
  have a1 : |A*(R - L)*2^448| ≤ 150*(1/2^96)*2^448 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity)]; gcongr
  have a2 : |(A*2^448 - T)*L| ≤ 2^368*(2/5) := by
    rw [abs_mul, abs_of_nonneg l0]; gcongr
  rw [e]
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) fl)).trans ?_
  norm_num

/-! The range of the logarithm. -/

/-- The logarithm of every input except those next to 1. -/
theorem lg_range {e : ℤ} {m : ℕ} (e1 : -149 ≤ e) (e2 : e < 128) (hm : m < 2^23)
    (g0 : e = 0 → 300 < m) (g1 : e = -1 → m < 2^23-600) :
    2.3026*(1/2^16 + 1/2^80) ≤ |log ((1 + (m:ℝ)/2^23)*2^e)| ∧
      (e ≠ 0 → e ≠ -1 → 0.69 ≤ |log ((1 + (m:ℝ)/2^23)*2^e)|) ∧
      log ((1 + (m:ℝ)/2^23)*2^e) ≤ 88.7229 ∧ -103.2790 ≤ log ((1 + (m:ℝ)/2^23)*2^e) := by
  have m0 : (0:ℝ) ≤ m/2^23 := by positivity
  have m1 : (m:ℝ)/2^23 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hm
  have l := log_nonneg (show 1 ≤ 1 + (m:ℝ)/2^23 by linarith)
  have l' := log_le_log (by linarith) (show 1 + (m:ℝ)/2^23 ≤ 2 by linarith)
  have two := abs_le.mp ln2_near
  have t1 : log 2 ≤ 0.69314720 := by
    have : (AsIfReal.Log.ln2 : ℝ)/2^100 + 1/2^99 ≤ 0.69314720 := by unfold AsIfReal.Log.ln2; norm_num
    linarith [two.2]
  have t2 : 0.693 ≤ log 2 := by linarith [log2_low, show (0.693:ℝ) = 693/1000 by norm_num]
  have v : log ((1 + (m:ℝ)/2^23)*2^e) = log (1 + (m:ℝ)/2^23) + e*log 2 := by
    rw [log_mul (by positivity) (by positivity), log_zpow]
  have r1 : (-149:ℝ) ≤ e := by exact_mod_cast e1
  have r2 : (e:ℝ) ≤ 127 := by exact_mod_cast (by omega : e ≤ 127)
  have small : (2.3026:ℝ)*(1/2^16 + 1/2^80) ≤ 0.69 := by norm_num
  have far : e ≠ 0 → e ≠ -1 → 0.69 ≤ |log ((1 + (m:ℝ)/2^23)*2^e)| := by
    intro z o
    rw [v]
    rcases (by omega : 1 ≤ e ∨ e ≤ -2) with p | p
    · refine le_trans ?_ (le_abs_self _)
      have : (1:ℝ) ≤ e := by exact_mod_cast p
      nlinarith
    · refine le_trans ?_ (neg_le_abs _)
      have : (e:ℝ) ≤ -2 := by exact_mod_cast p
      nlinarith
  refine ⟨?_, far, by rw [v]; nlinarith, by rw [v]; nlinarith⟩
  by_cases z : e = 0
  · refine le_trans ?_ (le_abs_self _)
    have big : (301:ℝ) ≤ m := by exact_mod_cast g0 z
    have b : (301:ℝ)/2^23 ≤ m/2^23 := by gcongr
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + (m:ℝ)/2^23 by linarith)
    have : (1 + (m:ℝ)/2^23)⁻¹ ≤ (1 + 301/2^23)⁻¹ := by gcongr
    have : (2.3026:ℝ)*(1/2^16 + 1/2^80) ≤ 1 - (1 + 301/2^23)⁻¹ := by norm_num
    rw [v, z, Int.cast_zero, zero_mul]
    linarith
  by_cases o : e = -1
  · refine le_trans ?_ (neg_le_abs _)
    have big : (m:ℝ) ≤ 2^23-601 := by
      have : m + 601 ≤ 2^23 := by have := g1 o; omega
      have : (m:ℝ) + 601 ≤ 2^23 := by exact_mod_cast this
      linarith
    have := log_le_sub_one_of_pos (show 0 < (1 + (m:ℝ)/2^23)*2^e by positivity)
    have b : (m:ℝ)/2^23 ≤ (2^23-601)/2^23 := by gcongr
    have : (1 + (m:ℝ)/2^23)*2^e ≤ (1 + (2^23-601)/2^23)*2^e := by gcongr
    have : (1 + (2^23-601)/2^23 : ℝ)*2^e = 1 - 601/2^24 := by rw [o]; norm_num
    have : (2.3026:ℝ)*(1/2^16 + 1/2^80) ≤ 601/2^24 := by norm_num
    linarith
  · exact small.trans (far z o)

/-- The error of the arithmetic and the reach of the walks. The factor turns `log10` into `log`. -/
theorem lg_room {e : ℤ} (e1 : -149 ≤ e) (e2 : e < 128) : margin e ≤ 2^416 ∧ (e = 0 ∨ e = -1 → margin e ≤ 2^404) ∧
    ((margin e : ℝ) + 2^368)/2^448*2.3026 + 400/2^60 ≤ 1/2^37 ∧
    ∀ d : ℕ, d ≤ 1 → grain (e-d) ≤ 2^23 ∧
      ((margin e : ℝ) + 2^368)/2^448*2.3026 + 400/2^60 ≤ grain (e-d)/2^60 := by
  have m : margin e = (reach e*12288 + 9218)*2^388 := by unfold margin gap; omega
  have r : reach e ≤ 150 := by unfold reach; split <;> omega
  have c : ((margin e : ℝ) + 2^368)/2^448 = (reach e*12288 + 9218 + 1/2^20)/2^60 := by
    rw [m]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have r' : (reach e : ℝ) ≤ 150 := by exact_mod_cast r
  refine ⟨?_, ?_, ?_, fun d hd => ⟨?_, ?_⟩⟩
  · rw [m]
    calc (reach e*12288 + 9218)*2^388 ≤ 2^28*2^388 := Nat.mul_le_mul_right _ (by omega)
      _ = 2^416 := by rw [← pow_add]
  · intro h
    have : reach e = 2 := by rcases h with rfl | rfl <;> decide
    rw [m, this]
    calc (2*12288 + 9218)*2^388 ≤ 2^16*2^388 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^404 := by rw [← pow_add]
  · rw [c]
    calc ((reach e : ℝ)*12288 + 9218 + 1/2^20)/2^60*2.3026 + 400/2^60 ≤
          (150*12288 + 9218 + 1/2^20)/2^60*2.3026 + 400/2^60 := by gcongr
      _ ≤ _ := by norm_num
  · unfold grain; split <;> omega
  · rw [c]
    have g : reach e*28295 + 21700 ≤ grain (e-d) := by unfold grain reach; split <;> split <;> omega
    have g : (reach e : ℝ)*28295 + 21700 ≤ grain (e-d) := by exact_mod_cast g
    rw [div_mul_eq_mul_div, ← add_div]
    gcongr
    have : (1:ℝ)/2^20 ≤ 1 := by norm_num
    have : (0:ℝ) ≤ reach e := by positivity
    linarith

/-! The powers of ten. -/

theorem getD_drop (l : List Power) (n i : ℕ) (d : Power) : (l.drop n).getD i d = l.getD (n+i) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- From the power 40, which is `10` or `1/10`, down to 0 and up to 46. -/
theorem all_powers {l : List Power} {s : ℝ} (sq : squares l = true) (len : l.length = 47)
    (base : |plog (l.getD 40 ⟨0, 0⟩) - 2^40*s| ≤ 1/2^122) {n : ℕ} (hn : n < 47) :
    |plog (l.getD n ⟨0, 0⟩) - 2^n*s| ≤ 1/2^80 := by
  by_cases h : n ≤ 40
  · exact (powers_down sq ⟨0, 0⟩ (by rw [len]; norm_num) base h).trans (by norm_num)
  · obtain ⟨i, rfl⟩ : ∃ i, n = 40 + i := ⟨n-40, by omega⟩
    have := powers_up (squares_drop sq 40) (s := 2^40*s) (r := 1/2^122) ⟨0, 0⟩ (by rwa [getD_drop, Nat.add_zero])
      (n := i) (by rw [List.length_drop, len]; omega)
    rw [getD_drop] at this
    rw [show 2^(40+i)*s = 2^i*(2^40*s) by rw [pow_add]; ring]
    refine this.trans ?_
    calc (2:ℝ)^i*(1/2^122 + 1/2^122) ≤ 2^6*(1/2^122 + 1/2^122) := by gcongr <;> [norm_num; omega]
      _ ≤ _ := by norm_num

theorem ten_powers {n : ℕ} (hn : n < 47) : |plog (upPowers.getD n ⟨0, 0⟩) - 2^n*(log 10/2^40)| ≤ 1/2^80 := by
  have ok := powers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  refine all_powers ok.1.1.1 ok.1.2 ?_ hn
  have a : (upPowers.getD 40 ⟨0, 0⟩).M = 5*2^126 ∧ (upPowers.getD 40 ⟨0, 0⟩).E = 3 := by decide +kernel
  rw [mul_div_cancel₀ _ (by positivity)]
  have e : plog (upPowers.getD 40 ⟨0, 0⟩) = log 10 := by
    unfold plog
    rw [a.1, a.2, Nat.cast_mul, cast_two, log_mul (by norm_num) (by positivity), log_two_pow,
      show (10:ℝ) = 5*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  rw [e, _root_.sub_self, abs_zero]
  positivity

theorem tenth_powers {n : ℕ} (hn : n < 47) :
    |plog (downPowers.getD n ⟨0, 0⟩) - 2^n*(-(log 10/2^40))| ≤ 1/2^80 := by
  have ok := powers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  refine all_powers ok.1.1.2 ok.2 ?_ hn
  have a : (downPowers.getD 40 ⟨0, 0⟩).E = -4 ∧ ((10*(downPowers.getD 40 ⟨0, 0⟩).M : ℕ) - (2^132 : ℕ) : ℤ).natAbs ≤ 10 ∧
      2^128 ≤ (downPowers.getD 40 ⟨0, 0⟩).M := by decide +kernel
  generalize downPowers.getD 40 ⟨0, 0⟩ = p at *
  obtain ⟨M, E⟩ := p
  dsimp only at a
  obtain ⟨rfl, near, low⟩ := a
  rw [mul_neg, mul_div_cancel₀ _ (by positivity)]
  have low := cast_pow_le low
  have near := cast_near near
  rw [Nat.cast_mul, cast_two, Nat.cast_ofNat] at near
  have pos : (0:ℝ) < M := lt_of_lt_of_le (by positivity) low
  have c := log_close (a := 10*(M:ℝ)) (b := 2^132) (B := 2^128) (d := 10) (by positivity) (by linarith) (by
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)) near
  have e : plog ⟨M, -4⟩ - -log 10 = log (10*(M:ℝ)) - log (2^132) := by
    unfold plog
    rw [log_mul (by norm_num) pos.ne', log_two_pow]
    push_cast; ring
  rw [e]
  exact c.trans (by norm_num)

/-! The walks. -/

theorem lg_walk_at {i : ℕ} (hi : i < 22) : ∃ u ∈ ups, ∃ v ∈ downs, Fits (upPowers.getD · ⟨0, 0⟩) i u ∧
    Fits (downPowers.getD · ⟨0, 0⟩) i v ∧ u.blocks ≤ 256 ∧ v.blocks ≤ 256 ∧
    ((i = 21 ∧ u.blocks = 53 ∧ v.blocks = 103) ∨ (u.blocks = 256 ∧ v.blocks = 256)) := by
  have := List.all_eq_true.mp walks_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u v hu hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, v, List.mem_of_getElem? hv, walk_fits this.1.1, walk_fits this.1.2, by omega,
      by omega, by omega⟩
  · exact absurd this (by decide)

/-- **Every input except 1**: the arithmetic selects the right word, unless the input is in the table of hard
cases. If the logarithm is close to a midpoint, then a walk lists the input, and the kernel has checked it. -/
theorem lg_inputs {x : BitVec 32} {e : ℤ} {m : ℕ} (d : Decoded x e m) (one : e = 0 → 0 < m)
    (T : |logb 10 (real x)*2^448 - (target ((m+2^16)/2^17) m e : ℤ)| ≤ 2^368) :
    Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨ word e m ∈ hardWords := by
  have b := d.bound
  have e1 := d.low
  have e2 := d.high
  by_cases near0 : e = 0 ∧ m ≤ 300
  · obtain ⟨rfl, h⟩ := near0
    exact input_sound (above (one rfl) h) b e1 e2 d.valid
  by_cases near1 : e = -1 ∧ 2^23-600 ≤ m
  · obtain ⟨rfl, h⟩ := near1
    exact input_sound (below h b) b e1 e2 d.valid
  have j65 : (m+2^16)/2^17 < 65 := by omega
  obtain ⟨fw, vw⟩ := Log2.exp_word e1 e2
  obtain ⟨fh, fl, near⟩ := sum_near (m := m) j65 (by unfold cellLo; omega) (by unfold cellHi; omega) e1 e2 fw vw
  obtain ⟨r0, r1, r2, r3⟩ := lg_range e1 e2 b (by omega) (by omega)
  rw [← decoded_value d] at r0 r1 r2 r3
  obtain ⟨m416, m404, δ1, δ2⟩ := lg_room e1 e2
  obtain ⟨t0, t1⟩ := ln10_bounds
  have tpos : 0 < log 10 := by linarith
  have dec := decoded_value d
  have vl : log (real x) = logb 10 (real x)*log 10 := by unfold logb; field_simp
  generalize hP : target ((m+2^16)/2^17) m e = P at *
  generalize logb 10 (real x) = A at *
  have absl : |log (real x)| = |A| * log 10 := by rw [vl, abs_mul, abs_of_pos tpos]
  have size : |A| * 2^448 - 2^368 ≤ |(P:ℝ)| ∧ |(P:ℝ)| ≤ |A| * 2^448 + 2^368 := by
    have h1 := abs_sub_abs_le_abs_sub (A*2^448) (P:ℝ)
    have h2 := abs_sub_abs_le_abs_sub (P:ℝ) (A*2^448)
    rw [abs_sub_comm (P:ℝ)] at h2
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity)] at h1 h2
    constructor <;> linarith
  -- The binade of the result.
  have p1 : 2^432 ≤ P.natAbs := by
    have a : 1/2^16 + 1/2^80 ≤ |A| := by
      by_contra c
      have : |A| * log 10 < (1/2^16 + 1/2^80)*2.3026 := by
        have c := not_le.mp c
        calc |A| * log 10 ≤ |A| * 2.3026 := by gcongr
          _ < _ := by gcongr
      rw [← absl] at this
      linarith
    have a := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2^448 by positivity)
    rw [show ((1:ℝ)/2^16 + 1/2^80)*2^448 = 2^432 + 2^368 by norm_num] at a
    have a : (2:ℝ)^432 ≤ |(P:ℝ)| := by linarith [size.1]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← cast_two] at a
    exact Nat.cast_le.mp a
  have p3 : e ≠ 0 → e ≠ -1 → 2^446 ≤ P.natAbs := by
    intro z o
    have h := r1 z o
    have a : 1/4 + 1/2^80 ≤ |A| := by
      by_contra c
      have : |A| * log 10 ≤ (1/4 + 1/2^80)*2.3026 := by
        have c := (not_le.mp c).le
        gcongr
      rw [← absl] at this
      have : ((1:ℝ)/4 + 1/2^80)*2.3026 < 0.69 := by norm_num
      linarith
    have a := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2^448 by positivity)
    rw [show ((1:ℝ)/4 + 1/2^80)*2^448 = 2^446 + 2^368 by norm_num] at a
    have a : (2:ℝ)^446 ≤ |(P:ℝ)| := by linarith [size.1]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← cast_two] at a
    exact Nat.cast_le.mp a
  have p2 : P.natAbs < 2^454 := by
    have a : |A| ≤ 50 := by
      by_contra c
      have c := (not_le.mp c).le
      have : 50*2.3025 ≤ |A| * log 10 := by gcongr
      rw [← absl] at this
      have h0 : |log (real x)| ≤ 104 := abs_le.mpr ⟨by linarith, by linarith⟩
      norm_num at this
      linarith
    have a := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2^448 by positivity)
    have h3 : (50:ℝ)*2^448 + 2^368 < 2^454 := by norm_num
    have a : |(P:ℝ)| < 2^454 := by linarith [size.2]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← cast_two] at a
    exact Nat.cast_lt.mp a
  obtain ⟨i, hi, i14, q1, q2⟩ : ∃ i < 22, (e ≠ 0 → e ≠ -1 → 14 ≤ i) ∧ 2^(432+i) ≤ P.natAbs ∧ P.natAbs < 2^(433+i) := by
    have P0 : P.natAbs ≠ 0 := by
      have : 0 < 2^432 := by positivity
      omega
    have l1 := (Nat.le_log2 P0).mpr p1
    have l2 := (Nat.log2_lt P0).mpr p2
    refine ⟨P.natAbs.log2 - 432, by omega, fun z o => ?_, ?_, ?_⟩
    · have := (Nat.le_log2 P0).mpr (p3 z o); omega
    · rw [show 432 + (P.natAbs.log2 - 432) = P.natAbs.log2 by omega]; exact Nat.log2_self_le P0
    · rw [show 433 + (P.natAbs.log2 - 432) = P.natAbs.log2 + 1 by omega]; exact Nat.lt_log2_self
  clear p1 p2 p3 size r0 r1
  have H1 : 2^(432+i) = 2^24*2^(448-(40-i)) := by rw [← pow_add]; congr 1; omega
  have H2 : 2^(433+i) = 2^25*2^(448-(40-i)) := by rw [← pow_add]; congr 1; omega
  rw [H1] at q1
  rw [H2] at q2
  have fine : 2*margin e ≤ 2^(448-(40-i)) := by
    by_cases s : e = 0 ∨ e = -1
    · have : 2^405 ≤ 2^(448-(40-i)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2^405 = 2*2^404 := by rw [pow_succ, mul_comm]
      have := m404 s
      omega
    · have : 2^417 ≤ 2^(448-(40-i)) := Nat.pow_le_pow_right (by norm_num) (by
        have := i14 (fun h => s (.inl h)) (fun h => s (.inr h)); omega)
      have : 2^417 = 2*2^416 := by rw [pow_succ, mul_comm]
      omega
  clear m416 m404 i14 H1 H2
  by_cases far : ∀ z : ℤ, z % 2 = 1 → margin e ≤ (P - z*((2^(448-(40-i)) : ℕ) : ℤ)).natAbs
  · left
    unfold roundC
    exact side_of_sweep (P := P) (D := margin e) fh fl (a := 40-i) (by omega) near fine far q1 q2.le
  -- The logarithm is close to a midpoint.
  simp only [not_forall, not_le] at far
  obtain ⟨z, odd, hit⟩ := far
  have hH : 0 < 2^(448-(40-i)) := by positivity
  have hHr : (2:ℝ)^448*2^i*(1/2^40) = ((2^(448-(40-i)) : ℕ) : ℝ) := by
    rw [cast_two, show 448-(40-i) = 408+i by omega, pow_add]
    norm_num
    ring
  generalize 2^(448-(40-i)) = H at *
  obtain ⟨t, ht, sz⟩ : ∃ t : ℕ, t < 2^23 ∧ z.natAbs = 2^24 + 2*t + 1 := by
    have : 2^24 ≤ z.natAbs ∧ z.natAbs ≤ 2^25 := by
      constructor
      · by_contra c
        have a : z.natAbs + 1 ≤ 2^24 := by omega
        have a := Nat.mul_le_mul_right H a
        have a' : (z*(H:ℤ)).natAbs = z.natAbs*H := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.add_mul, one_mul] at a
        generalize z*(H:ℤ) = Z at *
        generalize z.natAbs*H = Z' at *
        omega
      · by_contra c
        have a : 2^25 + 1 ≤ z.natAbs := by omega
        have a := Nat.mul_le_mul_right H a
        have a' : (z*(H:ℤ)).natAbs = z.natAbs*H := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.add_mul, one_mul] at a
        generalize z*(H:ℤ) = Z at *
        generalize z.natAbs*H = Z' at *
        omega
    exact ⟨(z.natAbs - 2^24)/2, by omega, by omega⟩
  have dist : |log (real x) - z*(2^i*(log 10/2^40))| ≤ ((margin e : ℝ) + 2^368)/2^448*2.3026 := by
    have h1 : |(P:ℝ) - z*H| ≤ margin e := by
      have : |P - z*(H:ℤ)| ≤ (margin e : ℤ) := by rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr hit.le
      have := (Int.cast_le (R := ℝ)).mpr this
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using this
    have h3 : |A - z*(2^i*(1/2^40))| ≤ ((margin e : ℝ) + 2^368)/2^448 := by
      rw [le_div_iff₀ (by positivity), ← abs_of_pos (show (0:ℝ) < 2^448 by positivity), ← abs_mul]
      have h2 := abs_add_le (A*2^448 - (P:ℝ)) ((P:ℝ) - z*H)
      have e : (A - z*(2^i*(1/2^40)))*2^448 = (A*2^448 - P) + (P - z*H) := by rw [← hHr]; ring
      rw [e]
      linarith
    rw [vl, show A*log 10 - z*(2^i*(log 10/2^40)) = (A - z*(2^i*(1/2^40)))*log 10 by ring, abs_mul, abs_of_pos tpos]
    gcongr
  have value : real x = ((2^23+m : ℕ) : ℝ)*2^(e-23) := by
    rw [dec, zpow_sub₀ (by norm_num), Nat.cast_add, cast_two]
    norm_num
    ring
  obtain ⟨u, hu, v, hv, fu, fv, bu, bv, blocks⟩ := lg_walk_at hi
  have finish {w : Walk} (all : w.hits.all hitOk = true)
      (lists : ∃ d : ℕ, d ≤ 1 ∧ (t, (2^23+m)*2^d, e-d) ∈ w.hits) :
      Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨ word e m ∈ hardWords := by
    obtain ⟨k, k1, mem⟩ := lists
    have := hit_sound (List.all_eq_true.mp all _ mem) (m := m) (d := k) b k1 rfl
      (by rwa [Int.sub_add_cancel]) (by rwa [Int.sub_add_cancel]) (by rw [Int.sub_add_cancel]; exact d.valid)
    rwa [Int.sub_add_cancel] at this
  rw [← hP]
  have δ0 : ((margin e : ℝ) + 2^368)/2^448*2.3026 ≤ 1/2^30 := by
    have : (0:ℝ) ≤ 400/2^60 := by positivity
    have : (1:ℝ)/2^37 ≤ 1/2^30 := by norm_num
    linarith
  -- The last midpoint below the largest results.
  have last {B : ℝ} {n : ℕ} (top : (2^24 + 2*(t:ℝ) + 1)*(2^21*(log 10/2^40)) ≤ B + 1/2^30)
      (cap : B + 1/2^30 ≤ (2^24 + 2*(n:ℝ))*(2^21*(2.3025/2^40))) : t < n := by
    by_contra c
    have c : (n:ℝ) ≤ t := by exact_mod_cast not_lt.mp c
    have : (2^24 + 2*(n:ℝ))*(2^21*(2.3025/2^40)) ≤ (2^24 + 2*(t:ℝ))*(2^21*(log 10/2^40)) := by gcongr
    have : (0:ℝ) < 1*(2^21*(log 10/2^40)) := by positivity
    linarith
  rcases lt_or_ge 0 z with s | s
  · have cz : (z:ℝ) = 2^24 + 2*t + 1 := by exact_mod_cast (by omega : z = 2^24 + 2*(t:ℤ) + 1)
    rw [cz] at dist
    refine finish (ups_hits u hu) (walk_lists fu (ups_clear u hu) (s := log 10/2^40) (fun n hn => ten_powers (by omega)) bu
      ?_ (by omega) (by omega) (by rw [← value, mul_assoc]; exact dist) δ1 δ2)
    rcases blocks with ⟨rfl, bu, -⟩ | ⟨bu, -⟩ <;> rw [bu]
    · have h := (abs_le.mp dist).1
      exact last (B := 88.7229) (by linarith) (by norm_num)
    · omega
  · have cz : (z:ℝ) = -(2^24 + 2*t + 1) := by exact_mod_cast (by omega : z = -(2^24 + 2*(t:ℤ) + 1))
    rw [cz] at dist
    refine finish (downs_hits v hv) (walk_lists fv (downs_clear v hv) (s := -(log 10/2^40)) (fun n hn => tenth_powers (by omega)) bv
      ?_ (by omega) (by omega) (by
        rw [← value]
        rwa [show (2^24 + 2*(t:ℝ) + 1)*2^i*-(log 10/2^40) = -(2^24 + 2*t + 1)*(2^i*(log 10/2^40)) by ring]) δ1 δ2)
    rcases blocks with ⟨rfl, -, bv⟩ | ⟨-, bv⟩ <;> rw [bv]
    · have h := (abs_le.mp dist).2
      exact last (B := 103.2790) (by linarith) (by norm_num)
    · omega

end AsIfReal.Log10

/-! The theorem. -/

namespace AsIfReal
open AsIfReal.Log10

/-- **`as_if_log10f_cr` is correctly rounded.** For every positive finite input except 1, normal or
subnormal, the result is the binary32 number nearest to the real number `log10 x`, ties to even. -/
theorem log10f_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) (one : real x ≠ 1) :
    Rounds (logb 10 (real x)) (as_if_log10f_cr x) := by
  obtain ⟨p, t⟩ := word_pos fx pos
  have ne : x.toNat ≠ 0x3f800000 := by
    intro h
    apply one
    rw [show x = 0x3f800000#32 from BitVec.eq_of_toNat_eq h]
    unfold real
    rw [show val 0x3f800000#32 = 2^149 by decide +kernel]
    rw [Int.cast_pow, Int.cast_ofNat, div_self (by positivity)]
  obtain ⟨e, m, d⟩ := decoded p t
  have big : |logb 2 (real x)| ≤ 150 := by
    have b := d.bound
    have m0 : (0:ℝ) ≤ m/2^23 := by positivity
    have m1 : (m:ℝ)/2^23 < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast b
    have r1 : (-149:ℝ) ≤ e := by exact_mod_cast d.low
    have r2 : (e:ℝ) ≤ 127 := by exact_mod_cast (by have := d.high; omega : e ≤ 127)
    have two : (1:ℝ) < 2 := by norm_num
    have l0 := logb_nonneg two (show 1 ≤ 1 + (m:ℝ)/2^23 by linarith)
    have l1 := logb_le_logb_of_le two (by linarith) (show 1 + (m:ℝ)/2^23 ≤ 2 by linarith)
    rw [logb_self_eq_one two] at l1
    have v : logb 2 (real x) = logb 2 (1 + (m:ℝ)/2^23) + e := by
      rw [decoded_value d, logb_mul (by positivity) (by positivity), ← rpow_intCast, logb_rpow (by norm_num) (by norm_num)]
    rw [v, abs_le]
    constructor <;> linarith
  have T := lg_target_near d big
  refine rounds_of_side ?_ T
  by_cases hard : x ∈ hardWords
  · have := List.all_eq_true.mp entries_ok x hard
    unfold entryOk at this
    dsimp only at this
    rw [d.frac, d.exp] at this
    exact side_of_check this
  rw [ordinary p t ne hard, outcome_eq d]
  refine (lg_inputs d (fun z => ?_) T).resolve_right (by rw [← d.word]; exact hard)
  -- The input with the fields 0 and 0 is 1.
  by_contra c
  obtain rfl : m = 0 := by omega
  subst z
  exact ne (by rw [d.word]; decide)

/-- `log10 1 = 0` is exact, with a positive sign. -/
theorem log10f_one {x : BitVec 32} (fx : finite x) (one : real x = 1) : as_if_log10f_cr x = 0#32 := by
  have v : val x = val 0x3f800000#32 := by
    rw [show val 0x3f800000#32 = 2^149 by decide +kernel]
    unfold real at one
    rw [div_eq_one_iff_eq (by positivity)] at one
    exact_mod_cast one
  rw [word_eq fx (by unfold finite; decide) v (by rw [v]; decide +kernel)]
  exact of_one

/-- The remaining inputs. Zeros of either sign give `-inf`, `+inf` gives `+inf`,
negative numbers and `-inf` give the NaN `0x7fc00000`, and a NaN gives a NaN. -/
theorem log10f_special :
    as_if_log10f_cr 0#32 = 0xff800000#32 ∧ as_if_log10f_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_log10f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_log10f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 →
      0x7f800000 < (as_if_log10f_cr x).toNat % 2^31 := by
  refine ⟨of_zero.1, of_zero.2, of_infinity, fun x => of_negative, fun x h => ?_⟩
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
