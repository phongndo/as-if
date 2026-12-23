import AsIfReal.Log2p1Target
import AsIf.MathCore.Log2p1All

/-!
The walks of `log2p1f` beyond 1/8: an input with `log2 (1 + x)` close to a midpoint of two results is in the
lists. The walks step through `log (1 + x)` in units of `log 2/2^31`.
-/

namespace AsIfReal.Log2p1
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Cross Real AsIfReal.Log
open AsIf.Log2p1 (clearAt clearAt_sound inMain two_dvd grain fineA shiftS gridValue ups downs upPowers downPowers
  powers_ok ups_fit downs_fit cls gapMax)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-! The powers of 2. -/

/-- The entries from 31 on are exact. -/
theorem exact_power {l : List Power} {n : ℕ} {k : ℤ} (h : l.getD n ⟨0, 0⟩ = ⟨340282366920938463463374607431768211456, k⟩) :
    plog (l.getD n ⟨0, 0⟩) = (k + 0)*log 2 := by
  rw [h]
  unfold plog
  rw [show ((340282366920938463463374607431768211456 : ℕ) : ℝ) = 2^128 by norm_num, log_pow]
  push_cast
  ring

theorem up_powers {n : ℕ} (hn : n < 38) : |plog (upPowers.getD n ⟨0, 0⟩) - 2^n*(log 2/2^31)| ≤ 1/2^80 := by
  have ok := powers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  by_cases c : n ≤ 31
  · have last : |plog (upPowers.getD 31 ⟨0, 0⟩) - 2^31*(log 2/2^31)| ≤ 0 := by
      rw [exact_power (k := 1) rfl]
      rw [show ((1:ℤ) + 0 : ℝ)*log 2 - 2^31*(log 2/2^31) = 0 by push_cast; ring, abs_zero]
    exact (powers_down ok.1.1.1 ⟨0, 0⟩ (n := 31) (by rw [ok.1.2]; norm_num) last c).trans (by norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 31 + k := ⟨n - 31, by omega⟩
    have e : upPowers.getD (31+k) ⟨0, 0⟩ = ⟨340282366920938463463374607431768211456, 2^k⟩ := by
      have : k < 7 := by omega
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        omega
      all_goals rfl
    rw [exact_power e]
    rw [show (((2^k : ℤ) : ℝ) + 0)*log 2 - 2^(31+k)*(log 2/2^31) = 0 by push_cast; rw [pow_add]; field_simp; ring,
      abs_zero]
    positivity

theorem down_powers {n : ℕ} (hn : n < 38) : |plog (downPowers.getD n ⟨0, 0⟩) - 2^n*(-(log 2/2^31))| ≤ 1/2^80 := by
  have ok := powers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  by_cases c : n ≤ 31
  · have last : |plog (downPowers.getD 31 ⟨0, 0⟩) - 2^31*(-(log 2/2^31))| ≤ 0 := by
      rw [exact_power (k := -1) rfl]
      rw [show ((-1:ℤ) + 0 : ℝ)*log 2 - 2^31*(-(log 2/2^31)) = 0 by push_cast; ring, abs_zero]
    exact (powers_down ok.1.1.2 ⟨0, 0⟩ (n := 31) (by rw [ok.2]; norm_num) last c).trans (by norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 31 + k := ⟨n - 31, by omega⟩
    have e : downPowers.getD (31+k) ⟨0, 0⟩ = ⟨340282366920938463463374607431768211456, -2^k⟩ := by
      have : k < 7 := by omega
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        omega
      all_goals rfl
    rw [exact_power e]
    rw [show (((-2^k : ℤ) : ℝ) + 0)*log 2 - 2^(31+k)*(-(log 2/2^31)) = 0 by push_cast; rw [pow_add]; field_simp; ring,
      abs_zero]
    positivity

theorem up_at {i : ℕ} (hi : i < 10) : ∃ u ∈ ups, Fits (upPowers.getD · ⟨0, 0⟩) (i+4) u ∧ u.blocks = 256 := by
  have := List.all_eq_true.mp ups_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u hu
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, walk_fits this.1, this.2⟩
  · exact absurd this (by decide)

theorem down_at {i : ℕ} (hi : i < 8) : ∃ u ∈ downs, Fits (downPowers.getD · ⟨0, 0⟩) (i+4) u ∧ u.blocks = 256 := by
  have := List.all_eq_true.mp downs_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u hu
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, walk_fits this.1, this.2⟩
  · exact absurd this (by decide)

/-! The walks. -/

/-- **An entry for every close midpoint.** `Y` is `1 + x`, and `t` the midpoint `(2^24 + 2*t + 1)*2^h*s`. -/
theorem cross {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) (cl : clearAt grain fineA shiftS u = true)
    {s : ℝ} (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) (few : u.blocks ≤ 256) {t : ℕ}
    (ht : t < u.blocks*2^15) {Y ε : ℝ} (Y0 : 0 < Y) (near : |log Y - (2^24 + 2*t + 1)*2^h*s| ≤ ε)
    (room0 : ε + 400/2^60 ≤ 2^23/2^60)
    (room : ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → grain e ≤ 2^23 ∧ ε + 400/2^60 ≤ grain e/2^60) {V : ℤ}
    (grid : ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → ∃ N : ℕ, gridValue N e = V ∧ ∀ a b : ℕ,
      (a:ℝ) < Y*2^(122-e) → Y*2^(122-e) ≤ b → a < N*2^fineA e + shiftS e ∧ N*2^fineA e + shiftS e ≤ b) :
    ∃ N e, (t, N, e) ∈ u.hits ∧ gridValue N e = V := by
  have hb : t/2^15 < 256 := by omega
  have hb' : t/2^15 < u.blocks := by omega
  have hi : t%2^15 < 2^15 := Nat.mod_lt _ (by positivity)
  have tt : t/2^15*2^15 + t%2^15 = t := by omega
  have snd := fun {N : ℕ} => clearAt_sound (N := N) cl hb' (i := t%2^15) (by rw [ok.size]; exact hi)
  have btw := fun {X δ : ℝ} (X0 : 0 < X) => between ok hP hb hi (δ := δ) X0
  obtain ⟨c1, c2, -⟩ := state_near ok hP (t/2^15)
  rw [ok.size, tt] at snd
  have ct : ((t/2^15 : ℕ) : ℝ)*2^15 + ((t%2^15 : ℕ) : ℝ) = t := by
    have := congrArg (Nat.cast (R := ℝ)) tt
    rwa [Nat.cast_add, Nat.cast_mul, cast_two] at this
  rw [ct] at btw
  clear hb hb' hi tt ct ht few
  generalize u.state (t/2^15) = x at *
  obtain ⟨c, e⟩ := x
  dsimp only at *
  have X0 : (0:ℝ) < Y*2^(23-e) := by positivity
  have hX : |log (Y*2^(23-e)) + ((e:ℝ) - 23)*log 2 - (2^24 + 2*t + 1)*2^h*s| ≤ ε := by
    rw [log_mul Y0.ne' (by positivity), log_zpow]
    push_cast
    rwa [show log Y + (23-(e:ℝ))*log 2 + ((e:ℝ)-23)*log 2 = log Y by ring]
  have scale : Y*2^(23-e)*2^99 = Y*2^(122-e) := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  -- The exponent.
  have r := btw X0 hX (g := 2^23) (le_refl _) (by rw [cast_two]; exact room0)
  rw [scale] at r
  have e1 : (2:ℝ)^122 < Y*2^(122-e) := by
    refine lt_of_le_of_lt ?_ r.1
    rw [← Nat.cast_mul]
    refine cast_pow_le (ok.range1.trans (Nat.mul_le_mul ?_ (bottom_le _ _)))
    have := ok.low1
    unfold shrink
    omega
  have e2 : Y*2^(122-e) < 2^124 := by
    refine lt_of_le_of_lt r.2 ?_
    rw [← Nat.cast_add, ← Nat.cast_mul, ← cast_two]
    refine Nat.cast_lt.mpr (lt_of_lt_of_le ?_ ok.range2)
    refine Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt ?_ c2) ?_ (by omega)
    · unfold shrink; omega
    · have := lane_le u.factors (t%2^15)
      unfold gain
      rw [show 2*2^23*top u.factors/2^60 = top u.factors/2^36 by omega]
      omega
  clear r
  have z (a : ℤ) (n : ℕ) (h : a = n) : (2:ℝ)^a = 2^n := by rw [h, zpow_natCast]
  have Q : (0:ℝ) < 2^(122-e) := by positivity
  have y1 : (2:ℝ)^e ≤ Y := by
    refine le_of_mul_le_mul_right ?_ Q
    rw [← zpow_add₀ (by norm_num), z _ 122 (by ring)]; exact e1.le
  have y2 : Y < 2^(e+2) := by
    refine lt_of_mul_lt_mul_right ?_ Q.le
    rw [← zpow_add₀ (by norm_num), z (e + 2 + (122 - e)) 124 (by ring)]; exact e2
  obtain ⟨N, gv, hN⟩ := grid e y1 y2
  obtain ⟨g1, g2⟩ := room e y1 y2
  have r := btw X0 hX g1 g2
  rw [scale, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul] at r
  obtain ⟨a, b⟩ := hN _ _ r.1 r.2
  exact ⟨N, e, snd a b, gv⟩

/-! The grid of the inputs. -/

theorem main_finite {x : W} (h : inMain x) : finite x := by
  unfold finite; rw [F_sign, F_inf]; unfold inMain at h; omega

/-- The size of an input beyond 1/8. -/
theorem main_range {x : W} (h : inMain x) :
    2^146 < (val x).natAbs ∧ -2^149 + 2^125 ≤ val x ∧ val x ≤ 2^277 - 2^253 := by
  obtain ⟨c1, c2, c3⟩ := val_code x
  have a : value AsIf.EFT.Lane.F.n 0x3e000000 < value AsIf.EFT.Lane.F.n (x.toNat % 2^31) :=
    value_strict (by unfold inMain at h; omega)
  rw [show value AsIf.EFT.Lane.F.n 0x3e000000 = 2^146 by decide +kernel] at a
  unfold inMain at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have b : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) ≤ value AsIf.EFT.Lane.F.n 0x7f7fffff := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel] at b
    have := c2 (by omega)
    omega
  · have b : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) ≤ value AsIf.EFT.Lane.F.n 0x3f7fffff := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel] at b
    have := c3 (by omega)
    omega

/-- A word of at least `2^(n+23)` units is a multiple of `2^n` units. -/
theorem dvd_of_size {x : W} (fx : finite x) {n : ℕ} (n1 : n ≤ 253) (h : 2^(n+23) ≤ (val x).natAbs) :
    (2^n : ℤ) ∣ val x := by
  have bx : AsIf.EFT.Fits AsIf.EFT.Lane.F (val x) :=
    ⟨x.toNat % 2^31, by have := fx; unfold finite at this; rwa [F_sign] at this, (val_code x).1.symm⟩
  have d := bx.multiple (i := (n+1)*2^23) (by
    rw [value_fields (by omega), Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel, Nat.add_zero,
      ← pow_add, Nat.add_comm 23]
    exact h)
  rw [spacing, F_n, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel, Int.natCast_pow] at d
  exact d

theorem one_plus (x : W) : 1 + real x = ((2^149 + val x : ℤ) : ℝ)/2^149 := by
  unfold real; rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, add_div, div_self (by positivity)]

theorem grid_of {x : W} (hx : inMain x) {e : ℤ} (lo : (2:ℝ)^e ≤ 1 + real x) (hi : 1 + real x < 2^(e+2)) :
    ∃ N : ℕ, gridValue N e = val x ∧ ∀ a b : ℕ, (a:ℝ) < (1 + real x)*2^(122-e) → (1 + real x)*2^(122-e) ≤ b →
      a < N*2^fineA e + shiftS e ∧ N*2^fineA e + shiftS e ≤ b := by
  have fx := main_finite hx
  obtain ⟨r1, r2, r3⟩ := main_range hx
  have T : (0:ℝ) < 2^149 := by positivity
  rw [one_plus, le_div_iff₀ T] at lo
  rw [one_plus, div_lt_iff₀ T] at hi
  have join (a : ℤ) : (2:ℝ)^a*2^149 = 2^(a+149) := by rw [zpow_add₀ (by norm_num)]; norm_cast
  rw [join] at lo hi
  -- The exponent.
  have e1 : -26 < e := by
    have a : ((2^125 : ℤ) : ℝ) ≤ ((2^149 + val x : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    have b := a.trans_lt hi
    rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast] at b
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp b
    omega
  have e2 : e < 128 := by
    have a : ((2^149 + val x : ℤ) : ℝ) < ((2^277 : ℤ) : ℝ) := Int.cast_lt.mpr (by omega)
    have b := lo.trans_lt a
    rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast] at b
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp b
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) = e + 149 := ⟨(e+149).toNat, by omega⟩
  rw [← hn, zpow_natCast] at lo
  rw [show e + 2 + 149 = ((n+2 : ℕ) : ℤ) by push_cast; omega, zpow_natCast] at hi
  have lo : (2:ℤ)^n ≤ 2^149 + val x := by exact_mod_cast lo
  have hi : 2^149 + val x < (2:ℤ)^(n+2) := by exact_mod_cast hi
  have Rx : real x = ((val x : ℤ) : ℝ)/2^149 := rfl
  by_cases c : e ≤ 24
  · -- The grid of `1 + x`.
    have f : fineA e = 96 := by unfold fineA; rw [ite_eq_left c]
    have S : shiftS e = 0 := by unfold shiftS; rw [ite_eq_left c]
    obtain ⟨p, hp⟩ : ∃ p : ℕ, (p:ℤ) = e + 123 := ⟨(e+123).toNat, by omega⟩
    have d : (2^p : ℤ) ∣ val x := by
      by_cases c0 : e ≤ 0
      · exact Int.dvd_trans (two_dvd (by omega)) (dvd_of_size (n := 123) fx (by norm_num) (by omega))
      · refine dvd_of_size fx (by omega) ?_
        have a : (2:ℤ)^(n-1) + 2^149 ≤ 2^n := by
          have : (2:ℤ)^149 ≤ 2^(n-1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have : (2:ℤ)^n = 2^(n-1)*2 := by rw [← pow_succ]; congr 1; omega
          omega
        have : ((2^(p+23) : ℕ) : ℤ) ≤ 2^(n-1) := by
          push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
        omega
    obtain ⟨N, hN⟩ := Int.dvd_add (two_dvd (show p ≤ 149 by omega)) d
    have P : (0:ℤ) < 2^p := by positivity
    have N0 : 0 ≤ N := by
      by_contra z
      have : 2^p*N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P.le (by omega)
      have : (0:ℤ) < 2^n := by positivity
      omega
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le N0
    have key : (2:ℝ)^p*2^(122-e) = 2^96*2^149 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← pow_add, ← zpow_natCast (2:ℝ) (96+149)]
      congr 1; push_cast; omega
    have value : (1 + real x)*2^(122-e) = ((N*2^fineA e : ℕ) : ℝ) := by
      rw [one_plus, hN, f]
      push_cast
      rw [show (2:ℝ)^p*N/2^149*2^(122-e) = N*(2^p*2^(122-e))/2^149 by ring, key]
      ring
    refine ⟨N, ?_, fun a b ha hb => ?_⟩
    · unfold gridValue
      rw [decide_eq_true c, Bool.cond_true, show (e+123).toNat = p by omega, mul_comm]
      omega
    · rw [value] at ha hb
      rw [S, Nat.add_zero]
      exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  · -- The grid of `x`.
    have f : fineA e = 99 := by unfold fineA; rw [ite_eq_right c]
    have a : (2:ℤ)^(n-1) + 2^149 ≤ 2^n := by
      have : (2:ℤ)^149 ≤ 2^(n-1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2:ℤ)^n = 2^(n-1)*2 := by rw [← pow_succ]; congr 1; omega
      omega
    have d0 : (2^(n-24) : ℤ) ∣ val x := dvd_of_size fx (by omega) (by
      have : ((2^(n-24+23) : ℕ) : ℤ) = 2^(n-1) := by push_cast; congr 1; omega
      omega)
    have big : (2:ℤ)^n ≤ val x := by
      obtain ⟨q, hq⟩ := d0
      have s1 : (2:ℤ)^n = 2^(n-24)*2^24 := by rw [← pow_add]; congr 1; omega
      have s2 : (2:ℤ)^149 < 2^(n-24) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have Q : (0:ℤ) < 2^(n-24) := by positivity
      rw [hq, s1] at lo ⊢
      refine mul_le_mul_of_nonneg_left ?_ Q.le
      by_contra z
      have := mul_le_mul_of_nonneg_left (show q ≤ 2^24 - 1 by omega) Q.le
      linarith
    have d : (2^(n-23) : ℤ) ∣ val x := dvd_of_size fx (by omega) (by
      have : ((2^(n-23+23) : ℕ) : ℤ) = 2^n := by push_cast; congr 1; omega
      omega)
    obtain ⟨N, hN⟩ := d
    have N0 : 0 ≤ N := by
      by_contra z
      have : 2^(n-23)*N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      have : (0:ℤ) < 2^n := by positivity
      omega
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le N0
    have key : (2:ℝ)^(n-23)*2^(122-e) = 2^99*2^149 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← pow_add, ← zpow_natCast (2:ℝ) (99+149)]
      congr 1; push_cast; omega
    have value : (1 + real x)*2^(122-e) = ((N*2^fineA e : ℕ) : ℝ) + 2^(122-e) := by
      rw [add_mul, one_mul, add_comm, f, Rx, hN]
      congr 1
      push_cast
      rw [show (2:ℝ)^(n-23)*N/2^149*2^(122-e) = N*(2^(n-23)*2^(122-e))/2^149 by ring, key]
      ring
    refine ⟨N, ?_, fun a b ha hb => ?_⟩
    · unfold gridValue
      rw [decide_eq_false c, Bool.cond_false, hN, mul_comm (N:ℤ)]; congr 2; omega
    · rw [value] at ha hb
      by_cases c' : e ≤ 122
      · have S : ((shiftS e : ℕ) : ℝ) = 2^(122-e) := by
          unfold shiftS
          rw [ite_eq_right c, ite_eq_left c', Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]; congr 1; omega
        rw [← S] at ha hb
        exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
      · have S : shiftS e = 1 := by unfold shiftS; rw [ite_eq_right c, ite_eq_right c']
        have q0 : (0:ℝ) < 2^(122-e) := by positivity
        have q1 : (2:ℝ)^(122-e) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        rw [S]
        refine ⟨?_, ?_⟩
        · have : (a:ℝ) < ((N*2^fineA e + 1 : ℕ) : ℝ) := by push_cast at ha ⊢; linarith
          exact_mod_cast this
        · have : ((N*2^fineA e : ℕ) : ℝ) < b := by linarith
          exact_mod_cast this

/-! The reach of the walks. -/

/-- `y.hi` has the exponent `e`, `e+1` or `e+2` when `2^e ≤ 1 + x < 2^(e+2)`. -/
theorem exp_class {x : W} (hx : inMain x) {e : ℤ} (lo : (2:ℝ)^e ≤ 1 + real x) (hi : 1 + real x < 2^(e+2)) :
    e ≤ (((AsIf.Log2p1.hiOf x).toNat/2^23 : ℕ) : ℤ) - 127 ∧
      (((AsIf.Log2p1.hiOf x).toNat/2^23 : ℕ) : ℤ) - 127 ≤ e + 2 := by
  obtain ⟨-, -, k1, k2, vh, dist⟩ := pair_value hx
  obtain ⟨r1, r2, r3⟩ := main_range hx
  have T : (0:ℝ) < 2^149 := by positivity
  rw [one_plus, le_div_iff₀ T] at lo
  rw [one_plus, div_lt_iff₀ T] at hi
  have join (a : ℤ) : (2:ℝ)^a*2^149 = 2^(a+149) := by rw [zpow_add₀ (by norm_num)]; norm_cast
  rw [join] at lo hi
  have e1 : -26 < e := by
    have a : ((2^125 : ℤ) : ℝ) ≤ ((2^149 + val x : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    have b := a.trans_lt hi
    rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast] at b
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp b
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) = e + 149 := ⟨(e+149).toNat, by omega⟩
  rw [← hn, zpow_natCast] at lo
  rw [show e + 2 + 149 = ((n+2 : ℕ) : ℤ) by push_cast; omega, zpow_natCast] at hi
  have lo : (2:ℤ)^n ≤ 2^149 + val x := by exact_mod_cast lo
  have hi : 2^149 + val x < (2:ℤ)^(n+2) := by exact_mod_cast hi
  generalize hm : (AsIf.Log2p1.hiOf x).toNat % 2^23 = m at vh
  generalize (AsIf.Log2p1.hiOf x).toNat/2^23 = k at *
  have m23 : m < 2^23 := by
    have := Nat.mod_lt (AsIf.Log2p1.hiOf x).toNat (show 0 < 2^23 by norm_num)
    omega
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = 2^(k-2) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have v1 : (2:ℤ)^(k-1) = 2*P := by rw [hP, ← pow_succ']; congr 1; omega
  rw [v1] at vh
  rw [← hP] at dist
  have hm1 : ((2^23 + m : ℕ) : ℤ)*(2*P) ≤ (2^24 - 1)*(2*P) :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by omega)
  have hm2 : (2^23)*(2*P) ≤ ((2^23 + m : ℕ) : ℤ)*(2*P) :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by omega)
  have d := abs_le.mp dist
  constructor
  · by_contra z
    have : (2:ℤ)^(k+23) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2:ℤ)^(k+23) = 2^25*P := by rw [hP, ← pow_add]; congr 1; omega
    omega
  · by_contra z
    have : (2:ℤ)^(n+2) ≤ 2^(k+21) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2:ℤ)^(k+21) = 2^23*P := by rw [hP, ← pow_add]; congr 1; omega
    omega

theorem gaps_le : ∀ i < 9, AsIf.Log2.gaps.getD i 0 ≤ 9*2^119 := by decide

theorem cls_lt (E : ℤ) : cls E < 9 := by unfold cls; split_ifs <;> omega

theorem gap_le {E e : ℤ} (h1 : e ≤ E) (h2 : E ≤ e + 2) : AsIf.Log2.gaps.getD (cls E) 0 ≤ gapMax e := by
  unfold gapMax
  obtain rfl | rfl | rfl : E = e ∨ E = e + 1 ∨ E = e + 2 := by omega
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem log2_high : log 2 ≤ 6932/10000 := by
  have := (abs_le.mp ln2_near).2
  have : (ln2 : ℝ)/2^100 + 1/2^99 ≤ 6932/10000 := by unfold ln2; norm_num
  linarith

/-- The reach `q + 401` of a walk, in units of `2^-60`, from the error `M` in units of `2^-448` of `log2`. -/
theorem room_of {M A q : ℕ} (hA : M + 2^368 ≤ A*2^288) (hq : q = A*6932/(10000*2^100)) :
    ((M:ℝ) + 2^368)/2^448*log 2 + 400/2^60 ≤ ((q + 401 : ℕ) : ℝ)/2^60 := by
  have lt : A*6932 < 10000*2^100*(q+1) := by omega
  have hAr : (M:ℝ) + 2^368 ≤ (A:ℝ)*2^288 := by exact_mod_cast hA
  have ltr : (A:ℝ)*6932 ≤ 10000*2^100*((q:ℝ)+1) := by exact_mod_cast lt.le
  have l := log2_high
  have l0 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have s1 : ((M:ℝ) + 2^368)/2^448*log 2 ≤ (A:ℝ)*2^288/2^448*(6932/10000) :=
    mul_le_mul (by gcongr) l l0 (by positivity)
  have s2 : (A:ℝ)*2^288/2^448*(6932/10000) ≤ ((q:ℝ)+1)/2^60 := by
    calc (A:ℝ)*2^288/2^448*(6932/10000) = (A*6932)/(10000*2^160) := by ring
      _ ≤ (10000*2^100*((q:ℝ)+1))/(10000*2^160) := by gcongr
      _ = ((q:ℝ)+1)/2^60 := by ring
  push_cast
  have e : ((q:ℝ) + 401)/2^60 = ((q:ℝ)+1)/2^60 + 400/2^60 := by ring
  rw [e]
  linarith

/-- The walks reach as far as the error of the arithmetic and of the polynomial, in natural logarithms. -/
theorem grain_room {E e : ℤ} (h1 : e ≤ E) (h2 : E ≤ e + 2) :
    grain e ≤ 2^23 ∧ ((AsIf.Log2p1.margin (cls E) : ℝ) + 2^368)/2^448*log 2 + 400/2^60 ≤ grain e/2^60 := by
  have g1 := gap_le h1 h2
  have g2 : gapMax e ≤ 9*2^119 := by
    unfold gapMax
    exact max_le (max_le (gaps_le _ (cls_lt _)) (gaps_le _ (cls_lt _))) (gaps_le _ (cls_lt _))
  unfold AsIf.Log2p1.margin grain
  have q0 : (gapMax e + 3*2^109 + 2^110 + 3*2^115 + 2^82)*6932/(10000*2^100) ≤
      (9*2^119 + 3*2^109 + 2^110 + 3*2^115 + 2^82)*6932/(10000*2^100) := by
    apply Nat.div_le_div_right; gcongr
  have q1 : (9*2^119 + 3*2^109 + 2^110 + 3*2^115 + 2^82)*6932/(10000*2^100) = 3340846 := by norm_num
  rw [q1] at q0
  refine ⟨(Nat.add_le_add_right q0 401).trans (by norm_num), room_of ?_ rfl⟩
  omega

end AsIfReal.Log2p1
