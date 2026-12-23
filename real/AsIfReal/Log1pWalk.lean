import AsIfReal.Asinh
import AsIfReal.Log1pLow
import AsIfReal.InvsoftplusWalk
import AsIf.MathCore.Coshm1Low
import AsIf.MathCore.Log1pWalks1
import AsIf.MathCore.Log1pWalks2

/-! The walks of `log1pf` beyond 1/8: an input with `log(1 + x)` close to a midpoint of two results is in the lists. -/

namespace AsIfReal.Log1p
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Cross Real AsIfReal.Log
open AsIf.Log1p (reachOf fineA shiftS gridValue ups downs)
open AsIf.Log2p1 (clearAt clearAt_sound inMain two_dvd)
open AsIfReal.Asin (cut_mono cut_pos)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- **An entry for every close midpoint.** `Y` is the argument `1 + x`, and `t` the midpoint `(2^24 + 2*t + 1)*2^h*s` of the walk. -/
theorem cross {P : ℕ → Power} {h : ℕ} {u : Walk} (ok : Fits P h u) (cl : clearAt reachOf fineA shiftS u = true) {s : ℝ}
    (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) (few : u.blocks ≤ 256) {t : ℕ} (ht : t < u.blocks*2^15) {Y ε : ℝ} (Y0 : 0 < Y)
    (near : |log Y - (2^24 + 2*t + 1)*2^h*s| ≤ ε) (ε1 : ε ≤ 1996/2^49)
    (hε : ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → ε ≤ (15*e.natAbs + 76)/2^49) {V : ℤ}
    (grid : ∀ e : ℤ, (2:ℝ)^e ≤ Y → Y < 2^(e+2) → ∃ N : ℕ, e.natAbs ≤ 130 ∧ gridValue N e = V ∧ ∀ a b : ℕ, (a:ℝ) < Y*2^(122-e) → Y*2^(122-e) ≤ b →
      a < N*2^fineA e + shiftS e ∧ N*2^fineA e + shiftS e ≤ b) :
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
  have r := btw X0 hX (g := 2^23) (le_refl _) (by rw [cast_two]; norm_num at *; linarith)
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
    rw [← zpow_add₀ (by norm_num), z (e+2+(122-e)) 124 (by push_cast; ring)]; exact e2
  obtain ⟨N, e130, gv, hN⟩ := grid e y1 y2
  have r := btw X0 hX (g := reachOf e) (by
      unfold reachOf; omega) (by
    have := hε e y1 y2
    refine (add_le_add_left this _).trans ?_
    unfold reachOf
    push_cast
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) ≤ e.natAbs := Nat.cast_nonneg _
    norm_num; linarith)
  rw [scale, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul] at r
  obtain ⟨a, b⟩ := hN _ _ r.1 r.2
  exact ⟨N, e, snd a b, gv⟩

/-! ### The grid of the inputs -/

theorem main_finite {x : W} (h : inMain x) : finite x := by unfold finite; rw [F_sign, F_inf]; unfold inMain at h; omega

/-- The size of an input beyond 1/8. -/
theorem main_range {x : W} (h : inMain x) : 2^146 < (val x).natAbs ∧ -2^149 + 2^125 ≤ val x ∧ val x < 2^277 := by
  obtain ⟨c1, c2, c3⟩ := val_code x
  have a : value F.n 0x3e000000 < value F.n (x.toNat % 2^31) := value_strict (by unfold inMain at h; omega)
  rw [show value F.n 0x3e000000 = 2^146 by decide +kernel] at a
  unfold inMain at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have b : value F.n (x.toNat % 2^31) ≤ value F.n 0x7f7fffff := value_le.mpr (by omega)
    rw [show value F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel] at b
    have := c2 (by omega)
    omega
  · have b : value F.n (x.toNat % 2^31) ≤ value F.n 0x3f7fffff := value_le.mpr (by omega)
    rw [show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel] at b
    have := c3 (by omega)
    omega

/-- A word of at least `2^(n+23)` units is a multiple of `2^n` units. -/
theorem dvd_of_size {x : W} (fx : finite x) {n : ℕ} (n1 : n ≤ 253) (h : 2^(n+23) ≤ (val x).natAbs) : (2^n : ℤ) ∣ val x := by
  have bx : AsIf.EFT.Fits F (val x) := ⟨x.toNat % 2^31, by have := fx; unfold finite at this; rwa [F_sign] at this, (val_code x).1.symm⟩
  have d := bx.multiple (i := (n+1)*2^23) (by
    rw [value_fields (by omega), Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel, Nat.add_zero, ← pow_add, Nat.add_comm 23]
    exact h)
  rw [spacing, F_n, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel, Int.natCast_pow] at d
  exact d

theorem one_plus (x : W) : 1 + real x = ((2^149 + val x : ℤ) : ℝ)/2^149 := by
  unfold real; rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, add_div, div_self (by positivity)]

theorem grid_of {x : W} (hx : inMain x) {e : ℤ} (lo : (2:ℝ)^e ≤ 1 + real x) (hi : 1 + real x < 2^(e+2)) :
    ∃ N : ℕ, e.natAbs ≤ 130 ∧ gridValue N e = val x ∧ ∀ a b : ℕ, (a:ℝ) < (1 + real x)*2^(122-e) → (1 + real x)*2^(122-e) ≤ b →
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
  have e2 : e < 129 := by
    have a : ((2^149 + val x : ℤ) : ℝ) < ((2^278 : ℤ) : ℝ) := Int.cast_lt.mpr (by omega)
    have b := lo.trans_lt a
    rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast] at b
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp b
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) = e + 149 := ⟨(e+149).toNat, by omega⟩
  rw [← hn, zpow_natCast] at lo
  rw [show e + 2 + 149 = ((n+2 : ℕ) : ℤ) by push_cast; omega, zpow_natCast] at hi
  have lo : (2:ℤ)^n ≤ 2^149 + val x := by exact_mod_cast lo
  have hi : 2^149 + val x < (2:ℤ)^(n+2) := by exact_mod_cast hi
  by_cases c : e ≤ 24
  · -- The grid of `1 + x` itself.
    obtain ⟨p, hp⟩ : ∃ p, p = (fineA e + 27 + e).toNat := ⟨_, rfl⟩
    have key : (2^p : ℤ) ∣ val x ∧ p ≤ 149 ∧ (p:ℤ) = fineA e + 27 + e := by
      by_cases c0 : e ≤ 0
      · by_cases c3 : e = 0 ∨ e = -1 ∨ e = -2
        · have : p = 123 := by rcases c3 with h | h | h <;> subst h <;> exact hp
          subst this
          exact ⟨dvd_of_size fx (by norm_num) (by omega), by norm_num, by rcases c3 with h | h | h <;> subst h <;> rfl⟩
        · have f : fineA e = 99 := by unfold fineA; split_ifs <;> omega
          rw [f] at hp ⊢
          refine ⟨dvd_of_size fx (by omega) ?_, by omega, by omega⟩
          have : (2:ℤ)^(n+2) ≤ 2^148 := pow_le_pow_right₀ (by norm_num) (by omega)
          have : 2^(p+23) ≤ 2^148 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      · have f : fineA e = 98 := by unfold fineA; split_ifs <;> omega
        rw [f] at hp ⊢
        refine ⟨dvd_of_size fx (by omega) ?_, by omega, by omega⟩
        have a : (2:ℤ)^(n-1) + 2^149 ≤ 2^n := by
          have : (2:ℤ)^149 ≤ 2^(n-1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have : (2:ℤ)^n = 2^(n-1)*2 := by rw [← pow_succ]; congr 1; omega
          omega
        have : ((2^(p+23) : ℕ) : ℤ) = 2^(n-1) := by push_cast; congr 1; omega
        omega
    obtain ⟨d, p1, p2⟩ := key
    obtain ⟨N, hN⟩ := Int.dvd_add (two_dvd p1) d
    have P : (0:ℤ) < 2^p := by positivity
    have N0 : 0 ≤ N := by
      by_contra z
      have : 2^p*N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P.le (by omega)
      have : (0:ℤ) < 2^n := by positivity
      omega
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le N0
    have val : (1 + real x)*2^(122-e) = ((N*2^fineA e : ℕ) : ℝ) := by
      rw [one_plus, hN]
      push_cast
      rw [← zpow_natCast, ← zpow_natCast (2:ℝ) (fineA e), ← zpow_natCast (2:ℝ) 149, mul_comm ((2:ℝ)^(p:ℤ)), mul_div_assoc, mul_assoc,
        ← zpow_sub₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 2; push_cast; omega
    have S : shiftS e = 0 := by unfold shiftS; rw [ite_eq_left c]
    refine ⟨N, by omega, ?_, fun a b ha hb => ?_⟩
    · unfold gridValue
      rw [decide_eq_true c, Bool.cond_true, ← hp, mul_comm (N:ℤ), ← hN]; ring
    · rw [val] at ha hb
      rw [S, Nat.add_zero]
      exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  · -- The grid of `x`.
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
    have n277 : n < 277 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp (big.trans_lt r3)
    have d : (2^(n-23) : ℤ) ∣ val x := dvd_of_size fx (by omega) (by
      rw [show n-23+23 = n by omega]
      have : ((2^n : ℕ) : ℤ) = 2^n := by push_cast; rfl
      omega)
    obtain ⟨N, hN⟩ := d
    have N0 : 0 ≤ N := by
      by_contra z
      have : 2^(n-23)*N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      have : (0:ℤ) < 2^n := by positivity
      omega
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le N0
    have f : fineA e = 99 := by unfold fineA; split_ifs <;> omega
    have val : (1 + real x)*2^(122-e) = ((N*2^fineA e : ℕ) : ℝ) + 2^(122-e) := by
      rw [add_mul, one_mul, add_comm, f]
      congr 1
      unfold real
      rw [hN]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      rw [← zpow_natCast, ← zpow_natCast (2:ℝ) 99, ← zpow_natCast (2:ℝ) 149, mul_comm ((2:ℝ)^((n-23 : ℕ) : ℤ)), mul_div_assoc, mul_assoc,
        ← zpow_sub₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 2; push_cast; omega
    refine ⟨N, by omega, ?_, fun a b ha hb => ?_⟩
    · unfold gridValue
      rw [decide_eq_false c, Bool.cond_false, hN, mul_comm (N:ℤ)]; congr 2; omega
    · rw [val] at ha hb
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

end AsIfReal.Log1p
