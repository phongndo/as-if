import AsIfReal.Exp
import AsIfReal.LambertWFun
import AsIf.MathCore.LambertWPoints

/-!
What the kernel checks of `AsIf.MathCore.LambertWGrid` and `LambertWPoints` say about the real
function `w * e^w` at the rounding midpoints.
-/

namespace AsIfReal.LambertW
open AsIf AsIf.Lam AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIf.Exp (LN taylor)
open AsIf.Exp2 (entry)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000
set_option linter.constructorNameAsVariable false

/-- The words from `2^K` on are multiples of `2^(K-23)`. -/
theorem multiple {x : W} (fx : finite x) {K : ℤ} (h : (2:ℝ)^K ≤ |real x|) :
    ∃ z : ℤ, real x = z*(2:ℝ)^(K-23) := by
  obtain ⟨c, -, e⟩ := fits fx
  obtain ⟨m, s, hm, e⟩ : ∃ m s, m < 2^24 ∧ (val x).natAbs = m*2^s := by
    refine ⟨_, _, ?_, e.symm⟩
    have := Nat.mod_lt c (show 0 < F.n by decide)
    rw [F_n] at *
    split <;> omega
  have T : (0:ℝ) < 2^149 := by positivity
  have ax : |real x| = m*2^s/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, e]; push_cast; rfl
  have b : K + 126 ≤ s := by
    have : K + 149 < s + 24 := by
      apply (zpow_lt_zpow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      rw [ax, le_div_iff₀ T] at h
      have m0 : (m:ℝ) < 2^24 := by exact_mod_cast hm
      have : (m:ℝ)*2^s < 2^24*2^s := by gcongr
      rw [show (2:ℝ)^(149:ℤ) = 2^149 by norm_cast, show (2:ℝ)^(24:ℤ) = 2^24 by norm_cast, zpow_natCast]
      linarith
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (s:ℤ) = n + (K + 126) := ⟨(s - (K+126)).toNat, by omega⟩
  have key : (2:ℝ)^s/2^149 = 2^n*2^(K-23) := by
    rw [← zpow_natCast, hn, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  rcases abs_choice (real x) with a | a
  · refine ⟨m*2^n, ?_⟩
    rw [← a, ax, mul_div_assoc, key]; push_cast; ring
  · refine ⟨-(m*2^n), ?_⟩
    rw [show real x = -|real x| by rw [a]; ring, ax, mul_div_assoc, key]; push_cast; ring

/-- The number `m * e^m` in the units of cell `c`. -/
theorem back_split (c : ℤ) (m : ℝ) : back m = (2:ℝ)^(c/32)*(m*fraction c m) := by
  unfold back; rw [exp_split c m]; ring

theorem fraction_pos {c : ℤ} {m : ℝ} : 0 < fraction c m := by unfold fraction; positivity

set_option maxHeartbeats 800000 in
/-- **From a sweep.** The midpoint `Z/2^80` and its polynomial. -/
theorem of_sweep {Z c : ℤ} {q rel : ℕ} {T : ℝ} (small : |(Z:ℝ)/2^80| ≤ 128) (c1 : 2*c*LN ≤ Z)
    (c2 : Z < 2*(c+1)*LN) (low : 64*2^q ≤ 63*(entry (2*(c%32).toNat+1)*Z.natAbs))
    (sep : ∀ z : ℤ, entry (2*(c%32).toNat+1)*(rel*(Z.natAbs*2^398)) ≤
      ((entry (2*(c%32).toNat+1) : ℤ)*(Z*Poly.eval taylor (Z - (2*c+1)*LN)) - z*2^(q+425)).natAbs)
    (hT : 1.0112*T ≤ rel/4 - 0.813) (T0 : 0 ≤ T) (T1 : T ≤ 2^20) {x : W} (fx : finite x) :
    T*|back (Z/2^80)| ≤ 2^48*|real x - back (Z/2^80)| := by
  obtain ⟨L1, L2, L3⟩ := LN_near
  have l := ln2_bounds
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Z:ℝ)/2^80 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = m - (2*c+1)*(log 2/64) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = Z - (2*c+1)*LN := ⟨_, rfl⟩
  have P80 : (0:ℝ) < 2^80 := by positivity
  have yr : (Y:ℝ)/2^80 = m - (2*c+1)*((LN:ℝ)/2^80) := by
    rw [hY, hm]; push_cast; field_simp
  -- The distance from the centre.
  have cell : |(Y:ℝ)/2^80| ≤ (LN:ℝ)/2^80 := by
    rw [abs_div, abs_of_pos P80, div_le_div_iff_of_pos_right P80, abs_le]
    have a1 : -(LN:ℤ) ≤ Y := by rw [hY]; linarith
    have a2 : Y ≤ (LN:ℤ) := by rw [hY]; linarith
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  have ysmall : |(Y:ℝ)/2^80| ≤ 0.010832 := by
    have : (0.6932:ℝ)/64 + 1/2^80 ≤ 0.010832 := by norm_num
    linarith [l.2]
  have ctr := centre (X := m) (T := m) (a := 0) (c := c) (by rw [hm]; exact small) (by simp) (by norm_num) L1 L2
    (by rw [← yr]; exact ysmall.trans (by norm_num))
  rw [← yr, ← hd] at ctr
  have ctr : |(Y:ℝ)/2^80 - d| ≤ 1/2^66 := ctr.trans (by norm_num)
  have inside : Inside d := by
    unfold Inside
    have t := abs_sub ((Y:ℝ)/2^80) ((Y:ℝ)/2^80 - d)
    rw [sub_sub_cancel] at t
    have n : (1:ℝ)/2^80 + 1/2^66 ≤ 1/2^29 := by norm_num
    linarith
  -- The polynomial.
  have t1 := taylor_near (Y := Y) rfl ysmall
  have t2 := exp_close inside ctr (by norm_num)
  have near : |(Poly.eval taylor Y : ℝ)/2^448 - exp d| ≤ 0.739/2^48 := join_near t1 t2 (by norm_num)
  rw [hd] at inside near
  have F := fraction_near inside (by norm_num) near
  obtain ⟨E1, E2, E3⟩ := lead_near c
  have R := fraction_range inside
  have rng := exp_inside inside
  have fe : fraction c m = (2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64)*exp (m - (2*c+1)*(log 2/64)) := rfl
  obtain ⟨E, hE⟩ : ∃ E, E = (entry (2*(c%32).toNat+1) : ℝ)/2^100 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = (Poly.eval taylor Y : ℝ)/2^448 := ⟨_, rfl⟩
  rw [← hE, ← hV] at F
  rw [← hE] at E1 E2 E3
  have E1 := abs_le.mp E1
  have fup : fraction c m ≤ 1.0112*E := by
    rw [fe]
    generalize (2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64) = A at *
    calc A*exp (m - (2*c+1)*(log 2/64)) ≤ (E + 1/2^100)*1.0111 := by
          gcongr
          · linarith [E1.1, E1.2]
          · exact rng.2
      _ ≤ _ := by norm_num; linarith
  have fdn : 0.9889*E ≤ fraction c m := by
    rw [fe]
    generalize (2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64) = A at *
    have e0 : (0:ℝ) ≤ E - 1/2^100 := by
      have : (1:ℝ)/2^100 ≤ 1 := by norm_num
      linarith
    calc 0.9889*E ≤ (E - 1/2^100)*0.989 := by norm_num; linarith
      _ ≤ _ := by
        have a1 : E - 1/2^100 ≤ A := by linarith [E1.1, E1.2]
        exact mul_le_mul a1 rng.1 (by norm_num) (by linarith)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2^(c/32) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have bs := back_split c m
  rw [← hp] at bs
  have f0 : 0 < fraction c m := fraction_pos
  have m0 := abs_nonneg m
  have absX : |back m| = p*(|m| * fraction c m) := by
    rw [bs, abs_mul, abs_mul, abs_of_pos p0, abs_of_pos f0]
  -- The least size, in reals.
  have zn : |m| = (Z.natAbs:ℝ)/2^80 := by
    rw [hm, abs_div, abs_of_pos P80, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have low : (2:ℝ)^((q:ℤ)-180) ≤ 63/64*(E*|m|) := by
    have h : (64:ℝ)*2^q ≤ 63*(entry (2*(c%32).toNat+1)*Z.natAbs) := by exact_mod_cast low
    rw [zpow_sub₀ (by norm_num), zpow_natCast, div_le_iff₀ (by positivity), hE, zn]
    rw [show (63:ℝ)/64*((entry (2*(c%32).toNat+1) : ℝ)/2^100*((Z.natAbs:ℝ)/2^80))*2^(180:ℤ) =
      63*(entry (2*(c%32).toNat+1)*Z.natAbs)/64 by
        rw [show (2:ℝ)^(180:ℤ) = 2^100*2^80 by norm_cast]; field_simp]
    linarith
  rw [← hm]
  by_cases big : p*(2:ℝ)^((q:ℤ)-180) ≤ |real x|
  · -- The input is a multiple of the spacing.
    have pw : p*(2:ℝ)^((q:ℤ)-180) = (2:ℝ)^(c/32 + (q-180)) := by rw [hp, zpow_add₀ (by norm_num)]
    rw [pw] at big
    obtain ⟨z, hz⟩ := multiple fx big
    have hz : real x = p*(z*(2:ℝ)^((q:ℤ)-203)) := by
      rw [hz, show c/32 + ((q:ℤ)-180) - 23 = c/32 + (q-203) by ring, zpow_add₀ (by norm_num), hp]; ring
    have s := sep z
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2^398 := ⟨_, rfl⟩
    rw [← hK] at s
    have Kr : (K:ℝ) = 2^398 := by rw [hK, Nat.cast_pow, Nat.cast_ofNat]
    have s : (entry (2*(c%32).toNat+1) : ℝ)*(rel*(Z.natAbs*2^398)) ≤
        |(entry (2*(c%32).toNat+1) : ℝ)*(Z*(Poly.eval taylor Y : ℝ)) - z*2^(q+425)| := by
      have cast := (Nat.cast_natAbs (α := ℝ) ((entry (2*(c%32).toNat+1) : ℤ)*(Z*Poly.eval taylor (Z - (2*c+1)*LN)) -
        z*2^(q+425)))
      have d : (((entry (2*(c%32).toNat+1)*(rel*(Z.natAbs*K)) : ℕ)) : ℝ) ≤ _ := Nat.cast_le.mpr s
      rw [cast, ← hY] at d
      push_cast at d
      rw [Kr] at d
      exact d
    have s : E*(rel/4)/2^48*|m| ≤ |E*(m*V) - z*(2:ℝ)^((q:ℤ)-203)| := by
      have U : (0:ℝ) < 2^628 := by positivity
      have e1 : (entry (2*(c%32).toNat+1) : ℝ)*(Z*(Poly.eval taylor Y : ℝ)) - z*2^(q+425) =
          (E*(m*V) - z*(2:ℝ)^((q:ℤ)-203))*2^628 := by
        rw [hE, hm, hV, zpow_sub₀ (by norm_num), zpow_natCast,
          show (2:ℝ)^628 = 2^100*2^80*2^448 by rw [← pow_add, ← pow_add], pow_add]
        have : (2:ℝ)^100*2^80*2^448 = 2^425*2^(203:ℤ) := by
          rw [show (2:ℝ)^(203:ℤ) = 2^203 by norm_cast, ← pow_add, ← pow_add, ← pow_add]
        rw [sub_mul]
        congr 1
        · field_simp
        · rw [this]; field_simp
      have e2 : (entry (2*(c%32).toNat+1) : ℝ)*(rel*(Z.natAbs*2^398)) = E*(rel/4)/2^48*|m| * 2^628 := by
        rw [hE, zn, show (2:ℝ)^628 = 2^100*2^80*(2^50*2^398) by rw [← pow_add, ← pow_add, ← pow_add]]
        field_simp; norm_num
      rw [e1, e2, abs_mul, abs_of_pos U] at s
      exact le_of_mul_le_mul_right s U
    -- The polynomial replaced by the function.
    have g : |E*(m*V) - m*fraction c m| ≤ E*(0.813/2^48)*|m| := by
      rw [show E*(m*V) - m*fraction c m = -(fraction c m - E*V)*m by ring, abs_mul, abs_neg]
      have : (1.1:ℝ)*(0.739/2^48) ≤ 0.813/2^48 := by norm_num
      calc _ ≤ E*(1.1*(0.739/2^48))*|m| := by gcongr
        _ ≤ _ := by gcongr
    have t := abs_sub_abs_le_abs_sub (E*(m*V) - z*(2:ℝ)^((q:ℤ)-203)) (E*(m*V) - m*fraction c m)
    rw [show E*(m*V) - z*(2:ℝ)^((q:ℤ)-203) - (E*(m*V) - m*fraction c m) =
      -(z*(2:ℝ)^((q:ℤ)-203) - m*fraction c m) by ring, abs_neg] at t
    have dist : |real x - back m| = p*|z*(2:ℝ)^((q:ℤ)-203) - m*fraction c m| := by
      rw [hz, bs, ← mul_sub, abs_mul, abs_of_pos p0]
    rw [dist, absX]
    generalize |z*(2:ℝ)^((q:ℤ)-203) - m*fraction c m| = G at *
    have k : E*|m| * (rel/4 - 0.813) ≤ 2^48*G := by
      have e : E*(rel/4)/2^48*|m| - E*(0.813/2^48)*|m| = E*|m| * (rel/4 - 0.813)/2^48 := by ring
      have : E*|m| * (rel/4 - 0.813)/2^48 ≤ G := by rw [← e]; linarith
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    calc T*(p*(|m| * fraction c m)) ≤ T*(p*(|m| * (1.0112*E))) := by gcongr
      _ = p*(E*|m| * (1.0112*T)) := by ring
      _ ≤ p*(E*|m| * (rel/4 - 0.813)) := by gcongr
      _ ≤ p*(2^48*G) := by gcongr
      _ = _ := by ring
  · push Not at big
    have t := abs_sub_abs_le_abs_sub (back m) (real x)
    rw [abs_sub_comm] at t
    have a : p*(2:ℝ)^((q:ℤ)-180) ≤ 0.996*|back m| := by
      rw [absX]
      calc p*(2:ℝ)^((q:ℤ)-180) ≤ p*(63/64*(E*|m|)) := by gcongr
        _ = p*|m| * (63/64*E) := by ring
        _ ≤ p*|m| * (0.996*fraction c m) := by
            have : 63/64*E ≤ 0.996*fraction c m := by linarith [fdn, E2, E3]
            gcongr
        _ = _ := by ring
    have : 0.004*|back m| ≤ |real x - back m| := by linarith
    have B0 := abs_nonneg (back m)
    calc T*|back m| ≤ 2^20*|back m| := by gcongr
      _ ≤ 2^48*(0.004*|back m|) := by norm_num; linarith
      _ ≤ _ := by gcongr

/-! The points. -/

theorem units_split {k : ℤ} {n : ℕ} (h : 0 ≤ (n:ℤ) - k) : ((Exp.units ((n:ℤ) - k).toNat : ℤ) : ℝ) =
    3628800*2^n/(2:ℝ)^k := by
  rw [units_real, mul_div_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg h, zpow_sub₀ (by norm_num), zpow_natCast]

/-- The polynomial of a point, in the units of its cell. -/
theorem image_near {Z c : ℤ} (small : |(Z:ℝ)/2^80| ≤ 128)
    (cell : Exp.inCell (Exp.offset (2^80) 60 Z c) = true) :
    |(image Z c : ℝ)/(3628800*2^1780) - (Z:ℝ)/2^80*fraction c (Z/2^80)| ≤ 1/2^86*|(Z:ℝ)/2^80| := by
  have scale : |(Z:ℝ)/2^80 - Z*((2^80*2^(60-60) : ℕ) : ℝ)/2^160| ≤ 1/2^90 := by
    have : (Z:ℝ)/2^80 - Z*((2^80*2^(60-60) : ℕ) : ℝ)/2^160 = 0 := by
      rw [show (2:ℝ)^160 = 2^80*2^80 by rw [← pow_add]]
      push_cast
      norm_num
      field_simp
      ring
    rw [this, abs_zero]; positivity
  obtain ⟨-, -, h⟩ := point_near small scale cell
  have e : (image Z c : ℝ)/(3628800*2^1780) - (Z:ℝ)/2^80*fraction c (Z/2^80) =
      ((Exp.precise (2^80) 60 Z c : ℝ)/(3628800*2^1700) - fraction c (Z/2^80))*((Z:ℝ)/2^80) := by
    unfold image
    rw [pow_split (a := 80) (b := 1700) (c := 1780) rfl]
    push_cast
    generalize (Exp.precise (2^80) 60 Z c : ℝ) = P
    generalize (2:ℝ)^1700 = Q
    field_simp
  rw [e, abs_mul]
  gcongr

/-- A comparison of the polynomial with an input. -/
theorem image_side {Z c : ℤ} {x : W} (small : |(Z:ℝ)/2^80| ≤ 128)
    (cell : Exp.inCell (Exp.offset (2^80) 60 Z c) = true) (hK : 0 ≤ 1631 - c/32) :
    (image Z c + Z.natAbs*Exp.units 1615 < val x*Exp.units (1631 - c/32).toNat → back (Z/2^80) < real x) ∧
    (val x*Exp.units (1631 - c/32).toNat + Z.natAbs*Exp.units 1615 < image Z c → real x < back (Z/2^80)) := by
  have near := image_near small cell
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2^1780 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  rw [← hQ] at near
  have near := abs_le.mp near
  have U : (0:ℝ) < 3628800*Q := by positivity
  have p0 : (0:ℝ) < 2^(c/32) := by positivity
  have bs := back_split c (Z/2^80)
  have P80 : (0:ℝ) < 2^80 := by positivity
  have v : (val x:ℝ)*((Exp.units (1631 - c/32).toNat : ℤ) : ℝ) = real x/(2:ℝ)^(c/32)*(3628800*Q) := by
    rw [hQ, show (1631:ℤ) = ((1631:ℕ):ℤ) from rfl, units_split hK]
    unfold real
    rw [pow_split (a := 149) (b := 1631) (c := 1780) rfl]
    generalize (2:ℝ)^1631 = R
    field_simp
  have e : ((Z.natAbs:ℤ):ℝ)*((Exp.units 1615 : ℤ) : ℝ) = 1/2^85*|(Z:ℝ)/2^80| * (3628800*Q) := by
    rw [hQ, units_real, abs_div, abs_of_pos P80, ← Int.cast_abs, Int.abs_eq_natAbs,
      show (2:ℝ)^1780 = 2^85*2^80*2^1615 by rw [← pow_add, ← pow_add]]
    generalize (2:ℝ)^1615 = R
    field_simp
  have im : (image Z c : ℝ) = (image Z c : ℝ)/(3628800*Q)*(3628800*Q) := by field_simp
  clear hQ
  have m0 := abs_nonneg ((Z:ℝ)/2^80)
  have n : (1:ℝ)/2^86 ≤ 1/2^85 := by norm_num
  have n := mul_le_mul_of_nonneg_right n m0
  constructor
  · intro h
    have h : (image Z c : ℝ) + ((Z.natAbs:ℤ):ℝ)*((Exp.units 1615 : ℤ) : ℝ) <
        (val x:ℝ)*((Exp.units (1631 - c/32).toNat : ℤ) : ℝ) := by exact_mod_cast h
    rw [v, e, im, ← add_mul] at h
    have h := lt_of_mul_lt_mul_right h U.le
    rw [lt_div_iff₀ p0] at h
    rw [bs, mul_comm]
    refine lt_of_le_of_lt ?_ h
    gcongr
    linarith [near.1]
  · intro h
    have h : (val x:ℝ)*((Exp.units (1631 - c/32).toNat : ℤ) : ℝ) + ((Z.natAbs:ℤ):ℝ)*((Exp.units 1615 : ℤ) : ℝ) <
        (image Z c : ℝ) := by exact_mod_cast h
    rw [v, e, im, ← add_mul] at h
    have h := lt_of_mul_lt_mul_right h U.le
    have h : real x/(2:ℝ)^(c/32) < (Z:ℝ)/2^80*fraction c (Z/2^80) := by linarith [near.2]
    rw [div_lt_iff₀ p0] at h
    rw [bs, mul_comm]
    exact h

/-- Two words so close to each other are the same. -/
theorem same_word {x y : W} (fx : finite x) (fy : finite y) (ne : real y ≠ 0)
    (h : |real x - real y| ≤ 1/2^27*|real y|) : x = y := by
  have y0 : 0 < |real y| := abs_pos.mpr ne
  obtain ⟨K, k1, k2⟩ := exists_mem_Ico_zpow (show 0 < 0.99*|real y| by positivity) (show (1:ℝ) < 2 by norm_num)
  rw [zpow_add₀ (by norm_num)] at k2
  have t := abs_sub_abs_le_abs_sub (real y) (real x)
  rw [abs_sub_comm] at t
  have n : (1:ℝ)/2^27*|real y| ≤ 0.01*|real y| := by gcongr; norm_num
  obtain ⟨a, ha⟩ := multiple fx (K := K) (by linarith)
  obtain ⟨b, hb⟩ := multiple fy (K := K) (by linarith)
  have G : (0:ℝ) < 2^(K-23) := by positivity
  have same : a = b := by
    by_contra c
    have one : (1:ℝ) ≤ |((a-b : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr c)
    have d : |real x - real y| = |((a-b : ℤ) : ℝ)| * (2:ℝ)^(K-23) := by
      rw [ha, hb, ← sub_mul, abs_mul, abs_of_pos G]; push_cast; rfl
    have : (2:ℝ)^(K-23) ≤ |real x - real y| := by
      rw [d]; exact le_mul_of_one_le_left G.le one
    rw [zpow_sub₀ (by norm_num), show (2:ℝ)^(23:ℤ) = 2^23 by norm_cast, div_le_iff₀ (by positivity)] at this
    norm_num at *
    linarith
  have r : real x = real y := by rw [ha, hb, same]
  have T : (2:ℝ)^149 ≠ 0 := by positivity
  have v : val x = val y := by
    unfold real at r
    rw [div_left_inj₀ T] at r
    exact_mod_cast r
  exact word_eq fx fy v (by intro z; apply ne; unfold real; rw [← v, z]; simp)

/-- What has been settled about a midpoint `m`: an input is far from `m * e^m`, or it belongs to the
table, or the computed value lies on the right side of `m`. -/
def Settled (E : List W) (T m : ℝ) : Prop := ∀ x : W, finite x → T*|back m| ≤ 2^48*|real x - back m| ∨ x ∈ E ∨
  (back m < real x ∧ m < real (final x).hi + real (final x).lo) ∨
  (real x < back m ∧ real (final x).hi + real (final x).lo < m)

/-- A number between two multiples of the spacing of the inputs. All sizes are in units of the spacing. -/
theorem far_core {u a y : ℝ} {j : ℕ} (u1 : 2^23 + 1/4 ≤ u) (u2 : u ≤ 2^25) (lo : j + 1/4 ≤ u) (hi : u ≤ j + 3/4)
    (near : |u - a| ≤ 1/2^85*a) (hy : (∃ z : ℤ, y = |(z:ℝ)|) ∨ y < 2^23) : a ≤ 2^29*|y - a| := by
  have a0 : 0 ≤ a := by
    have := (abs_nonneg _).trans near
    by_contra c
    push Not at c
    have : 1/2^85*a < 0 := mul_neg_of_pos_of_neg (by positivity) c
    linarith
  have n := abs_le.mp near
  have a1 : a ≤ 2^26 := by norm_num at *; linarith
  have n : |u - a| ≤ 1/16 := near.trans (by
    calc 1/2^85*a ≤ 1/2^85*2^26 := by gcongr
      _ ≤ _ := by norm_num)
  have n := abs_le.mp n
  have gap : 1/8 ≤ |y - a| := by
    rcases hy with ⟨z, hz⟩ | hy
    · have hz : y = ((|z| : ℤ) : ℝ) := by rw [hz, Int.cast_abs]
      rw [le_abs]
      rcases le_or_gt |z| (j:ℤ) with c | c
      · have : ((|z| : ℤ) : ℝ) ≤ j := by exact_mod_cast c
        right; rw [hz]; linarith [n.1, n.2]
      · have : (j:ℝ) + 1 ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast c
        left; rw [hz]; linarith [n.1, n.2]
    · rw [le_abs]; right; norm_num at *; linarith [n.1, n.2]
  calc a ≤ 2^26 := a1
    _ = 2^29*(1/8) := by norm_num
    _ ≤ _ := by gcongr

/-- **From a point.** -/
theorem of_item {Z c : ℤ} {i : Item} {T : ℝ} (T1 : T ≤ 2^12) (small : |(Z:ℝ)/2^80| ≤ 128) (ne : Z ≠ 0)
    (cell : Exp.inCell (Exp.offset (2^80) 60 Z c) = true) (lib : ∀ x : W, finite x → Library x i.a i.b)
    {E : List W} (h : Known E Z c i) : Settled E T (Z/2^80) := by
  have near := image_near small cell
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2^1780 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  rw [← hQ] at near
  have P80 : (0:ℝ) < 2^80 := by positivity
  have scale : |(Z:ℝ)/2^80 - Z*((2^80*2^(60-60) : ℕ) : ℝ)/2^160| ≤ 1/2^90 := by
    have : (Z:ℝ)/2^80 - Z*((2^80*2^(60-60) : ℕ) : ℝ)/2^160 = 0 := by
      rw [show (2:ℝ)^160 = 2^80*2^80 by rw [← pow_add]]
      push_cast
      norm_num
      field_simp
      ring
    rw [this, abs_zero]; positivity
  have f1 : (1:ℝ)/2 ≤ fraction c (Z/2^80) := by
    have := (fraction_range (point_near small scale cell).1).1
    have n : (1:ℝ)/2 ≤ 1 - 1/2^28 := by norm_num
    linarith
  have m0 : 0 < |(Z:ℝ)/2^80| := by
    rw [abs_pos]; exact div_ne_zero (by exact_mod_cast ne) P80.ne'
  have bs := back_split c (Z/2^80)
  have side := fun {x : W} => image_side (x := x) small cell
  have sum (w : DF) : (Z*2^69 < val w.hi + val w.lo → (Z:ℝ)/2^80 < real w.hi + real w.lo) ∧
      (val w.hi + val w.lo < Z*2^69 → real w.hi + real w.lo < (Z:ℝ)/2^80) := by
    have e1 : (Z:ℝ)/2^80 = ((Z*2^69 : ℤ) : ℝ)/2^149 := by
      rw [show (2:ℝ)^149 = 2^80*2^69 by rw [← pow_add]]; push_cast; field_simp; norm_num
    have e2 : real w.hi + real w.lo = ((val w.hi + val w.lo : ℤ) : ℝ)/2^149 := by
      unfold real; push_cast; ring
    rw [e1, e2]
    constructor
    · intro h; gcongr
    · intro h; gcongr
  generalize (Z:ℝ)/2^80 = m at *
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2^(c/32) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  rw [← hp] at bs
  obtain ⟨f, hf⟩ : ∃ f, f = fraction c m := ⟨_, rfl⟩
  rw [← hf] at bs near f1
  have f0 : 0 < f := by linarith
  have absX : |back m| = p*(|m| * f) := by rw [bs, abs_mul, abs_mul, abs_of_pos p0, abs_of_pos f0]
  have X0 : 0 < |back m| := by rw [absX]; positivity
  have U : (0:ℝ) < 3628800*Q := by positivity
  have near' : |(image Z c : ℝ)/(3628800*Q) - m*f| ≤ 1/2^85*(|m| * f) := near.trans (by
    calc 1/2^86*|m| = 1/2^85*(|m| * (1/2)) := by ring
      _ ≤ _ := by gcongr)
  intro x fx
  cases h with
  | far S hS big top lo hi =>
    left
    have S0 : 0 < S := by rw [hS]; positivity
    have SR : (0:ℝ) < S := by exact_mod_cast S0
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((image Z c).natAbs : ℝ)/S := ⟨_, rfl⟩
    have dm := Nat.div_add_mod (image Z c).natAbs S
    have dmr : ((image Z c).natAbs : ℝ) = S*(((image Z c).natAbs/S : ℕ) : ℝ) + (((image Z c).natAbs % S : ℕ) : ℝ) := by
      exact_mod_cast dm.symm
    have lo : (S:ℝ) ≤ 4*(((image Z c).natAbs % S : ℕ) : ℝ) := by exact_mod_cast lo
    have hi : 4*(((image Z c).natAbs % S : ℕ) : ℝ) ≤ 3*S := by exact_mod_cast hi
    have big : (S:ℝ)*(2^25+1) ≤ 4*((image Z c).natAbs : ℝ) := by exact_mod_cast big
    have top : ((image Z c).natAbs : ℝ) ≤ S*2^25 := by exact_mod_cast top
    -- The spacing `t` of the inputs.
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = S/(3628800*Q) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    have tv : p*t = (2:ℝ)^(c/32 + (i.a:ℤ) - 1757 - 23) := by
      rw [ht, hS, hp, show c/32 + (i.a:ℤ) - 1757 - 23 = c/32 + (i.a - 1780) by ring, zpow_add₀ (by norm_num),
        zpow_sub₀ (by norm_num), zpow_natCast, show (2:ℝ)^(1780:ℤ) = Q by rw [hQ]; norm_cast]
      push_cast
      rw [mul_div_mul_left _ _ (by norm_num)]
    clear hQ
    have n : |u - |m| * f/t| ≤ 1/2^85*(|m| * f/t) := by
      have s := abs_abs_sub_abs_le ((image Z c : ℝ)/(3628800*Q)) (m*f)
      have e1 : |(image Z c : ℝ)/(3628800*Q)| = u*t := by
        rw [abs_div, abs_of_pos U, hu, ht, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        field_simp
      rw [e1, abs_mul m, abs_of_pos f0] at s
      have e2 : u - |m| * f/t = (u*t - |m| * f)/t := by field_simp
      rw [e2, abs_div, abs_of_pos t0, div_le_iff₀ t0]
      refine s.trans (near'.trans (le_of_eq ?_))
      field_simp
    have core := far_core (y := |real x|/(p*t)) (by rw [hu, le_div_iff₀ SR]; linarith) (by rw [hu, div_le_iff₀ SR]; linarith)
      (j := (image Z c).natAbs/S) (by rw [hu, le_div_iff₀ SR, dmr]; linarith) (by rw [hu, div_le_iff₀ SR, dmr]; linarith) n (by
        by_cases b : (2:ℝ)^(c/32 + (i.a:ℤ) - 1757) ≤ |real x|
        · obtain ⟨z, hz⟩ := multiple fx b
          left; refine ⟨z, ?_⟩
          rw [hz, ← tv, abs_mul, abs_of_pos (mul_pos p0 t0), mul_div_assoc, div_self (mul_pos p0 t0).ne', mul_one]
        · right
          push Not at b
          rw [div_lt_iff₀ (mul_pos p0 t0), tv, show (2:ℝ)^23 = 2^(23:ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
          rwa [show (23:ℤ) + (c/32 + (i.a:ℤ) - 1757 - 23) = c/32 + (i.a:ℤ) - 1757 by ring])
    have pt := mul_pos p0 t0
    have d : |real x|/(p*t) - |m| * f/t = (|real x| - |back m|)/(p*t) := by rw [absX]; field_simp
    rw [d, abs_div, abs_of_pos pt] at core
    have k : |back m| ≤ 2^29*|(|real x| - |back m|)| := by
      have := mul_le_mul_of_nonneg_right core pt.le
      have e1 : |m| * f/t*(p*t) = |back m| := by rw [absX]; field_simp
      have e2 : 2^29*(|(|real x| - |back m|)|/(p*t))*(p*t) = 2^29*|(|real x| - |back m|)| := by field_simp
      rwa [e1, e2] at this
    have s := abs_abs_sub_abs_le (real x) (back m)
    calc T*|back m| ≤ 2^12*(2^29*|(|real x| - |back m|)|) := by gcongr
      _ ≤ 2^12*(2^29*|real x - back m|) := by gcongr
      _ ≤ _ := by have := abs_nonneg (real x - back m); norm_num; linarith
  | near y hy fy hK close h =>
    by_cases far : T*|back m| ≤ 2^48*|real x - back m|
    · exact .inl far
    right
    push Not at far
    have far : |real x - back m| ≤ 1/2^36*|back m| := by
      have : 2^48*|real x - back m| ≤ 2^12*|back m| := far.le.trans (by gcongr)
      norm_num at *; linarith
    -- The input of the item.
    have v : (val y:ℝ)*((Exp.units (1631 - c/32).toNat : ℤ) : ℝ) = real y/p*(3628800*Q) := by
      rw [hQ, show (1631:ℤ) = ((1631:ℕ):ℤ) from rfl, units_split hK, hp]
      unfold real
      rw [pow_split (a := 149) (b := 1631) (c := 1780) rfl]
      generalize (2:ℝ)^1631 = R
      field_simp
    clear hQ
    have close : |(image Z c : ℝ)/(3628800*Q) - real y/p| ≤ 1/2^30*|(image Z c : ℝ)/(3628800*Q)| := by
      have h : (|((image Z c - val y*Exp.units (1631 - c/32).toNat : ℤ) : ℝ)|)*2^30 ≤ |((image Z c : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        exact_mod_cast close
      rw [Int.cast_sub, Int.cast_mul, v] at h
      have e : (image Z c : ℝ) - real y/p*(3628800*Q) =
          ((image Z c : ℝ)/(3628800*Q) - real y/p)*(3628800*Q) := by
        field_simp
      have e' : |(image Z c : ℝ)| = |(image Z c : ℝ)/(3628800*Q)| * (3628800*Q) := by
        rw [abs_div, abs_of_pos U, div_mul_cancel₀ _ U.ne']
      rw [e, abs_mul, abs_of_pos U, e'] at h
      have h : |(image Z c : ℝ)/(3628800*Q) - real y/p| * 2^30*(3628800*Q) ≤
          |(image Z c : ℝ)/(3628800*Q)| * (3628800*Q) := by linarith
      have := le_of_mul_le_mul_right h U
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      exact this
    have dy : |real y - back m| ≤ 1/2^29*|back m| := by
      have e : real y - back m = p*(real y/p - m*f) := by rw [bs]; field_simp
      rw [e, abs_mul, abs_of_pos p0, absX, mul_left_comm]
      gcongr
      generalize (image Z c : ℝ)/(3628800*Q) = P at *
      have t1 := abs_sub (P - m*f) (P - real y/p)
      rw [show P - m*f - (P - real y/p) = real y/p - m*f by ring] at t1
      have t2 := abs_sub_abs_le_abs_sub P (m*f)
      rw [abs_mul m, abs_of_pos f0] at t2
      have mf : 0 ≤ |m| * f := by positivity
      norm_num [-abs_mul, -abs_nonneg] at *
      linarith
    have y0 : real y ≠ 0 := by
      intro z
      rw [z, zero_sub, abs_neg] at dy
      have := mul_lt_mul_of_pos_right (show (1:ℝ)/2^29 < 1 by norm_num) X0
      linarith
    have same : x = y := by
      apply same_word fx fy y0
      have t1 := abs_sub (real x - back m) (real y - back m)
      rw [sub_sub_sub_cancel_right] at t1
      have t2 := abs_sub_abs_le_abs_sub (back m) (real y)
      rw [abs_sub_comm] at t2
      norm_num [-abs_pos, -abs_nonneg] at *; linarith
    subst same
    rcases h with h | h
    · exact .inl h
    · right
      rcases h (lib x fx) with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨(side hK).1 a, (sum _).1 b⟩
      · exact .inr ⟨(side hK).2 a, (sum _).2 b⟩

end AsIfReal.LambertW
