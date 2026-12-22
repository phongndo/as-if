import AsIfReal.Sinh
import AsIf.MathCore.SechNear
import AsIf.MathCore.SechBranch
import AsIf.MathCore.SechTable

/-! **The C function `as_if_sechf_cr` rounds `1/cosh x` correctly for every binary32 input.** -/

namespace AsIfReal.Sech
open AsIf AsIf.Hyp AsIf.Sech AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp
open AsIf.Exp (LN taylor units offset inCell wordOf gapOf cellOf)
open AsIf.Exp2 (entry)
open AsIf.Expm1 (small)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- The hyperbolic secant. -/
noncomputable def sech (X : ℝ) : ℝ := 1/cosh X

theorem sech_exp (X : ℝ) : sech X = 2*exp (-X)/(1 + exp (-X)*exp (-X)) := by
  have e := inverse_exp X
  unfold sech
  rw [cosh_eq, one_div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -2*e

theorem sech_mix (X : ℝ) : sech X = 2/mixAt ⟨1, 1, 0⟩ X := by
  unfold sech mixAt
  rw [cosh_eq, one_div_div]; push_cast; ring_nf

theorem sech_pos (X : ℝ) : 0 < sech X := one_div_pos.mpr (cosh_pos X)

/-! The polynomial of a cell. -/

/-- The table entry of cell `c` is `2*e^-z * 2^(c/32)` for its centre `z`. -/
theorem root_near (c : ℤ) : |2*exp (-((2*c+1)*(log 2/64)))*2^(c/32) - (Sech.root c : ℝ)/2^100| ≤ 1/2^100 ∧
    1 ≤ (Sech.root c : ℝ)/2^100 ∧ (Sech.root c : ℝ)/2^100 ≤ 2 := by
  have j : 63 - 2*(c%32).toNat < 64 := by omega
  have s := Exp2.entry_size j
  unfold Sech.root
  refine ⟨?_, ?_, ?_⟩
  · have n := AsIfReal.entry_near j
    have e : (2:ℝ)^(((63 - 2*(c%32).toNat : ℕ) : ℝ)/64) = 2*exp (-((2*c+1)*(log 2/64)))*2^(c/32) := by
      have e : (c:ℝ) = 32*((c/32 : ℤ) : ℝ) + ((c%32).toNat : ℝ) := by
        exact_mod_cast (by omega : c = 32*(c/32) + ((c%32).toNat : ℤ))
      have two : (2:ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
      rw [← rpow_intCast, rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num)]
      nth_rw 2 [two]
      rw [← exp_add, ← exp_add]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [e]; ring
    rwa [e] at n
  · rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast s.1
  · have : (129:ℝ)*entry (63 - 2*(c%32).toNat) ≤ 256*2^100 := by exact_mod_cast s.2.2
    rw [div_le_iff₀ (by positivity)]
    linarith [show (0:ℝ) < 2^100 by positivity]

/-- The other constant of a cell is `e^-2z`. -/
theorem rho_near {c : ℤ} (c0 : 0 ≤ c) :
    |exp (-((2*c+1)*(log 2/64)))*exp (-((2*c+1)*(log 2/64))) - (rho c : ℝ)/2^100| ≤ 1/2^98 := by
  obtain ⟨n, a1, a2⟩ := root_near c
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c/32 = m := ⟨(c/32).toNat, by omega⟩
  unfold rho
  rw [hm, zpow_natCast] at n
  rw [hm, Int.toNat_natCast]
  generalize exp (-((2*c+1)*(log 2/64))) = E at *
  have M1 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  -- The rounded quotient.
  have fl : |((Sech.root c*Sech.root c/2^(102 + 2*m) : ℕ) : ℝ)/2^100 - ((Sech.root c : ℝ)/2^100)^2/(4*(2^m)^2)| ≤ 1/2^100 := by
    have P : (0:ℝ) < 2^(102 + 2*m) := by positivity
    have p : (2:ℝ)^(102 + 2*m) = 4*2^100*(2^m)^2 := by rw [pow_add, mul_comm 2 m, pow_mul]; norm_num
    have lo : ((Sech.root c*Sech.root c/2^(102 + 2*m) : ℕ) : ℝ)*2^(102 + 2*m) ≤ Sech.root c*Sech.root c := by
      exact_mod_cast Nat.div_mul_le_self _ _
    have hi : (Sech.root c*Sech.root c : ℝ) < (((Sech.root c*Sech.root c/2^(102 + 2*m) : ℕ) : ℝ) + 1)*2^(102 + 2*m) := by
      have := Nat.lt_mul_div_succ (Sech.root c*Sech.root c) (show 0 < 2^(102 + 2*m) by positivity)
      rw [Nat.mul_comm (2^_)] at this; exact_mod_cast this
    generalize ((Sech.root c*Sech.root c/2^(102 + 2*m) : ℕ) : ℝ) = q at *
    have e : ((Sech.root c : ℝ)/2^100)^2/(4*(2^m)^2) = (Sech.root c*Sech.root c : ℝ)/2^(102 + 2*m)/2^100 := by
      rw [p]; field_simp
    rw [e, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    gcongr
    have l := (le_div_iff₀ P).mpr lo
    have h := (div_lt_iff₀ P).mpr hi
    rw [abs_le]; constructor <;> linarith
  generalize (Sech.root c : ℝ)/2^100 = A at *
  generalize ((Sech.root c*Sech.root c/2^(102 + 2*m) : ℕ) : ℝ)/2^100 = R at *
  generalize (2:ℝ)^m = M at *
  have M0 : 0 < M := by linarith
  have e : E*E = (2*E*M)^2/(4*M^2) := by field_simp; ring
  have sq : |(2*E*M)^2/(4*M^2) - A^2/(4*M^2)| ≤ 2/2^100 := by
    have n' := abs_le.mp n
    have t : (1:ℝ)/2^100 ≤ 1 := by norm_num
    rw [← sub_div, abs_div, abs_of_pos (show 0 < 4*M^2 by positivity), div_le_iff₀ (by positivity),
      show (2*E*M)^2 - A^2 = (2*E*M - A)*(2*E*M + A) by ring, abs_mul]
    calc |2*E*M - A| * |2*E*M + A| ≤ 1/2^100*5 := by
          gcongr; rw [abs_le]; constructor <;> linarith [n'.1, n'.2]
      _ ≤ 2/2^100*(4*1^2) := by norm_num
      _ ≤ _ := by gcongr
  rw [e]
  have a := abs_le.mp sq
  have b := abs_le.mp fl
  have t : (2:ℝ)/2^100 + 1/2^100 ≤ 1/2^98 := by norm_num
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The errors of a quotient polynomial `Q`: `T` and `S` stand for `p = e^y` and `i = e^-y`, `R` for `r`, and
`A` for `V`. -/
theorem quotient_bounds {A V p i r R T S Q q0 h : ℝ} (p1 : 0.989 ≤ p) (p2 : p ≤ 1.0111) (i1 : 0.989 ≤ i)
    (i2 : i ≤ 1.0111) (r0 : 0 ≤ r) (r1 : r ≤ 1) (R0 : 0 ≤ R) (hR : |r - R| ≤ 1/2^98) (hT : |T - p| ≤ 0.75/2^48)
    (hS : |S - i| ≤ 0.75/2^48) (hQ : |1 - Q*(T + R*S)| ≤ h) (hq : |1 - q0*(1 + R)| ≤ h) (h2 : h ≤ 2/2^48)
    (hA : |V - A| ≤ 1/2^100) (A1 : 1 ≤ A) :
    |A*Q - V/(p + r*i)| ≤ (h + 0.79/2^48)*(V/(p + r*i)) ∧ 0.9885*(V/(p + r*i)) ≤ A*q0 ∧ 0.4 ≤ V/(p + r*i) := by
  have h0 : 0 ≤ h := (abs_nonneg _).trans hq
  have t1 : (2:ℝ)/2^48 ≤ 1/10^6 := by norm_num
  have t2 : (1:ℝ)/2^98 ≤ 0.00001/2^48 := by norm_num
  have t3 : (1:ℝ)/2^100 ≤ 0.00001/2^48 := by norm_num
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1/2^48 := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have ws : w ≤ 1/10^6 := by rw [hw]; norm_num
  rw [show (0.00001:ℝ)/2^48 = 0.00001*w by rw [hw]; ring] at t2 t3
  rw [show (0.75:ℝ)/2^48 = 0.75*w by rw [hw]; ring] at hT hS
  rw [show (0.79:ℝ)/2^48 = 0.79*w by rw [hw]; ring]
  replace hR := hR.trans t2
  replace hA := hA.trans t3
  replace h2 := h2.trans t1
  clear t1 t2 t3 hw
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = p + r*i := ⟨_, rfl⟩
  rw [← hD]
  have ri := mul_le_mul_of_nonneg_left i1 r0
  have ri' := mul_le_mul_of_nonneg_left i2 r0
  have D1 : 0.989*(1 + r) ≤ D := by rw [hD]; linarith
  have D2 : D ≤ 2.0222 := by rw [hD]; linarith
  have D0 : 0 < D := by linarith
  have a := abs_le.mp hA
  have b := abs_le.mp hR
  have V1 : 0.999 ≤ V := by linarith [a.1]
  -- The polynomial of the denominator.
  have den : |D - (T + R*S)| ≤ 0.7585*w*D := by
    have e : D - (T + R*S) = -(T - p) + (-(R*(S - i)) + (r - R)*i) := by rw [hD]; ring
    have c1 : |R*(S - i)| ≤ R*(0.75*w) := by rw [abs_mul, abs_of_nonneg R0]; gcongr
    have c2 : |(r - R)*i| ≤ 0.00001*w*1.0111 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ i by linarith)]; gcongr
    have c3 : R*(0.75*w) ≤ (r + 0.00001*w)*(0.75*w) := by gcongr; linarith [b.1]
    have c4 : 0.00001*w*(0.75*w) ≤ 0.00001*w := by
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have c5 := mul_le_mul_of_nonneg_left D1 (show 0 ≤ 0.7585*w by positivity)
    have c6 : 0 ≤ r*w := by positivity
    rw [e]
    have c7 := abs_add_le (-(R*(S - i))) ((r - R)*i)
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg] at c7 ⊢
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = T + R*S := ⟨_, rfl⟩
  rw [← hB] at den hQ
  have QD : |Q*D - 1| ≤ h + 0.76*w := by
    have e : Q*D - 1 = -(1 - Q*B) + Q*(D - B) := by ring
    have c1 : |Q*(D - B)| ≤ 0.7585*w*(|Q| * D) := by
      rw [abs_mul]
      calc _ ≤ |Q| * (0.7585*w*D) := by gcongr
        _ = _ := by ring
    have t : |Q| * D = |Q*D| := by rw [abs_mul, abs_of_pos D0]
    have c2 : |Q*D| ≤ 1 + |Q*D - 1| := by
      have := abs_add_le (1:ℝ) (Q*D - 1); rw [abs_one] at this; rwa [show 1 + (Q*D - 1) = Q*D by ring] at this
    have c3 : |Q*D - 1| ≤ h + 0.7585*w*(|Q| * D) := by
      rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith
    rw [t] at c3
    have c4 : 0.7585*w*|Q*D| ≤ 0.7585*w*(1 + |Q*D - 1|) := by gcongr
    have c5 : w*|Q*D - 1| ≤ 1/10^6*|Q*D - 1| := by gcongr
    have c6 : |Q*D - 1| ≤ 1/10^4 := by linarith
    have c7 : w*|Q*D - 1| ≤ w*(1/10^4) := by gcongr
    linarith
  have qd := abs_le.mp QD
  refine ⟨?_, ?_, ?_⟩
  · have e : A*Q - V/D = (V*(Q*D - 1) - (V - A)*(Q*D))/D := by field_simp; ring
    rw [e, abs_div, abs_of_pos D0, ← mul_div_assoc]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < V by linarith)]
    have c1 : V*|Q*D - 1| ≤ V*(h + 0.76*w) := by gcongr
    have c2 : |V - A| * |Q*D| ≤ 0.00001*w*1.01 := by
      gcongr; rw [abs_le]; constructor <;> linarith [qd.1, qd.2]
    have c3 : w*0.999 ≤ w*V := by gcongr
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ D0]
    have c := abs_le.mp hq
    have q2 : q0 ≤ 1.01 := by
      by_contra n
      have := mul_le_mul (not_le.mp n).le (show 1 ≤ 1 + R by linarith) (by norm_num) (by linarith)
      linarith [c.1]
    have q1 : 0 ≤ q0 := by
      by_contra n
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp n).le (show 0 ≤ 1 + R by linarith)
      linarith [c.2]
    have k1 : q0*(0.989*(1 + r)) ≤ q0*D := by gcongr
    have k2 : q0*(R - r) ≤ 1.01*(0.00001*w) := by
      calc _ ≤ q0*(0.00001*w) := by gcongr; linarith [b.1]
        _ ≤ _ := by gcongr
    have k3 : 0.98899 ≤ q0*D := by linarith [c.2]
    have k4 : A*0.98899 ≤ A*(q0*D) := by gcongr
    linarith [a.2]
  · rw [le_div_iff₀ D0]; linarith

/-- **The quotient of a cell** against `sech X * 2^(c/32)`, and its first coefficient. -/
theorem cell_sech {n : ℕ} {c Y : ℤ} {q : List ℤ} {X : ℝ} (c0 : 0 ≤ c) (n6 : 6 ≤ n)
    (inside : Inside (X - (2*c+1)*(log 2/64))) (hY : |(Y:ℝ)/2^80| ≤ 0.010832)
    (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56) (sz : Y.natAbs ≤ LN) (close : Close n (rho c) q) :
    |(Sech.root c : ℝ)/2^100*((Poly.eval q Y : ℤ)/2^(80*n)) - sech X*2^(c/32)| ≤
        (2^7/2^n + 0.79)/2^48*(sech X*2^(c/32)) ∧
      0.9885*(sech X*2^(c/32)) ≤ (Sech.root c : ℝ)/2^100*((q.headD 0 : ℤ)/2^(80*n)) ∧ 0.4 ≤ sech X*2^(c/32) := by
  obtain ⟨n1, a1, -⟩ := root_near c
  have n2 := rho_near c0
  have l := ln2_bounds
  -- Both exponentials of the distance.
  have C1 := exp_close inside near (by norm_num)
  have near' : |((-Y : ℤ) : ℝ)/2^80 - -(X - (2*c+1)*(log 2/64))| ≤ 1/2^56 := by
    push_cast; rw [neg_div, ← neg_sub', abs_neg]; exact near
  have C2 := exp_close (by unfold Inside at *; rwa [abs_neg]) near' (by norm_num)
  have T1 := join_near (t := 0.75/2^48) (taylor_near rfl hY) C1 (by norm_num)
  have T2 := join_near (t := 0.75/2^48) (taylor_near (Y := -Y) rfl (by push_cast; rwa [neg_div, abs_neg])) C2
    (by norm_num)
  have s1 := exp_inside inside
  have s2 := exp_inside (d := -(X - (2*c+1)*(log 2/64))) (by unfold Inside at *; rwa [abs_neg])
  have inv := inverse_exp (X - (2*c+1)*(log 2/64))
  have z1 : exp (-((2*c+1)*(log 2/64))) ≤ 1 := by
    rw [exp_le_one_iff]
    have : (0:ℝ) ≤ c := by exact_mod_cast c0
    have : 0 ≤ (2*(c:ℝ)+1)*(log 2/64) := mul_nonneg (by linarith) (by linarith [l.1])
    linarith
  have z0 := exp_pos (-((2*c+1)*(log 2/64)))
  -- The function in terms of the cell.
  have F : sech X*2^(c/32) = 2*exp (-((2*c+1)*(log 2/64)))*2^(c/32)/(exp (X - (2*c+1)*(log 2/64)) +
      exp (-((2*c+1)*(log 2/64)))*exp (-((2*c+1)*(log 2/64)))*exp (-(X - (2*c+1)*(log 2/64)))) := by
    have e : exp (-X) = exp (-((2*c+1)*(log 2/64)))*exp (-(X - (2*c+1)*(log 2/64))) := by
      rw [← exp_add]; congr 1; ring
    rw [sech_exp, e]
    have M0 : (0:ℝ) < 2^(c/32) := by positivity
    generalize exp (-(X - (2*c+1)*(log 2/64))) = i at *
    generalize exp (X - (2*c+1)*(log 2/64)) = p at *
    generalize exp (-((2*c+1)*(log 2/64))) = E at *
    generalize (2:ℝ)^(c/32) = M at *
    have i0 : 0 < i := by linarith [s2.1]
    have p0 : 0 < p := by linarith [s1.1]
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2*E*M*inv
  have c1 := close Y sz
  have c2 := close 0 (by simp)
  have pn : (2:ℝ)^(548 + 80*n) = 2^548*2^(80*n) := pow_add _ _ _
  have conv {q d : ℤ} (h : (((2^(548 + 80*n) : ℕ) : ℤ) - q*d).natAbs*2^(41 + n) ≤ 2^(548 + 80*n)) :
      |1 - (q:ℝ)/2^(80*n)*((d:ℝ)/2^548)| ≤ 2^7/2^n/2^48 := by
    have h := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, pn] at h
    have e : (1:ℝ) - (q:ℝ)/2^(80*n)*((d:ℝ)/2^548) = (2^548*2^(80*n) - q*d)/(2^548*2^(80*n)) := by field_simp
    have e' : (2:ℝ)^7/2^n/2^48 = 1/2^(41 + n) := by
      rw [pow_add, show (2:ℝ)^41 = 2^48/2^7 by norm_num]; field_simp
    rw [e, e', abs_div, abs_of_pos (show (0:ℝ) < 2^548*2^(80*n) by positivity), div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact h
  have c1 := conv c1
  have c2 := conv c2
  have p5 : (2:ℝ)^548 = 2^100*2^448 := by rw [← pow_add]
  have hh : (((2^100 : ℕ) : ℤ) : ℝ) = 2^100 := by rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have d1 : ((Poly.eval (den (rho c)) Y : ℤ) : ℝ)/2^548 = (Poly.eval taylor Y : ℝ)/2^448 +
      (rho c : ℝ)/2^100*((Poly.eval taylor (-Y) : ℝ)/2^448) := by
    rw [eval_den, Int.cast_add, Int.cast_mul, Int.cast_mul, hh, Int.cast_natCast, p5]; field_simp
  have d2 : ((Poly.eval (den (rho c)) 0 : ℤ) : ℝ)/2^548 = 1 + (rho c : ℝ)/2^100 := by
    have t : ((Poly.eval taylor 0 : ℤ) : ℝ) = 2^448 := by
      rw [show Poly.eval taylor 0 = ((2^448 : ℕ) : ℤ) by decide +kernel, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [eval_den, Int.cast_add, Int.cast_mul, Int.cast_mul, hh, Int.cast_natCast, neg_zero, t, p5]; field_simp
  have q0 : Poly.eval q 0 = q.headD 0 := by cases q <;> simp [Poly.eval]
  rw [d1] at c1
  rw [d2, q0] at c2
  have small : (2:ℝ)^7/2^n/2^48 ≤ 2/2^48 := by
    have : (2:ℝ)^6 ≤ 2^n := pow_le_pow_right₀ (by norm_num) n6
    gcongr
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^7 = 2*2^6 := by norm_num
      _ ≤ _ := by gcongr
  have b := quotient_bounds s1.1 s1.2 s2.1 s2.2 (by positivity) (by nlinarith) (by positivity) n2 T1 T2 c1 c2 small n1 a1
  rw [← F] at b
  rwa [add_div]

/-! One rounding decides both the computed value and the exact one. -/

/-- **An input that the sweep of a span clears.** `V` is the computed value. -/
theorem span_nearest {r : Sech.Span} {s : ℤ} {X V e2 : ℝ} {y : BitVec 32} (X0 : 0 < X) (hX : X ≤ 128) (n6 : 6 ≤ r.n)
    (r1 : 1 ≤ r.r1) (ok : r.sound = true) (swept : r.part 0 r.count = true) (lo : r.lo ≤ s) (hi : s < r.hi)
    (soft : (s - r.lo).toNat ∉ r.skip) (step : (r.step:ℝ)*s/2^80 = X)
    (range : ∀ c : ℤ, 0 ≤ c → Inside (X - (2*c+1)*(log 2/64)) →
      2^r.binade c*(1 - 1/2^26 + 1/2^30) ≤ sech X ∧ sech X ≤ 2^r.binade c*(2*(1 + 1/2^26 - 1/2^30)))
    (hV : |V - sech X| ≤ e2*sech X) (small : e2 ≤ 1/2^32)
    (room : (2^7/2^r.n + 0.79)/2^48 + e2 < 0.988*r.r1/2^50) (N : Nearest V y) : Nearest (sech X) y := by
  obtain ⟨c, q, c1, c2, close, far⟩ := Sech.Span.clear ok swept lo hi soft
  obtain ⟨inside, size, near⟩ := cell_at (by rwa [abs_of_pos X0]) step c1 c2
  have S0 := sech_pos X
  have c0 : 0 ≤ c := by
    have a : (0:ℝ) < r.step*s := by
      have : (0:ℝ) < r.step*s/2^80 := by rw [step]; exact X0
      by_contra n
      linarith [div_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (show (0:ℝ) ≤ 2^80 by positivity)]
    have a : (0:ℤ) < r.step*s := by exact_mod_cast a
    have L : (0:ℤ) < LN := by decide
    by_contra n
    have : 2*(c+1)*(LN:ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) L.le
    omega
  obtain ⟨near', lead, low⟩ := cell_sech c0 n6 inside size near (by
    have a : |(r.step:ℤ)*s - (2*c+1)*LN| ≤ (LN : ℤ) := by rw [abs_le]; constructor <;> linarith
    rw [Int.abs_eq_natAbs] at a; exact_mod_cast a) close
  obtain ⟨w1, w2⟩ := range c c0 inside
  have K0 : (0:ℝ) < 2^r.binade c := by positivity
  have M0 : (0:ℝ) < 2^(c/32) := by positivity
  have h1 : (sech X)/2^r.binade c = sech X*2^(c/32)/(2^r.binade c*2^(c/32)) := by field_simp
  -- The sizes in units of the binade.
  have eV : V = 2^r.binade c*(V/2^r.binade c) := by field_simp
  have eS : sech X = 2^r.binade c*(sech X/2^r.binade c) := by field_simp
  have n1 : 1 - 1/2^26 + 1/2^30 ≤ sech X/2^r.binade c := by rw [le_div_iff₀ K0]; linarith
  have n2 : sech X/2^r.binade c ≤ 2*(1 + 1/2^26 - 1/2^30) := by rw [div_le_iff₀ K0]; linarith
  have hV' : |V/2^r.binade c - sech X/2^r.binade c| ≤ e2*(sech X/2^r.binade c) := by
    rw [← sub_div, abs_div, abs_of_pos K0, ← mul_div_assoc]; gcongr
  have w0 : 0 < sech X/2^r.binade c := by positivity
  have drift : e2*(sech X/2^r.binade c) ≤ 1/2^30 := by
    calc _ ≤ 1/2^32*(2*(1 + 1/2^26 - 1/2^30) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have d := abs_le.mp hV'
  have t1 : (1:ℝ)/2^30 ≤ 1/2^27 := by norm_num
  have t2 : (1:ℝ)/2^27 + 1/2^27 = 1/2^26 := by norm_num
  have t3 : (0:ℝ) < 1/2^30 := by positivity
  rw [eV] at N
  rw [eS]
  refine nearest_of_sides N (by linarith [d.1]) (by linarith [d.2]) (by linarith) (by linarith) fun z hz => ?_
  -- The midpoint against the polynomial.
  have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
  have scale : (2:ℝ)^r.expo c = 2^100*2^(80*r.n)*(half (r.binade c)*2^r.binade c*2^(c/32)) := by
    have a := split_power (E := gapOf (r.binade c) - 448 + r.binade c + c/32 + 80*r.n) (m := 80*r.n)
      (F := gapOf (r.binade c) - 448 + r.binade c + c/32) (by push_cast; ring) (by unfold gapOf; omega)
    unfold Sech.Span.expo half
    rw [a, show ((gapOf (r.binade c) : ℤ) - 448 + r.binade c + c/32 : ℤ) =
      100 + ((gapOf (r.binade c) : ℤ) - 548) + r.binade c + c/32 by ring, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
      zpow_add₀ (by norm_num), show (2:ℝ)^(100:ℤ) = 2^100 by norm_cast]
    ring
  have pos : 0 < (q.headD 0 : ℝ) := by
    by_contra n
    have a : (Sech.root c : ℝ)/2^100*((q.headD 0 : ℤ)/2^(80*r.n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (by positivity))
    linarith
  have hd : (((q.headD 0).toNat : ℕ) : ℝ) = q.headD 0 := by
    have : 0 ≤ q.headD 0 := by exact_mod_cast pos.le
    exact_mod_cast Int.toNat_of_nonneg this
  have fl : (q.headD 0 : ℝ)*r.r1/2^50 - 1 ≤ (((q.headD 0).toNat*r.r1/2^50 : ℕ) : ℝ) := by
    have := Nat.lt_mul_div_succ ((q.headD 0).toNat*r.r1) (show 0 < 2^50 by positivity)
    have := (Nat.cast_lt (α := ℝ)).mpr this
    rw [Nat.cast_mul, Nat.cast_mul, hd, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at this
    have := (div_lt_iff₀' (show (0:ℝ) < 2^50 by positivity)).mpr this
    linarith
  have A1 := (root_near c).2.1
  have A2 := (root_near c).2.2
  have cp : (((2:ℤ)^r.expo c : ℤ) : ℝ) = 2^r.expo c := by rw [Int.cast_pow, Int.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul, cp, scale,
    Int.cast_natCast] at f
  have P0 : (0:ℝ) < 2^(80*r.n) := by positivity
  have P1 : (2:ℝ)^200 ≤ 2^(80*r.n) := pow_le_pow_right₀ (by norm_num) (by omega)
  clear eV eS n1 n2 drift scale cp hd close far c1 c2 swept ok N step range w1 w2
  generalize (((q.headD 0).toNat*r.r1/2^50 : ℕ) : ℝ) = J at *
  generalize ((Poly.eval q (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = Q at *
  generalize ((q.headD 0 : ℤ) : ℝ) = q0 at *
  generalize (2:ℝ)^(80*r.n) = P at *
  have eA : (Sech.root c : ℝ) = Sech.root c/2^100*2^100 := by field_simp
  rw [eA] at f
  generalize (Sech.root c : ℝ)/2^100 = A at *
  have R1 : (1:ℝ) ≤ r.r1 := by exact_mod_cast r1
  generalize (r.r1 : ℝ) = g at *
  generalize half (r.binade c) = b at *
  generalize (2:ℝ)^r.binade c = K at *
  generalize (2:ℝ)^(c/32) = M at *
  generalize (z:ℝ) = o at *
  generalize sech X = S at *
  have away : 0.988*g/2^50*(S*M) ≤ |A*(Q/P) - o*(b*K*M)| := by
    have e : A*2^100*Q - o*(2^100*P*(b*K*M)) = 2^100*P*(A*(Q/P) - o*(b*K*M)) := by field_simp
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^100*P by positivity)] at f
    have f : 2^100*P*(A*(J/P)) ≤ 2^100*P*|A*(Q/P) - o*(b*K*M)| := by
      refine le_trans (le_of_eq ?_) f; field_simp
    refine le_trans ?_ (le_of_mul_le_mul_left f (by positivity))
    have i1 : (q0*g/2^50 - 1)/P ≤ J/P := by gcongr
    have i2 : 1/P ≤ 1/2^200 := one_div_le_one_div_of_le (by positivity) P1
    have i3 : A*(1/2^200) ≤ 2*(1/2^200) := by gcongr
    have i4 : 0.9885*(S*M)*(g/2^50) ≤ A*(q0/P)*(g/2^50) := by gcongr
    have i5 : A*(1/P) ≤ A*(1/2^200) := by gcongr
    have i6 : (2:ℝ)*(1/2^200) ≤ 0.0005*0.4*(1/2^50) := by norm_num
    have i7 : 0.0005*0.4*((1:ℝ)/2^50) ≤ 0.0005*(S*M)*(g/2^50) := by gcongr
    calc _ = 0.9885*(S*M)*(g/2^50) - 0.0005*(S*M)*(g/2^50) := by ring
      _ ≤ A*(q0/P)*(g/2^50) - A*(1/P) := by linarith
      _ = A*((q0*g/2^50 - 1)/P) := by field_simp
      _ ≤ _ := by gcongr
  -- Everything relative to the binade.
  have KM : 0 < K*M := by positivity
  have eP : S/K = S*M/(K*M) := by field_simp
  have em : o*b = o*(b*K*M)/(K*M) := by field_simp
  have F0 : 0 < S*M := by linarith
  have dP : |A*(Q/P)/(K*M) - S/K| ≤ (2^7/2^r.n + 0.79)/2^48*(S/K) := by
    rw [eP, ← sub_div, abs_div, abs_of_pos KM, div_le_iff₀ KM]
    refine near'.trans (le_of_eq ?_); field_simp
  have dF : 0.988*g/2^50*(S/K) ≤ |A*(Q/P)/(K*M) - o*b| := by
    rw [eP, em, ← sub_div, abs_div, abs_of_pos KM, le_div_iff₀ KM]
    refine le_trans (le_of_eq ?_) away; field_simp
  have gap := mul_lt_mul_of_pos_right room w0
  rw [add_mul] at gap
  have k := abs_le.mp dP
  generalize A*(Q/P)/(K*M) = T at *
  generalize o*b = m at *
  have e0 : 0 ≤ e2*(S/K) := (abs_nonneg _).trans hV'
  have p0 : 0 ≤ (2^7/2^r.n + 0.79)/2^48*(S/K) := (abs_nonneg _).trans dP
  rcases le_total 0 (T - m) with pos | neg
  · rw [abs_of_nonneg pos] at dF
    left; constructor <;> linarith [d.1, k.2]
  · rw [abs_of_nonpos neg] at dF
    right; left; constructor <;> linarith [d.2, k.1]

/-! Single inputs. -/

/-- **A single input**: the exact value lies between the midpoints next to `y`. -/
theorem nearest_of_over {g : ℕ} {s : ℤ} {X : ℝ} {y : BitVec 32} (hX : X*2^g = s) (h : |X| ≤ 128)
    (ok : over g s y.toNat = true) : Nearest (sech X) y := by
  unfold over at ok
  extract_lets c P d at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hg, cell⟩, c1⟩, c2⟩, top⟩, lo⟩, hi⟩ := ok
  have near := abs_le.mp (mix_point (m := ⟨1, 1, 0⟩) hg hX h cell c1 c2)
  change -((d:ℤ):ℝ) ≤ (P:ℝ) - _ ∧ (P:ℝ) - _ ≤ (d:ℝ) at near
  have M0 : 0 < mixAt ⟨1, 1, 0⟩ X := by
    unfold mixAt; push_cast; linarith [exp_pos X, exp_pos (-X)]
  rw [sech_mix]
  have e : (3628800:ℝ)*2^2107 = 2*2^150*(3628800*2^1956) := by
    rw [pow_split (a := 151) (b := 1956) (c := 2107) rfl, pow_succ' 2 150]
    generalize (2:ℝ)^1956 = B
    ring
  have cu (i : ℕ) : (mid i : ℝ) = cut i*2^150 := by unfold cut; field_simp
  have U0 : (0:ℝ) < 3628800*2^1956 := by positivity
  have hi := (Int.cast_lt (R := ℝ)).mpr hi
  rw [units_real, e, Int.cast_mul, Int.cast_sub, Int.cast_natCast, cu] at hi
  have C0 (i : ℕ) : 0 ≤ cut i := by unfold cut; positivity
  have above : 2/mixAt ⟨1, 1, 0⟩ X < cut y.toNat := by
    rw [div_lt_iff₀ M0]
    generalize (3628800:ℝ)*2^1956 = U at *
    have a : cut y.toNat*2^150*((P:ℝ) - d) ≤ cut y.toNat*2^150*(mixAt ⟨1, 1, 0⟩ X*U) := by
      have := C0 y.toNat; gcongr; linarith [near.2]
    have b : 2*(2^150*U) < cut y.toNat*mixAt ⟨1, 1, 0⟩ X*(2^150*U) := by linarith
    exact lt_of_mul_lt_mul_right b (by positivity)
  rcases Nat.eq_zero_or_pos y.toNat with z | pos
  · have yz : y = 0#32 := BitVec.eq_of_toNat_eq (by rw [z]; rfl)
    rw [z] at above
    rw [yz]
    refine nearest_zero (above.le.trans (le_of_eq ?_))
    unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  · have lo := (Int.cast_lt (R := ℝ)).mpr (lo.resolve_left (by omega))
    rw [units_real, e, Int.cast_mul, Int.cast_add, Int.cast_natCast, cu] at lo
    refine nearest_between top pos ?_ above
    rw [lt_div_iff₀ M0]
    generalize (3628800:ℝ)*2^1956 = U at *
    have a : cut (y.toNat-1)*2^150*(mixAt ⟨1, 1, 0⟩ X*U) ≤ cut (y.toNat-1)*2^150*((P:ℝ) + d) := by
      have := C0 (y.toNat-1); gcongr; linarith [near.1]
    have b : cut (y.toNat-1)*mixAt ⟨1, 1, 0⟩ X*(2^150*U) < 2*(2^150*U) := by linarith
    exact lt_of_mul_lt_mul_right b (by positivity)

/-! The computed values. `E` is `e^-a`, and `G` its computed value. -/

/-- The error of the core matters less where `sech` is flat: `f` is that factor. `g` bounds the error of the
denominator. -/
theorem division_error {E G D V q f g : ℝ} (E0 : 0 < E) (E1 : E ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1/2^38)
    (hG : |G - E| ≤ q*E) (hD : |D - (1 + G*G)| ≤ (1.02 + 16.51*(E*E))/2^48)
    (hV : |V*D - 2*G| ≤ 16.01/2^48*(2*E)) (f1 : f ≤ 1) (f0 : 0 ≤ f) (hf : 1 - E*E ≤ f*(1 + E*E))
    (hg : 1.02 + 16.51*(E*E) ≤ g*(1 + E*E)) (g1 : g ≤ 20) :
    |V - 2*E/(1 + E*E)| ≤ (q*f + (16.1 + g)/2^48)*(2*E/(1 + E*E)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = E*E := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1/2^48 := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have ws : w ≤ 1/2^48 := hw.le
  rw [show (1.02 + 16.51*(E*E))/2^48 = (1.02 + 16.51*y)*w by rw [hw, hy]; ring] at hD
  rw [show (16.01:ℝ)/2^48 = 16.01*w by rw [hw]; ring] at hV
  rw [← hy] at hf hg ⊢
  rw [show (16.1 + g)/2^48 = (16.1 + g)*w by rw [hw]; ring]
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1 := by rw [hy]; exact (mul_le_of_le_one_left E0.le E1).trans E1
  have g0 : 0 < g := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (show 0 ≤ 1 + y by linarith)
    linarith
  have GE : |E*(G - E)| ≤ q*y := by
    rw [abs_mul, abs_of_pos E0, hy]
    calc _ ≤ E*(q*E) := by gcongr
      _ = _ := by ring
  have qy : q*y ≤ 1/2^38 := by
    calc q*y ≤ 1/2^38*1 := by gcongr
      _ = 1/2^38 := by ring
  have b := abs_le.mp GE
  have flat : |1 - E*G| ≤ (1 - y) + q*y := by
    rw [show 1 - E*G = (1 - y) - E*(G - E) by rw [hy]; ring, abs_le]; constructor <;> linarith [b.1, b.2]
  -- The denominator is near `1 + y`.
  have hG' := abs_le.mp hG
  have near : |G*G - y| ≤ 3*(q*y) := by
    rw [show G*G - y = (G - E)*(G + E) by rw [hy]; ring, abs_mul]
    have c : |G + E| ≤ 3*E := by
      have : q*E ≤ 1/2^38*E := by gcongr
      have n : (1:ℝ)/2^38*E ≤ E := by
        have : (1:ℝ)/2^38 ≤ 1 := by norm_num
        exact mul_le_of_le_one_left E0.le this
      rw [abs_le]; constructor <;> linarith [hG'.1, hG'.2]
    calc _ ≤ q*E*(3*E) := by gcongr
      _ = _ := by rw [hy]; ring
  have a := abs_le.mp near
  have d := abs_le.mp hD
  have t1 : (1:ℝ)/2^38*3 + 20*(1/2^48) ≤ 1/2^30 := by norm_num
  have yw : y*w ≤ 1*w := by gcongr
  have low : (1 + y)*(1 - 1/2^30) ≤ D := by linarith [a.1, d.1, mul_nonneg y0.le (show (0:ℝ) ≤ 1/2^30 by positivity)]
  have D0 : 0 < D := lt_of_lt_of_le (by have : (1:ℝ)/2^30 < 1 := by norm_num
                                        have : (0:ℝ) < 1 - 1/2^30 := by linarith
                                        positivity) low
  -- The error times the denominators.
  have e : (V - 2*E/(1 + y))*D*(1 + y) = (1 + y)*(V*D - 2*G) + (2*((G - E)*(1 - E*G)) - 2*E*(D - (1 + G*G))) := by
    field_simp; rw [hy]; ring
  have k1 : |(1 + y)*(V*D - 2*G)| ≤ (1 + y)*(16.01*w*(2*E)) := by
    rw [abs_mul, abs_of_pos (show 0 < 1 + y by linarith)]; gcongr
  have k2 : |2*((G - E)*(1 - E*G))| ≤ 2*(q*E*((1 - y) + q*y)) := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr
  have k3 : |2*E*(D - (1 + G*G))| ≤ 2*E*((1.02 + 16.51*y)*w) := by
    rw [abs_mul, abs_of_pos (show 0 < 2*E by positivity)]; gcongr
  have total : |V - 2*E/(1 + y)| * D*(1 + y) ≤ 2*E*(1 + y)*(16.01*w + q*f + q*(1/2^38) + g*w) := by
    have c1 : |V - 2*E/(1 + y)| * D*(1 + y) = |(V - 2*E/(1 + y))*D*(1 + y)| := by
      rw [abs_mul, abs_mul, abs_of_pos D0, abs_of_pos (show 0 < 1 + y by linarith)]
    rw [c1, e]
    refine (abs_add_le _ _).trans ?_
    have c2 := (abs_sub (2*((G - E)*(1 - E*G))) (2*E*(D - (1 + G*G)))).trans (add_le_add k2 k3)
    have c3 : q*((1 - y) + q*y) ≤ q*(f*(1 + y) + 1/2^38*(1 + y)) := by
      gcongr
      have : (0:ℝ) ≤ 1/2^38*y := by positivity
      linarith
    have c4 : (1.02 + 16.51*y)*w ≤ g*(1 + y)*w := by gcongr
    calc _ ≤ (1 + y)*(16.01*w*(2*E)) + (2*(q*E*((1 - y) + q*y)) + 2*E*((1.02 + 16.51*y)*w)) := add_le_add k1 c2
      _ = 2*E*((1 + y)*(16.01*w) + q*((1 - y) + q*y) + (1.02 + 16.51*y)*w) := by ring
      _ ≤ 2*E*((1 + y)*(16.01*w) + q*(f*(1 + y) + 1/2^38*(1 + y)) + g*(1 + y)*w) := by gcongr
      _ = _ := by ring
  have goal : |V - 2*E/(1 + y)| * D ≤ 2*E*(16.01*w + q*f + q*(1/2^38) + g*w) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + y by linarith)
    calc _ ≤ _ := total
      _ = _ := by ring
  have fine : (16.01*w + q*f + q*(1/2^38) + g*w) ≤ (q*f + (16.1 + g)*w)*(1 - 1/2^30) := by
    have s1 : q*(1/2^38) ≤ 0.01*w := by
      rw [hw]
      calc q*(1/2^38) ≤ 1/2^38*(1/2^38) := by gcongr
        _ ≤ _ := by norm_num
    have s2 : q*f*(1/2^30) ≤ 0.01*w := by
      rw [hw]
      calc q*f*(1/2^30) ≤ 1/2^38*1*(1/2^30) := by gcongr
        _ ≤ _ := by norm_num
    have s3 : (16.1 + g)*w*(1/2^30) ≤ 0.01*w := by
      calc (16.1 + g)*w*(1/2^30) ≤ (16.1 + 20)*w*(1/2^30) := by gcongr
        _ = (16.1 + 20)*(1/2^30)*w := by ring
        _ ≤ _ := by gcongr; norm_num
    linarith
  have s0 : 0 ≤ q*f + (16.1 + g)*w := by positivity
  refine le_of_mul_le_mul_right ?_ D0
  calc _ ≤ _ := goal
    _ ≤ 2*E*((q*f + (16.1 + g)*w)*(1 - 1/2^30)) := by gcongr
    _ = (q*f + (16.1 + g)*w)*(2*E/(1 + y))*((1 + y)*(1 - 1/2^30)) := by field_simp
    _ ≤ _ := by gcongr

theorem real_flip (a : W) : real (fneg a) = -real a := by
  unfold real; rw [show val (fneg a) = -val a from neg_val a]; push_cast; ring

/-- The core at `-a`. -/
theorem core_flip {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e)) :
    Computed (-real a) e (core (fneg a)).1 (core (fneg a)).2 := by
  have c := computed (x := fneg a) (finite_neg fa) he
    (by rw [show val (fneg a) = -val a from neg_val a, Int.natAbs_neg]; exact h)
  rwa [real_flip] at c

/-- The scaled core. -/
theorem core_scaled {X : ℝ} {e : ℕ} {v : DF} {k : W} (C : Computed (-X) e v k) (X0 : 0 < X) :
    k.toInt ≤ 0 ∧ |realPair v*2^k.toInt - exp (-X)| ≤ (17 + 5*2^e)/2^48*exp (-X) ∧
      0 < real v.hi*2^k.toInt ∧ real v.hi*2^k.toInt ≤ 1.0001*exp (-X) := by
  obtain ⟨w1, w2, w3, w4⟩ := core_words C
  have q1 := tiny_error C.size
  have M := exp_pos (-X)
  have p0 : (0:ℝ) < 2^k.toInt := by positivity
  have back : exp (-X)*(2:ℝ)^(-k.toInt)*2^k.toInt = exp (-X) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  have near : |realPair v*2^k.toInt - exp (-X)| ≤ (17 + 5*2^e)/2^48*exp (-X) := by
    rw [show realPair v*(2:ℝ)^k.toInt - exp (-X) = (realPair v - exp (-X)*(2:ℝ)^(-k.toInt))*2^k.toInt by
      linear_combination back, abs_mul, abs_of_pos p0]
    calc _ ≤ (17 + 5*2^e)/2^48*(exp (-X)*(2:ℝ)^(-k.toInt))*2^k.toInt := by gcongr; exact C.err
      _ = _ := by rw [mul_assoc _ (exp (-X)*_), back]
  refine ⟨?_, near, by positivity, ?_⟩
  · by_contra n
    have a : (2:ℝ)^(-k.toInt) ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b : exp (-X) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have c : exp (-X)*(2:ℝ)^(-k.toInt) ≤ 1*2^(-1:ℤ) := by gcongr
    have := C.low
    norm_num at c this; linarith
  · have a := abs_le.mp near
    have b : real v.hi ≤ 1.00001*realPair v := by
      have := abs_le.mp w3
      have n : real v.hi/2^24 ≤ 0.000001*real v.hi := by
        rw [div_eq_mul_inv, mul_comm]; gcongr; norm_num
      linarith [this.1]
    have c : (17 + 5*2^e)/2^48*exp (-X) ≤ 0.00001*exp (-X) := by
      gcongr; exact q1.trans (by norm_num)
    calc _ ≤ 1.00001*realPair v*2^k.toInt := by gcongr
      _ = 1.00001*(realPair v*2^k.toInt) := by ring
      _ ≤ 1.00001*(1.00001*exp (-X)) := mul_le_mul_of_nonneg_left (by linarith [a.2]) (by norm_num)
      _ ≤ _ := by linarith

/-- **The computed value below 20.** -/
theorem middle_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e)) (X0 : 0 < real a)
    (X20 : real a ≤ 20) {f g : ℝ} (f1 : f ≤ 1) (f0 : 0 ≤ f)
    (hf : 1 - exp (-real a)*exp (-real a) ≤ f*(1 + exp (-real a)*exp (-real a)))
    (hg : 1.02 + 16.51*(exp (-real a)*exp (-real a)) ≤ g*(1 + exp (-real a)*exp (-real a))) (g1 : g ≤ 20) :
    ∃ V : ℝ, Rounds V (middle a) ∧
      |V - sech (real a)| ≤ ((17 + 5*2^e)*f + 16.1 + g)/2^48*sech (real a) := by
  have C := core_flip fa he h
  have q1 := tiny_error he
  rw [sech_exp]
  unfold middle
  generalize real a = X at *
  generalize core (fneg a) = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨w1, w2, w3, w4⟩ := core_words C
  obtain ⟨k0, near, hp0, hp⟩ := core_scaled C X0
  obtain ⟨pair, small, -, err, low, high⟩ := C
  have E1 : exp (-X) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have E0 := exp_pos (-X)
  have l := ln2_bounds
  -- The exponent is at least -30.
  have k30 : -30 ≤ k.toInt := by
    by_contra n
    have a1 : (2:ℝ)^(31:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have a2 : (2:ℝ)^(-29:ℤ) ≤ exp (-X) := by
      have : (2:ℝ)^(-29:ℤ) = exp (-(log 2*(29:ℕ))) := by
        rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, zpow_neg]; norm_cast
      rw [this]; apply exp_le_exp.mpr; push_cast; linarith [l.1]
    have : (2:ℝ)^(-29:ℤ)*2^(31:ℤ) ≤ 2.02 := le_trans (by gcongr) high
    norm_num at this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (-k.toInt).toNat = n := ⟨_, rfl⟩
  have rh : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  have rl : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
  have whole : realPair v = real v.hi + real v.lo := rfl
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 1/2^n := ⟨_, rfl⟩
  have cP : (P:ℝ) = 2^k.toInt := by
    rw [hP, show k.toInt = -(n:ℤ) by omega, zpow_neg, zpow_natCast]; push_cast; rw [one_div]
  have b1 : 97/100 ≤ Real32.rv v.hi := by
    have : ((97/100 : ℚ) : ℝ) ≤ (Real32.rv v.hi : ℚ) := by rw [rh]; push_cast; linarith
    exact_mod_cast this
  have b2 : Real32.rv v.hi ≤ 203/100 := by
    have : ((Real32.rv v.hi : ℚ) : ℝ) ≤ ((203/100 : ℚ) : ℝ) := by rw [rh]; push_cast; linarith
    exact_mod_cast this
  obtain ⟨dp, ds, dn⟩ := under_near (v := v) (k := k) pair k30 k0 b1 b2 (P := P) (by rw [hP, hn]; field_simp) (by
    have : ((Real32.rv v.hi*P : ℚ) : ℝ) ≤ ((101/100 : ℚ) : ℝ) := by
      rw [Rat.cast_mul, rh, cP]; push_cast; linarith
    exact_mod_cast this)
  obtain ⟨rp, rn⟩ := ratio_near (v := v) (k := k) pair dp ds b1 b2
  have dn := cast_within dn
  have rn := cast_within rn
  push_cast at dn rn
  rw [real_rv, real_rv, rh, rl, cP] at dn
  rw [real_rv, real_rv, real_rv, real_rv, rh, rl] at rn
  change |realPair (ratio v k)*realPair (under v k) - realPair v| ≤ _ at rn
  change |realPair (under v k) - (1 + realPair v*2^k.toInt*(realPair v*2^k.toInt))| ≤ _ at dn
  have p0 : (0:ℝ) < 2^k.toInt := by positivity
  have step : (2:ℝ)^(k + 1#32).toInt = 2^k.toInt*2 := by
    rw [toInt_succ (by omega) (by omega), zpow_add₀ (by norm_num), zpow_one]
  generalize ratio v k = t at *
  generalize realPair (under v k) = D at *
  have q0 : (0:ℝ) ≤ (17 + 5*2^e)/2^48 := by positivity
  have G1 := abs_le.mp near
  have qE : (17 + 5*2^e)/2^48*exp (-X) ≤ 1/2^38*1 := by gcongr
  have dn' : |D - (1 + realPair v*2^k.toInt*(realPair v*2^k.toInt))| ≤ (1.02 + 16.51*(exp (-X)*exp (-X)))/2^48 := by
    refine dn.trans ?_
    have : real v.hi*2^k.toInt*(real v.hi*2^k.toInt) ≤ 1.0001*exp (-X)*(1.0001*exp (-X)) := by gcongr
    have y0 : 0 ≤ exp (-X)*exp (-X) := by positivity
    gcongr ?_/2^48
    linarith
  have prod : |realPair t*2^k.toInt*2*D - 2*(realPair v*2^k.toInt)| ≤ 16.01/2^48*(2*exp (-X)) := by
    rw [show realPair t*2^k.toInt*2*D - 2*(realPair v*2^k.toInt) = 2*2^k.toInt*(realPair t*D - realPair v) by ring,
      abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2*2^k.toInt*(real v.hi/2^44) := by gcongr
      _ = 16/2^48*(2*(real v.hi*2^k.toInt)) := by ring
      _ ≤ 16/2^48*(2*(1.0001*exp (-X))) := by gcongr
      _ = 16*1.0001/2^48*(2*exp (-X)) := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨realPair t*2^k.toInt*2, ?_, (division_error E0 E1 q0 q1 near dn' prod f1 f0 hf hg g1).trans (le_of_eq ?_)⟩
  · rw [mul_assoc, ← step]
    -- The quotient is near 1.
    have d1 : 0.9 ≤ D ∧ D ≤ 2.1 := by
      have a1 := abs_le.mp dn'
      have a2 : exp (-X)*exp (-X) ≤ 1 := (mul_le_of_le_one_left E0.le E1).trans E1
      have n1 : (1.02 + 16.51*(exp (-X)*exp (-X)))/2^48 ≤ 0.001 := by
        calc (1.02 + 16.51*(exp (-X)*exp (-X)))/2^48 ≤ (1.02 + 16.51*1)/2^48 := by gcongr
          _ ≤ 0.001 := by norm_num
      have n2 : (1:ℝ)/2^38*1 ≤ 0.001 := by norm_num
      have G2 : realPair v*2^k.toInt ≤ 1.001 := by linarith [G1.2]
      have G0 : 0 ≤ realPair v*2^k.toInt := by
        have := abs_le.mp w3
        have n : real v.hi/2^24 ≤ real v.hi := div_le_self (by linarith) (by norm_num)
        have : 0 ≤ realPair v := by linarith [this.1]
        positivity
      have G3 : realPair v*2^k.toInt*(realPair v*2^k.toInt) ≤ 1.001*1.001 := by gcongr
      have G4 : 0 ≤ realPair v*2^k.toInt*(realPair v*2^k.toInt) := by positivity
      constructor <;> linarith [a1.1, a1.2]
    have v1 : 0.9 ≤ realPair t*D ∧ realPair t*D ≤ 2.1 := by
      have a1 := abs_le.mp rn
      have a2 := abs_le.mp w3
      have n1 : real v.hi/2^44 ≤ 0.001 := by
        calc real v.hi/2^44 ≤ 2.03/2^44 := by gcongr
          _ ≤ 0.001 := by norm_num
      have n2 : real v.hi/2^24 ≤ 0.001 := by
        calc real v.hi/2^24 ≤ 2.03/2^24 := by gcongr
          _ ≤ 0.001 := by norm_num
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have s1 : 0.1 ≤ realPair t := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_le.mp n).le (show 0 ≤ D by linarith)
      linarith [v1.1, d1.2]
    have s2 : realPair t ≤ 3 := by
      by_contra n
      have := mul_le_mul_of_nonneg_right (not_le.mp n).le (show 0 ≤ D by linarith)
      linarith [v1.2, d1.1]
    have s0 : 0 ≤ realPair t := by linarith
    exact scale_rounds rp (by rwa [abs_of_nonneg s0]) (by rw [abs_of_nonneg s0]; exact s2.trans (by norm_num))
      (by rw [toInt_succ (by omega) (by omega)]; omega)
  · ring

/-- **The computed value from 20 on**, where `e^-2a` is left out. -/
theorem tail_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e))
    (X20 : 20 ≤ real a) :
    ∃ V : ℝ, Rounds V (tail a) ∧ |V - sech (real a)| ≤ (17.01 + 5*2^e)/2^48*sech (real a) := by
  have C := core_flip fa he h
  have q1 := tiny_error he
  rw [sech_exp]
  unfold tail
  generalize real a = X at *
  generalize core (fneg a) = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨w1, w2, w3, w4⟩ := core_words C
  obtain ⟨k0, near, -, -⟩ := core_scaled C (by linarith)
  have E0 := exp_pos (-X)
  have l := ln2_bounds
  have y1 : exp (-X)*exp (-X) ≤ 1/2^57 := by
    have : (1:ℝ)/2^57 = exp (-(log 2*(57:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this, ← exp_add]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
  have p0 : (0:ℝ) < 2^k.toInt := by positivity
  have step : (2:ℝ)^(k + 1#32).toInt = 2^k.toInt*2 := by
    rw [toInt_succ (by omega) (by have := C.small; omega), zpow_add₀ (by norm_num), zpow_one]
  have q0 : (0:ℝ) ≤ (17 + 5*2^e)/2^48 := by positivity
  refine ⟨realPair v*2^k.toInt*2, ?_, ?_⟩
  · rw [mul_assoc, ← step]
    have a := abs_le.mp w3
    have n : real v.hi/2^24 ≤ 0.001 := by
      calc real v.hi/2^24 ≤ 2.03/2^24 := by gcongr
        _ ≤ 0.001 := by norm_num
    have s0 : 0 ≤ realPair v := by linarith [a.1]
    exact scale_rounds C.pair (by rw [abs_of_nonneg s0]; linarith [a.1])
      (by rw [abs_of_nonneg s0]; norm_num; linarith [a.2])
      (by rw [toInt_succ (by omega) (by have := C.small; omega)]; have := C.small; omega)
  · generalize realPair v*(2:ℝ)^k.toInt = G at *
    have fine : ((17:ℝ) + 5*2^e)/2^48 + 2*(1/2^57) ≤ (17.01 + 5*2^e)/2^48 := by
      have : (2:ℝ)*(1/2^57) ≤ 0.01/2^48 := by norm_num
      calc _ ≤ ((17:ℝ) + 5*2^e)/2^48 + 0.01/2^48 := add_le_add_right this _
        _ = _ := by ring
    have t := q1.trans (show (1:ℝ)/2^38 ≤ 1 by norm_num)
    generalize ((17:ℝ) + 5*2^e)/2^48 = q at *
    generalize exp (-X) = E at *
    obtain ⟨y, hy⟩ : ∃ y, y = E*E := ⟨_, rfl⟩
    rw [← hy] at y1 ⊢
    have y0 : 0 < y := by rw [hy]; positivity
    have e : G*2 - 2*E/(1 + y) = (2*(G - E)*(1 + y) + 2*E*y)/(1 + y) := by field_simp; ring
    rw [e, abs_div, abs_of_pos (show 0 < 1 + y by linarith), ← mul_div_assoc]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 + y by linarith), abs_of_pos (show (0:ℝ) < 2 by norm_num),
      abs_of_pos (show 0 < 2*E*y by positivity)]
    have k : q*y ≤ 1*y := by gcongr
    calc _ ≤ 2*(q*E)*(1 + y) + 2*E*y := by gcongr
      _ = (q + (q*y + y))*(2*E) := by ring
      _ ≤ (q + 2*(1/2^57))*(2*E) := by gcongr; linarith
      _ ≤ _ := by gcongr

/-! The binades. -/

/-- `sech` lies in the binade that a span names. -/
theorem binade_range {r : Sech.Span} {s : ℤ} {X : ℝ} (hX : X*2^r.g = s) (ok : r.ok = true)
    (sz : small r.lo r.hi (r.g+1) = true) (wide : r.free = false → 18 ≤ r.g) (lo0 : 0 ≤ r.lo) (lo : r.lo ≤ s) (hi : s < r.hi)
    (big : r.free = true → 16 ≤ X) (c : ℤ) (_ : 0 ≤ c) (inside : Inside (X - (2*c+1)*(log 2/64))) :
    2^r.binade c*(1 - 1/2^26 + 1/2^30) ≤ sech X ∧ sech X ≤ 2^r.binade c*(2*(1 + 1/2^26 - 1/2^30)) := by
  unfold Sech.Span.ok at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  unfold Sech.Span.binade
  by_cases free : r.free = true
  · -- The binade of a cell.
    rw [free, cond_t, zpow_neg]
    have x16 := big free
    clear ok sz
    obtain ⟨f1, f2⟩ := fraction_range inside
    have s := exp_split c X
    have inv := inverse_exp X
    have M := exp_pos (-X)
    have P0 : (0:ℝ) < 2^(c/32) := by positivity
    have y1 : exp (-X)*exp (-X) ≤ 1/2^40 := by
      have l := ln2_bounds
      have : (1:ℝ)/2^40 = exp (-(log 2*(40:ℕ))) := by
        rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
      rw [this, ← exp_add]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
    rw [sech_exp]
    rw [s] at inv
    generalize exp (-X) = E at *
    generalize fraction c X = f at *
    generalize (2:ℝ)^(c/32) = P at *
    have f0 : 0 < f := by have : (1:ℝ)/2^28 < 1 := by norm_num
                          linarith
    have eE : E = P⁻¹*(1/f) := by field_simp; linarith
    have y0 : 0 < E*E := by positivity
    have g1 : 1 - 1/2^27 ≤ 2*(1/f) := by
      rw [mul_one_div, le_div_iff₀ f0]
      calc (1 - 1/2^27)*f ≤ (1 - 1/2^27)*(2*(1 + 1/2^27)) := by gcongr
        _ ≤ 2 := by norm_num
    have g2 : 2*(1/f) ≤ 2*(1 + 1/2^26 - 1/2^30) := by
      rw [mul_one_div, div_le_iff₀ f0]
      calc (2:ℝ) ≤ 2*(1 + 1/2^26 - 1/2^30)*(1 - 1/2^28) := by norm_num
        _ ≤ _ := by gcongr
    have Q0 : 0 < P⁻¹ := by positivity
    constructor
    · rw [le_div_iff₀ (by positivity)]
      calc P⁻¹*(1 - 1/2^26 + 1/2^30)*(1 + E*E) ≤ P⁻¹*(1 - 1/2^26 + 1/2^30)*(1 + 1/2^40) := by gcongr
        _ = P⁻¹*((1 - 1/2^26 + 1/2^30)*(1 + 1/2^40)) := by ring
        _ ≤ P⁻¹*(1 - 1/2^27) := by gcongr ?_*?_; norm_num
        _ ≤ P⁻¹*(2*(1/f)) := by gcongr
        _ = 2*(P⁻¹*(1/f)) := by ring
        _ = 2*E := by rw [← eE]
    · calc 2*E/(1 + E*E) ≤ 2*E := div_le_self (by positivity) (by linarith)
        _ = P⁻¹*(2*(1/f)) := by nth_rw 1 [eE]; ring
        _ ≤ _ := by gcongr
  · obtain ⟨a, b⟩ := ok.2.resolve_left free
    rw [Bool.not_eq_true] at free
    rw [free, cond_f]
    have sz := of_decide_eq_true sz
    have g18 := wide free
    have L0 : (0:ℝ) ≤ (r.lo:ℝ)/2^r.g := by
      have : (0:ℝ) ≤ r.lo := by exact_mod_cast lo0
      positivity
    obtain ⟨-, m1, m2⟩ := range_of_ends hX lo hi a b (end_bound sz.1 g18) (end_bound sz.2.1 g18) (climb false L0)
    rw [zpow_neg] at m1 m2
    have P0 : (0:ℝ) < 2^r.K := by positivity
    rw [sech_mix]
    generalize (2:ℝ)^r.K = P at *
    generalize mixAt ⟨1, 1, 0⟩ X = m at *
    have n1 : (0:ℝ) < 1 - 1/2^27 := by norm_num
    have m0 : 0 < m := lt_of_lt_of_le (by positivity) m1
    have PQ : P*P⁻¹ = 1 := mul_inv_cancel₀ P0.ne'
    constructor
    · rw [le_div_iff₀ m0]
      have n2 : (0:ℝ) < 1 - 1/2^26 + 1/2^30 := by norm_num
      calc P*(1 - 1/2^26 + 1/2^30)*m ≤ P*(1 - 1/2^26 + 1/2^30)*(P⁻¹*(2*(1 + 1/2^27) + 1/2^40)) := by gcongr
        _ = P*P⁻¹*((1 - 1/2^26 + 1/2^30)*(2*(1 + 1/2^27) + 1/2^40)) := by ring
        _ ≤ 2 := by rw [PQ]; norm_num
    · rw [div_le_iff₀ m0]
      have n2 : (0:ℝ) < 1 + 1/2^26 - 1/2^30 := by norm_num
      calc (2:ℝ) ≤ P*P⁻¹*((2*(1 + 1/2^26 - 1/2^30))*(1 - 1/2^27)) := by rw [PQ]; norm_num
        _ = P*(2*(1 + 1/2^26 - 1/2^30))*(P⁻¹*(1 - 1/2^27)) := by ring
        _ ≤ _ := by gcongr

/-- `e^-2X` below. -/
theorem square_low {X t : ℝ} (h : 2*X ≤ t) (t16 : t ≤ 16) : (1 - t/16)^16 ≤ exp (-X)*exp (-X) := by
  have a := add_one_le_exp (-(t/16))
  calc (1 - t/16)^16 ≤ exp (-(t/16))^16 := by gcongr <;> linarith
    _ = exp (-t) := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    _ ≤ exp (-X + -X) := exp_le_exp.mpr (by linarith)
    _ = _ := exp_add _ _

/-- `e^-2X` above. -/
theorem square_high {X : ℝ} {n : ℕ} (h : (n:ℝ) ≤ 2*X) : exp (-X)*exp (-X) ≤ 1/2.5^n := by
  have q := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
  have e1 : (2.5:ℝ) ≤ exp 1 := by norm_num at q ⊢; linarith
  have g : (2.5:ℝ)^n ≤ exp (2*X) := by
    calc (2.5:ℝ)^n ≤ (exp 1)^n := by gcongr
      _ = exp (n*1) := (exp_natCast_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  rw [← exp_add, le_div_iff₀ (by positivity)]
  calc _ ≤ exp (-X + -X)*exp (2*X) := by gcongr
    _ = 1 := by rw [← exp_add, show -X + -X + 2*X = 0 by ring, exp_zero]

/-- The two branches, by the value of the input. -/
theorem outcome_cases {a : W} (fa : finite a) :
    (20 ≤ real a → outcome a = tail a) ∧ (real a < 20 → outcome a = middle a) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have f20 : finite (0x41a00000#32 : W) := by unfold finite; decide
  have v : (val (0x41a00000#32 : W) : ℝ) = 20*2^149 := by
    rw [show val (0x41a00000#32 : W) = 20*2^149 by decide +kernel]; norm_num
  have r : (val a : ℝ) = real a*2^149 := by unfold real; field_simp
  unfold outcome
  constructor <;> intro h
  · rw [(fle_iff f20 fa).mpr (by
      have : (val (0x41a00000#32 : W) : ℝ) ≤ val a := by rw [v, r]; gcongr
      exact_mod_cast this), cond_t]
  · rw [fle_false f20 fa (by
      have : (val a : ℝ) < val (0x41a00000#32 : W) := by rw [v, r]; gcongr
      exact_mod_cast this), cond_f]

/-- **Every magnitude with an ordinary result.** -/
theorem ordinary_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x39000000 ≤ a.toNat)
    (h2 : a.toNat < 0x42d40000) (soft : a ∉ hardWords) : Nearest (sech (real a)) (outcome a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low] at hg hs
  have spos : 0 ≤ s := by omega
  have g1 : 17 ≤ g := by omega
  have g2 : g ≤ 36 := by omega
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have pos : 0 < real a := by
    by_contra m
    have : real a*2^g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) G.le
    rw [hX] at this
    have : s ≤ 0 := by exact_mod_cast this
    omega
  rw [abs_of_pos pos] at Z1 Z2
  have x128 : real a ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ G]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span (s := s) g1 g2 (by omega) (by unfold last; split <;> omega)
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  unfold spanFits at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨hr, hn⟩, hfree⟩, rlo'⟩, ok⟩, sz⟩ := fit
  have sound : r.sound = true := by
    unfold Sech.Span.ok at ok; simp only [Bool.and_eq_true] at ok; exact ok.1.1
  subst rg
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · exact nearest_of_over hX (by rwa [abs_of_pos pos]) (point_sound w soft (of_pointRange points sk rlo rhi))
  have step : (r.step:ℝ)*s/2^80 = real a := by
    unfold Sech.Span.step
    rw [← hX, show (2:ℝ)^80 = 2^(80-r.g)*2^r.g by rw [← pow_add]; congr 1; omega]
    push_cast; field_simp
  have size (n : ℕ) (h : 24 + (149-r.g) ≤ n) : (val a).natAbs ≤ 2^n := size_bound e (by omega) h
  -- From the error of the computed value.
  have go {V B : ℝ} (N : Rounds V (outcome a)) (err : |V - sech (real a)| ≤ B/2^48*sech (real a)) (B1 : B ≤ 800)
      (room : 2^7/2^r.n + 0.79 + B < 0.988*((4*rate r.g : ℕ) : ℝ)/4) : Nearest (sech (real a)) (outcome a) := by
    have S0 := sech_pos (real a)
    have small : B/2^48 ≤ 1/2^32 := by
      calc _ ≤ (800:ℝ)/2^48 := by gcongr
        _ ≤ _ := by norm_num
    have V0 : 0 < V := by
      have a1 := abs_le.mp err
      have : B/2^48*sech (real a) ≤ 1/2^32*sech (real a) := by gcongr
      norm_num at this; linarith [a1.1]
    refine span_nearest pos x128 (by rw [hn]; split <;> omega) (by rw [hr]; have := rate_pos r.g; omega) sound swept rlo rhi sk
      step (binade_range hX ok sz (fun f => ?_) (by omega) rlo rhi (fun f => ?_)) err small ?_ (plain V0 N)
    · rw [hfree, decide_eq_false_iff_not] at f; omega
    · rw [hfree, decide_eq_true_eq] at f
      refine le_trans ?_ Z1
      rw [le_div_iff₀ G]
      calc (16:ℝ)*2^r.g ≤ 16*2^19 := by gcongr; norm_num
        _ = _ := by norm_num
    · rw [hr]
      calc (2^7/2^r.n + 0.79)/2^48 + B/2^48 = (2^7/2^r.n + 0.79 + B)/2^48 := by ring
        _ < 0.988*((4*rate r.g : ℕ) : ℝ)/4/2^48 := by gcongr
        _ = _ := by ring
  have y0 : 0 < exp (-real a)*exp (-real a) := by positivity
  have mid {e : ℕ} {f h : ℝ} (he : e ≤ 7) (sz : 24 + (149-r.g) ≤ 149+e) (x20 : real a < 20) (f1 : f ≤ 1) (f0 : 0 ≤ f)
      (hf : 1 - exp (-real a)*exp (-real a) ≤ f*(1 + exp (-real a)*exp (-real a)))
      (hh : 1.02 + 16.51*(exp (-real a)*exp (-real a)) ≤ h*(1 + exp (-real a)*exp (-real a))) (h1 : h ≤ 20)
      (room : 2^7/2^r.n + 0.79 + ((17 + 5*2^e)*f + 16.1 + h) < 0.988*((4*rate r.g : ℕ) : ℝ)/4) :
      Nearest (sech (real a)) (outcome a) := by
    obtain ⟨V, N, err⟩ := middle_value fa he (size _ sz) pos x20.le f1 f0 hf hh h1
    refine go (by rw [(outcome_cases fa).2 x20]; exact N) err ?_ room
    have : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
    calc (17 + 5*2^e)*f + 16.1 + h ≤ (17 + 5*2^7)*1 + 16.1 + 20 := by gcongr
      _ ≤ 800 := by norm_num
  have far {e : ℕ} (he : e ≤ 7) (sz : 24 + (149-r.g) ≤ 149+e) (x20 : 20 ≤ real a)
      (room : 2^7/2^r.n + 0.79 + (17.01 + 5*2^e) < 0.988*((4*rate r.g : ℕ) : ℝ)/4) :
      Nearest (sech (real a)) (outcome a) := by
    obtain ⟨V, N, err⟩ := tail_value fa he (size _ sz) x20
    refine go (by rw [(outcome_cases fa).1 x20]; exact N) err ?_ room
    have : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
    calc 17.01 + 5*(2:ℝ)^e ≤ 17.01 + 5*2^7 := by gcongr
      _ ≤ 800 := by norm_num
  clear go points swept size
  by_cases g26 : 26 ≤ r.g
  · have x1 : real a ≤ 1/4 := by
      refine Z2.trans ?_
      rw [div_le_iff₀ G]
      calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
        _ ≤ _ := by gcongr; norm_num
    have y1 := square_low (X := real a) (t := 1/2) (by linarith) (by norm_num)
    have y2 := square_high (X := real a) (n := 0) (by push_cast; linarith)
    norm_num at y1 y2
    refine mid (e := 0) (f := 0.262) (h := 8.77) (by norm_num) (by omega) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) ?_
    rw [hn, rate_top g26, ite_eq_right (by omega)]; norm_num
  rcases (by omega : r.g = 25 ∨ r.g = 24 ∨ r.g = 23 ∨ r.g = 22 ∨ r.g = 21 ∨ r.g = 20 ∨ r.g = 19 ∨ r.g = 18 ∨ r.g = 17) with
    c | c | c | c | c | c | c | c | c <;> rw [c] at Z1 Z2 hn mid far <;> norm_num at Z1 Z2 hn <;> rw [hn] at mid far
  · have y1 := square_low (X := real a) (t := 1) (by linarith) (by norm_num)
    have y2 : exp (-real a)*exp (-real a) ≤ 1/1.5 := by
      have q := add_one_le_exp (2*real a)
      have i : exp (2*real a)*(exp (-real a)*exp (-real a)) = 1 := by
        rw [← exp_add, ← exp_add, show 2*real a + (-real a + -real a) = 0 by ring, exp_zero]
      rw [le_div_iff₀ (by norm_num)]
      have : 1.5*(exp (-real a)*exp (-real a)) ≤ exp (2*real a)*(exp (-real a)*exp (-real a)) := by
        gcongr; norm_num; linarith
      linarith
    norm_num at y1 y2
    exact mid (e := 0) (f := 0.476) (h := 7.23) (by norm_num) (by omega) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [rate])
  · have y1 := square_low (X := real a) (t := 2) (by linarith) (by norm_num)
    have y2 := square_high (X := real a) (n := 1) (by push_cast; linarith)
    norm_num at y1 y2
    exact mid (e := 0) (f := 0.79) (h := 5.45) (by norm_num) (by omega) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [rate])
  · have y2 := square_high (X := real a) (n := 2) (by push_cast; linarith)
    norm_num at y2
    exact mid (e := 1) (f := 1) (h := 3.16) (by norm_num) (by omega) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [rate])
  · have y2 := square_high (X := real a) (n := 4) (by push_cast; linarith)
    norm_num at y2
    exact mid (e := 2) (f := 1) (h := 1.41) (by norm_num) (by omega) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [rate])
  · have y2 := square_high (X := real a) (n := 4) (by push_cast; linarith)
    norm_num at y2
    exact mid (e := 3) (f := 1) (h := 1.41) (by norm_num) (by omega) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [rate])
  · have y2 := square_high (X := real a) (n := 4) (by push_cast; linarith)
    norm_num at y2
    exact mid (e := 4) (f := 1) (h := 1.41) (by norm_num) (by omega) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [rate])
  · have y2 := square_high (X := real a) (n := 4) (by push_cast; linarith)
    norm_num at y2
    rcases lt_or_ge (real a) 20 with x | x
    · exact mid (e := 5) (f := 1) (h := 1.41) (by norm_num) (by omega) x (by norm_num) (by norm_num)
        (by linarith) (by linarith) (by norm_num) (by norm_num [rate])
    · exact far (e := 5) (by norm_num) (by omega) x (by norm_num [rate])
  · exact far (e := 6) (by norm_num) (by omega) (by linarith) (by norm_num [rate])
  · exact far (e := 7) (by norm_num) (by omega) (by linarith) (by norm_num [rate])

/-- `|x| < 2^-13`: the result is 1. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x39000000) : Nearest (sech (real x)) 0x3f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have up : (val x).natAbs < 2^136 := by
    rw [(val_code x).1, show 2^136 = value F.n 0x39000000 by decide +kernel]
    by_contra m
    have := value_le.mp (not_lt.mp m); omega
  have x1 : |real x| ≤ 1/2^13 := by
    unfold real
    rw [abs_div, abs_of_pos T, div_le_iff₀ T, ← Int.cast_abs, ← Nat.cast_natAbs]
    have : ((val x).natAbs : ℝ) ≤ ((2^136 : ℕ) : ℝ) := by exact_mod_cast up.le
    refine this.trans ?_
    norm_num
  -- Both exponentials are near 1.
  have b1 := exp_bound (x1.trans (by norm_num)) (show 0 < 2 by norm_num)
  have b2 := exp_bound (x := -real x) (by rw [abs_neg]; exact x1.trans (by norm_num)) (show 0 < 2 by norm_num)
  have sq : |real x|^2 ≤ (1/2^13)^2 := by gcongr
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  have b1 := abs_le.mp b1
  have b2 := abs_le.mp b2
  norm_num at b1 b2 sq
  have up : cosh (real x) ≤ 1 + 1/2^26 := by rw [cosh_eq]; norm_num; linarith [b1.2, b2.2]
  have dn : 1 ≤ cosh (real x) := by
    rw [cosh_eq]; linarith [add_one_le_exp (real x), add_one_le_exp (-real x)]
  unfold sech
  refine nearest_one ?_ ?_
  · rw [lt_div_iff₀ (by linarith)]
    calc (1 - 1/2^25)*cosh (real x) ≤ (1 - 1/2^25)*(1 + 1/2^26) := by gcongr
      _ < 1 := by norm_num
  · calc 1/cosh (real x) ≤ 1 := by rw [div_le_one (by linarith)]; exact dn
      _ < _ := by norm_num

/-- `a ≥ 106`: the result is 0. -/
theorem high_rounds {a : W} (h : 0x42d40000 ≤ a.toNat) (h' : a.toNat < 2^31) : Nearest (sech (real a)) 0#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 106*2^149 ≤ val a := by
    have c := (val_code a).1
    have d := (val_code a).2.1 h'
    have : value F.n 0x42d40000 ≤ value F.n (a.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42d40000 = 106*2^149 by decide +kernel, ← c] at this
    omega
  have X : (106 : ℝ) ≤ real a := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((106*2^149 : ℤ) : ℝ) ≤ (val a : ℝ) := by exact_mod_cast v
    rwa [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat] at this
  have l := ln2_bounds
  have e : exp (-real a) ≤ 1/2^151 := by
    have : (1:ℝ)/2^151 = exp (-(log 2*(151:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_le_exp.mpr; push_cast; linarith [l.2]
  have E0 := exp_pos (-real a)
  refine nearest_zero ?_
  rw [sech_exp]
  calc _ ≤ 2*exp (-real a) := div_le_self (by positivity) (by linarith [mul_pos E0 E0])
    _ ≤ 2*(1/2^151) := by gcongr
    _ = _ := by norm_num

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Nearest (sech (real (x &&& 0x7fffffff#32))) (as_if_sechf_cr x) := by
  have ok := List.all_eq_true.mp entries_ok x h
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g17, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨-, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have x128 : |real (x &&& 0x7fffffff#32)| ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  exact nearest_of_over hX x128 b

theorem sech_abs (X : ℝ) : sech |X| = sech X := by unfold sech; rw [cosh_abs]

end AsIfReal.Sech

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.Sech AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Sech

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- **`as_if_sechf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to `1/cosh x`, ties to even, with gradual underflow to zero. -/
theorem sechf_correct {x : BitVec 32} (fx : finite x) : Nearest (1/cosh (real x)) (as_if_sechf_cr x) := by
  have f := Exp.fields fx
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  change Nearest (sech (real x)) _
  by_cases tiny : x.toNat % 2^31 < 0x39000000
  · rw [of_number (by omega), of_tiny (by omega)]; exact tiny_rounds tiny
  rw [← sech_abs, ← ra]
  by_cases high : 0x42d40000 ≤ x.toNat % 2^31
  · rw [of_number (by omega), of_high (by omega) (by omega)]; exact high_rounds (by omega) (by omega)
  by_cases hard : x ∈ hardWords
  · exact hard_rounds hard
  · rw [of_number (by omega), ordinary (by omega) (by omega) hard]
    exact ordinary_rounds fa (by omega) (by omega) (by omega) fun h => hard (hard_both h)

/-- The remaining inputs: both infinities give `+0`, and a NaN gives a NaN. -/
theorem sechf_special : as_if_sechf_cr 0x7f800000#32 = 0#32 ∧ as_if_sechf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_sechf_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · rw [of_number (by decide)]; exact of_infinity _ _
  · rw [of_number (by decide)]; exact of_infinity _ _
  rw [Sech.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
