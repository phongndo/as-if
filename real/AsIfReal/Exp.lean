import AsIfReal.ExpCore
import AsIf.MathCore.ExpTableRuns

/-!
**The C function `as_if_expf_cr` rounds `e^x` correctly for every binary32 input.**

The kernel sweeps in `AsIf.MathCore.ExpGridSweep*` separate a Taylor polynomial on each cell from
every midpoint by more than the error of the core. This module bounds the distance between those
polynomials and the real function. The lemmas about cells hold for any base.
-/

namespace AsIfReal
open AsIf AsIf.Exp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
open AsIf.Exp2 (entry between between_sound)

set_option maxRecDepth 10000
-- This linter unfolds the types of variables, and fails on powers like `2^1700`.
set_option linter.constructorNameAsVariable false

theorem pow_split {a b c : ℕ} (h : c = a + b) : (2:ℝ)^c = 2^a*2^b := by rw [h, pow_add]

theorem units_real (e : ℕ) : ((units e : ℤ) : ℝ) = 3628800*2^e := by unfold units; push_cast; rfl

/-! The exponential from the centre of a cell. -/

/-- `exp X / 2^(c/32)`: a power of `2^(1/64)` times the exponential of the distance from the centre
of cell `c`. -/
noncomputable def fraction (c : ℤ) (X : ℝ) : ℝ :=
  (2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64)*exp (X - (2*c+1)*(log 2/64))

theorem exp_split (c : ℤ) (X : ℝ) : exp X = (2:ℝ)^(c/32)*fraction c X := by
  have e : (c:ℝ) = 32*((c/32 : ℤ) : ℝ) + ((c%32).toNat : ℝ) := by
    exact_mod_cast (by omega : c = 32*(c/32) + ((c%32).toNat : ℤ))
  unfold fraction
  rw [← rpow_intCast, rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num), ← exp_add,
    ← exp_add]
  congr 1
  push_cast
  rw [e]; ring

/-- The offset from the centre is at most half a cell. -/
def Inside (d : ℝ) : Prop := |d| ≤ log 2/64 + 1/2^29

theorem inside_bound {d : ℝ} (h : Inside d) : |d| ≤ 0.010832 := by
  have := ln2_bounds.2
  have n : (0.6932:ℝ)/64 + 1/2^29 ≤ 0.010832 := by norm_num
  unfold Inside at h; linarith

theorem exp_inside {d : ℝ} (h : Inside d) : 0.989 ≤ exp d ∧ exp d ≤ 1.0111 := by
  have b := abs_le.mp (inside_bound h)
  constructor
  · linarith [add_one_le_exp d]
  · have a := add_one_le_exp (-d)
    have e : exp d*exp (-d) = 1 := by rw [← exp_add]; simp
    have p := exp_pos d
    have c : exp d*0.989168 ≤ 1 := by rw [← e]; gcongr; linarith
    linarith

theorem fraction_range {c : ℤ} {X : ℝ} (h : Inside (X - (2*c+1)*(log 2/64))) :
    1 - 1/2^28 ≤ fraction c X ∧ fraction c X ≤ 2*(1 + 1/2^27) := by
  have j : (c%32).toNat ≤ 31 := by omega
  have j : (((c%32).toNat : ℕ) : ℝ) ≤ 31 := by exact_mod_cast j
  have j0 : (0:ℝ) ≤ (((c%32).toNat : ℕ) : ℝ) := by positivity
  have l := ln2_bounds
  unfold fraction Inside at *
  generalize X - (2*c+1)*(log 2/64) = d at *
  have h := abs_le.mp h
  rw [rpow_def_of_pos (by norm_num), ← exp_add]
  push_cast
  generalize (((c%32).toNat : ℕ) : ℝ) = J at *
  constructor
  · have : -(1/2^29) ≤ log 2*((2*J+1)/64) + d := by nlinarith [mul_nonneg (show 0 ≤ log 2 by linarith [l.1]) j0]
    have n : (1:ℝ) - 1/2^28 ≤ -(1/2^29) + 1 := by norm_num
    linarith [add_one_le_exp (log 2*((2*J+1)/64) + d)]
  · have a : log 2*((2*J+1)/64) + d ≤ log 2 + 1/2^29 := by
      nlinarith [mul_le_mul_of_nonneg_left j (show 0 ≤ log 2 by linarith)]
    have b : exp ((1:ℝ)/2^29) ≤ 1 + 1/2^27 := by
      have := abs_le.mp (abs_exp_sub_one_le (show |(1:ℝ)/2^29| ≤ 1 by rw [abs_of_pos] <;> norm_num))
      rw [abs_of_pos (show (0:ℝ) < 1/2^29 by positivity)] at this
      have n : (2:ℝ)*(1/2^29) ≤ 1/2^27 := by norm_num
      linarith [this.2]
    calc _ ≤ exp (log 2 + 1/2^29) := exp_le_exp.mpr a
      _ = 2*exp (1/2^29) := by rw [exp_add, exp_log (by norm_num)]
      _ ≤ _ := by gcongr

/-! The two polynomials. -/

set_option exponentiation.threshold 600 in
theorem taylor_near {Y : ℤ} {d : ℝ} (hd : d = Y/2^80) (h : |d| ≤ 0.010832) :
    |(Poly.eval taylor Y : ℝ)/2^448 - exp d| ≤ 0.738/2^48 := by
  have e : (Poly.eval taylor Y : ℝ)/2^448 = 1 + d + d^2/2 + 46912496118443/2^48*d^3 +
      11728124029611/2^48*d^4 + 2345624805922/2^48*d^5 := by
    rw [hd]; simp only [taylor, Poly.eval]; push_cast; field_simp; ring
  have b := exp_bound (h.trans (by norm_num)) (show 0 < 6 by norm_num)
  have t : |d|^6*((Nat.succ 6 : ℕ)/((Nat.factorial 6 : ℕ)*(6:ℕ)) : ℝ) ≤ 0.7375/2^48 := by
    calc _ ≤ (0.010832:ℝ)^6*((Nat.succ 6 : ℕ)/((Nat.factorial 6 : ℕ)*(6:ℕ)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have s : ∑ m ∈ Finset.range 6, d^m/(m.factorial : ℝ) = 1 + d + d^2/2 + d^3/6 + d^4/24 + d^5/120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s] at b
  have b := b.trans t
  have pw (i : ℕ) (hi : 3 ≤ i) : |d^i| ≤ 0.00001 := by
    rw [abs_pow]
    calc |d|^i ≤ |d|^3 := pow_le_pow_of_le_one (abs_nonneg _) (h.trans (by norm_num)) hi
      _ ≤ 0.010832^3 := by gcongr
      _ ≤ _ := by norm_num
  have term {a b : ℝ} (i : ℕ) (hi : 3 ≤ i) (n : |a - b| ≤ 1/2^48) : |a*d^i - b*d^i| ≤ 0.00001/2^48 := by
    rw [← sub_mul, abs_mul]
    calc |a - b| * |d^i| ≤ 1/2^48*0.00001 := by gcongr; exact pw i hi
      _ = _ := by ring
  have t3 := term 3 (by norm_num) (a := 46912496118443/2^48) (b := 1/6) (by norm_num [abs_le])
  have t4 := term 4 (by norm_num) (a := 11728124029611/2^48) (b := 1/24) (by norm_num [abs_le])
  have t5 := term 5 (by norm_num) (a := 2345624805922/2^48) (b := 1/120) (by norm_num [abs_le])
  rw [e]
  rw [abs_le] at *
  constructor <;> linarith [b.1, b.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

set_option exponentiation.threshold 4000 in
theorem fine_near {D : ℤ} {d : ℝ} (hd : d = D/2^160) (h : |d| ≤ 0.011) :
    |(Poly.eval fine D : ℝ)/(3628800*2^1600) - exp d| ≤ 1/2^94 := by
  have e : (Poly.eval fine D : ℝ)/(3628800*2^1600) = ∑ m ∈ Finset.range 11, d^m/(m.factorial : ℝ) := by
    rw [hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, fine, Poly.eval]
    push_cast; field_simp; ring
  have b := exp_bound (h.trans (by norm_num)) (show 0 < 11 by norm_num)
  have t : |d|^11*((Nat.succ 11 : ℕ)/((Nat.factorial 11 : ℕ)*(11:ℕ)) : ℝ) ≤ 1/2^94 := by
    calc _ ≤ (0.011:ℝ)^11*((Nat.succ 11 : ℕ)/((Nat.factorial 11 : ℕ)*(11:ℕ)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  rw [e, abs_sub_comm]
  exact b.trans t

theorem join_near {a b c r s t : ℝ} (h1 : |a - b| ≤ r) (h2 : |c - b| ≤ s) (n : r + s ≤ t) :
    |a - c| ≤ t := by
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Two exponentials of close arguments. -/
theorem exp_close {a b e : ℝ} (hb : Inside b) (h : |a - b| ≤ e) (he : e ≤ 1) :
    |exp b - exp a| ≤ 2.0222*e := by
  have t := abs_exp_sub_one_le (h.trans he)
  have s := exp_inside hb
  rw [show exp b - exp a = -(exp b*(exp (a-b) - 1)) by rw [mul_sub, ← exp_add]; ring_nf, abs_neg,
    abs_mul, abs_of_pos (exp_pos _)]
  calc exp b*|exp (a-b) - 1| ≤ 1.0111*(2*e) := by
        gcongr
        · exact s.2
        · linarith
    _ = _ := by ring

/-- The table entry of a cell. -/
theorem lead_near (c : ℤ) : |(2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64) -
      (entry (2*(c%32).toNat+1) : ℝ)/2^100| ≤ 1/2^100 ∧
    1 ≤ (entry (2*(c%32).toNat+1) : ℝ)/2^100 ∧ (entry (2*(c%32).toNat+1) : ℝ)/2^100 ≤ 2 := by
  have j : 2*(c%32).toNat+1 < 64 := by omega
  have s := Exp2.entry_size j
  refine ⟨entry_near j, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast s.1
  · have : (129:ℝ)*entry (2*(c%32).toNat+1) ≤ 256*2^100 := by exact_mod_cast s.2.2
    rw [div_le_iff₀ (by positivity)]
    linarith [show (0:ℝ) < 2^100 by positivity]

/-- The product of an entry and a polynomial against `fraction`. -/
theorem fraction_near {c : ℤ} {X T e : ℝ} (h : Inside (X - (2*c+1)*(log 2/64))) (e0 : 1/2^95 ≤ e)
    (near : |T - exp (X - (2*c+1)*(log 2/64))| ≤ e) :
    |fraction c X - (entry (2*(c%32).toNat+1) : ℝ)/2^100*T| ≤
      (entry (2*(c%32).toNat+1) : ℝ)/2^100*(1.1*e) := by
  obtain ⟨l1, l2, l3⟩ := lead_near c
  unfold fraction
  generalize X - (2*c+1)*(log 2/64) = d at *
  generalize (2:ℝ)^(((2*(c%32).toNat+1 : ℕ) : ℝ)/64) = A at *
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = E at *
  have s := exp_inside h
  generalize exp d = B at *
  have B0 : 0 ≤ B := by linarith [s.1]
  calc |A*B - E*T| = |(A - E)*B + E*(B - T)| := by congr 1; ring
    _ ≤ |A - E| * B + E * |T - B| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg B0, abs_of_nonneg (by linarith : 0 ≤ E), abs_sub_comm B T]
    _ ≤ 1/2^100*1.0111 + E*e := by gcongr; exact s.2
    _ ≤ _ := by
      have n : (1:ℝ)/2^100*1.0111 ≤ 0.1*(1/2^95) := by norm_num
      have m : (1:ℝ)*(0.1*(1/2^95)) ≤ E*(0.1*e) := by gcongr
      linarith

/-! Both checks put the computed value and the exact one on the same side of every midpoint. -/

theorem half_eq (K : ℤ) : half K = (2:ℝ)^gapOf K/2^548 := by
  unfold half
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_cast

/-- **From a sweep.** `U` is the computed value within the error of the core. -/
theorem sides_of_clear {c Y : ℤ} {e : ℕ} {X U : ℝ} (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hY : |(Y:ℝ)/2^80| ≤ 0.010832) (near : |(Y:ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56)
    (far : ∀ z : ℤ, z % 2 = 1 → entry (2*(c%32).toNat+1)*((76 + 21*2^e)*2^398) ≤
      ((entry (2*(c%32).toNat+1) : ℤ)*Poly.eval taylor Y - z*2^gapOf (c/32)).natAbs)
    (err : |U - fraction c X| ≤ (17 + 5*2^e)/2^48*fraction c X) (z : ℤ) (hz : z % 2 = 1) :
    SameSide U (fraction c X) (z*half (c/32)) z := by
  have Tn := taylor_near rfl hY
  have C := exp_close inside near (by norm_num)
  have both : |(Poly.eval taylor Y : ℝ)/2^448 - exp (X - (2*c+1)*(log 2/64))| ≤ 0.75/2^48 :=
    join_near Tn C (by norm_num)
  have F := fraction_near inside (by norm_num) both
  have far := far z hz
  have far : (entry (2*(c%32).toNat+1) : ℝ)*((76 + 21*2^e)*2^398) ≤
      |(entry (2*(c%32).toNat+1) : ℝ)*(Poly.eval taylor Y : ℝ) - z*2^gapOf (c/32)| := by
    -- A name for the big power keeps the casts from evaluating it.
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2^398 := ⟨_, rfl⟩
    have cN : (N:ℝ) = 2^398 := by rw [hN, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hN] at far
    rw [← cN]
    have := (Nat.cast_le (α := ℝ)).mpr far
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    push_cast at this
    exact this
  obtain ⟨-, l2, l3⟩ := lead_near c
  rw [half_eq]
  generalize (Poly.eval taylor Y : ℝ) = P at *
  generalize fraction c X = W at *
  have sep : (entry (2*(c%32).toNat+1) : ℝ)/2^100*((76 + 21*2^e)/2^50) ≤
      |(entry (2*(c%32).toNat+1) : ℝ)/2^100*(P/2^448) - z*((2:ℝ)^gapOf (c/32)/2^548)| := by
    have S : (0:ℝ) < 2^548 := by positivity
    rw [show (entry (2*(c%32).toNat+1) : ℝ)/2^100*(P/2^448) - z*((2:ℝ)^gapOf (c/32)/2^548) =
      ((entry (2*(c%32).toNat+1) : ℝ)*P - z*2^gapOf (c/32))/2^548 by
        rw [pow_split (a := 100) (b := 448) (c := 548) rfl]; field_simp, abs_div, abs_of_pos S, le_div_iff₀ S]
    refine le_trans (le_of_eq ?_) far
    rw [show (2:ℝ)^548 = 2^100*(2^50*2^398) by rw [← pow_add, ← pow_add]]; field_simp
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = E at *
  generalize P/2^448 = T at *
  generalize (z:ℝ)*((2:ℝ)^gapOf (c/32)/2^548) = m at *
  have e0 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  generalize (2:ℝ)^e = p at *
  have E0 : 0 < E := by linarith
  -- `W` is at most `1.012*E`.
  have W1 : W ≤ 1.012*E := by
    have t : T ≤ 1.0112 := by
      have := (abs_le.mp both).2
      have := (exp_inside inside).2
      have n : (0.75:ℝ)/2^48 ≤ 0.0001 := by norm_num
      linarith
    have := (abs_le.mp F).2
    have n : (1.1:ℝ)*(0.75/2^48) ≤ 0.0008 := by norm_num
    have a := mul_le_mul_of_nonneg_left t E0.le
    have b := mul_le_mul_of_nonneg_left n E0.le
    linarith
  have err : |U - W| ≤ E*((17.21 + 5.06*p)/2^48) := by
    refine err.trans ?_
    calc (17 + 5*p)/2^48*W ≤ (17 + 5*p)/2^48*(1.012*E) := by gcongr
      _ = E*((17*1.012 + 5*1.012*p)/2^48) := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have room : E*((17.21 + 5.06*p)/2^48) + E*(1.1*(0.75/2^48)) < E*((76 + 21*p)/2^50) := by
    rw [← mul_add]
    apply mul_lt_mul_of_pos_left _ E0
    have : (17.21 + 5.06*p)/2^48 + 1.1*(0.75/2^48) = (72.14 + 20.24*p)/2^50 := by norm_num; ring
    rw [this]; gcongr <;> norm_num
  have err := abs_le.mp err
  have F := abs_le.mp F
  rcases le_total 0 (E*T - m) with pos | neg
  · rw [abs_of_nonneg pos] at sep
    left; constructor <;> linarith [err.1, F.1]
  · rw [abs_of_nonpos neg] at sep
    right; left; constructor <;> linarith [err.2, F.2]

/-- The polynomial of the point checks. -/
theorem precise_near {base g : ℕ} {s c : ℤ} {X : ℝ} (inside : Inside (X - (2*c+1)*(log 2/64)))
    (hD : |(offset base g s c : ℝ)/2^160| ≤ 0.011)
    (near : |(offset base g s c : ℝ)/2^160 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^89) :
    |(precise base g s c : ℝ)/(3628800*2^1700) - fraction c X| ≤ 1/2^86 := by
  have T := fine_near rfl hD
  have C := exp_close inside near (by norm_num)
  have both : |(Poly.eval fine (offset base g s c) : ℝ)/(3628800*2^1600) -
      exp (X - (2*c+1)*(log 2/64))| ≤ 1.1/2^88 :=
    join_near T C (by norm_num)
  have F := fraction_near inside (by norm_num) both
  obtain ⟨-, -, l3⟩ := lead_near c
  have e : (precise base g s c : ℝ)/(3628800*2^1700) = (entry (2*(c%32).toNat+1) : ℝ)/2^100*
      ((Poly.eval fine (offset base g s c) : ℝ)/(3628800*2^1600)) := by
    unfold precise
    rw [Int.cast_mul, Int.cast_natCast, pow_split (a := 100) (b := 1600) (c := 1700) rfl]
    generalize ((Poly.eval fine (offset base g s c) : ℤ) : ℝ) = p
    generalize (2:ℝ)^1600 = B
    generalize (2:ℝ)^100 = A
    ring
  rw [e, abs_sub_comm]
  refine F.trans ?_
  calc _ ≤ 2*(1.1*(1.1/2^88) : ℝ) := by gcongr
    _ ≤ _ := by norm_num

/-- The margin of the point checks, `2^-85` of the binade. -/
theorem margin_real : ((units 1615 : ℤ) : ℝ) = 1/2^85*(3628800*2^1700) := by
  rw [units_real, pow_split (a := 85) (b := 1615) (c := 1700) rfl]
  generalize (2:ℝ)^1615 = B
  field_simp

theorem split_power {E F : ℤ} {m : ℕ} (h : E = m + F) (pos : 0 ≤ E) :
    (2:ℝ)^E.toNat = 2^m*(2:ℝ)^F := by
  rw [← zpow_natCast, Int.toNat_of_nonneg pos, h, zpow_add₀ (by norm_num), zpow_natCast]

/-- **From a point check.** `n` is the scaled integer part of the core. -/
theorem sides_of_point {P K n : ℤ} {h l : W} {w : ℝ}
    (near : |(P:ℝ)/(3628800*2^1700) - w| ≤ 1/2^86) (ok : pairOk P K n h l = true) (z : ℤ)
    (hz : z % 2 = 1) : SameSide (realPair ⟨h, l⟩*(2:ℝ)^(n/64 - K)) w (z*half K) z := by
  simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨pos, ok⟩ := ok
  have agree := between_sound (by unfold units; positivity) ok hz
  unfold Agree at agree
  have B0 : (0:ℝ) < 2^1551 := by positivity
  have split : (2:ℝ)^1700 = 2^1551*2^149 := pow_split rfl
  have eV : (((val h + val l)*units (1551 + n/64 - K).toNat : ℤ) : ℝ) =
      realPair ⟨h, l⟩*(2:ℝ)^(n/64 - K)*(3628800*2^1700) := by
    have e : (2:ℝ)^(1551 + n/64 - K).toNat = 2^1551*(2:ℝ)^(n/64 - K) :=
      split_power (by push_cast; ring) pos
    unfold units realPair real
    push_cast
    rw [e, split]
    generalize (2:ℝ)^1551 = B
    field_simp
  have eH : ((z*units (1152 + gapOf K) : ℤ) : ℝ) = z*half K*(3628800*2^1700) := by
    rw [half_eq, pow_split (a := 1152) (b := 548) (c := 1700) rfl]
    unfold units
    push_cast
    rw [pow_add]
    generalize (2:ℝ)^1152 = B
    generalize (2:ℝ)^gapOf K = G
    field_simp
  have eD := margin_real
  have N0 : (0:ℝ) < 3628800*2^1700 := by positivity
  have eP : (P:ℝ) = (P:ℝ)/(3628800*2^1700)*(3628800*2^1700) := by field_simp
  generalize (val h + val l)*units (1551 + n/64 - K).toNat = V at *
  generalize z*units (1152 + gapOf K) = M at *
  generalize units 1615 = d at *
  generalize realPair ⟨h, l⟩*(2:ℝ)^(n/64 - K) = U at *
  generalize (z:ℝ)*half K = m at *
  generalize (P:ℝ)/(3628800*2^1700) = p at *
  generalize (3628800:ℝ)*2^1700 = N at *
  have n1 : (1:ℝ)/2^86 < 1/2^85 := by norm_num
  have near := abs_le.mp near
  have up (h : M + d < P) : m < w := by
    have h : (M:ℝ) + d < P := by exact_mod_cast h
    rw [eH, eD, eP, ← add_mul] at h
    linarith [lt_of_mul_lt_mul_right h N0.le]
  have dn (h : P + d < M) : w < m := by
    have h : (P:ℝ) + d < M := by exact_mod_cast h
    rw [eH, eD, eP, ← add_mul] at h
    linarith [lt_of_mul_lt_mul_right h N0.le]
  rcases agree with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, ⟨r, b⟩ | ⟨r, b⟩⟩
  · have a : (M:ℝ) < V := by exact_mod_cast a
    rw [eH, eV] at a
    exact .inl ⟨lt_of_mul_lt_mul_right a N0.le, up b⟩
  · have a : (V:ℝ) < M := by exact_mod_cast a
    rw [eH, eV] at a
    exact .inr (.inl ⟨lt_of_mul_lt_mul_right a N0.le, dn b⟩)
  all_goals
    have a : (V:ℝ) = M := by exact_mod_cast a
    rw [eH, eV] at a
    have a := mul_right_cancel₀ N0.ne' a
  · exact .inr (.inr ⟨a, .inl ⟨r, up b⟩⟩)
  · exact .inr (.inr ⟨a, .inr ⟨r, dn b⟩⟩)

/-! From the core to the rounded result. -/

/-- What a core has to deliver for `exp X = (hi + lo) * 2^k`. -/
structure Computed (X : ℝ) (e : ℕ) (v : DF) (k : W) : Prop where
  pair : Pair v.hi v.lo
  small : k.toInt.natAbs ≤ 512
  size : e ≤ 7
  err : |realPair v - exp X*(2:ℝ)^(-k.toInt)| ≤ (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt))
  low : 0.98 ≤ exp X*(2:ℝ)^(-k.toInt)
  high : exp X*(2:ℝ)^(-k.toInt) ≤ 2.02

theorem tiny_error {e : ℕ} (h : e ≤ 7) : ((17:ℝ) + 5*2^e)/2^48 ≤ 1/2^38 := by
  have : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) h
  calc ((17:ℝ) + 5*2^e)/2^48 ≤ (17 + 5*2^7)/2^48 := by gcongr
    _ ≤ _ := by norm_num

/-- The error relative to the binade of the result. -/
theorem Computed.near {X : ℝ} {e : ℕ} {v : DF} {k : W} (h : Computed X e v k) (c : ℤ) :
    |realPair v*(2:ℝ)^(k.toInt - c/32) - fraction c X| ≤ (17 + 5*2^e)/2^48*fraction c X := by
  have s := exp_split c X
  have P : (0:ℝ) < 2^(k.toInt - c/32) := by positivity
  have w : exp X*(2:ℝ)^(-k.toInt)*(2:ℝ)^(k.toInt - c/32) = fraction c X := by
    rw [s, mul_assoc, ← zpow_add₀ (by norm_num), mul_right_comm, ← zpow_add₀ (by norm_num)]
    rw [show c/32 + (-k.toInt + (k.toInt - c/32)) = 0 by ring, zpow_zero, one_mul]
  rw [← w, ← sub_mul, abs_mul, abs_of_pos P, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.err P.le

/-- If the computed value and the exact one lie between the same midpoints, the math core returns
the correctly rounded result. -/
theorem Computed.nearest {X : ℝ} {e : ℕ} {v : DF} {k : W} (h : Computed X e v k) {c : ℤ}
    (inside : Inside (X - (2*c+1)*(log 2/64)))
    (sides : ∀ z : ℤ, z % 2 = 1 →
      SameSide (realPair v*(2:ℝ)^(k.toInt - c/32)) (fraction c X) (z*half (c/32)) z) :
    Nearest (exp X) (asif_mc_scale_df_pow2 v k) := by
  have t := tiny_error h.size
  have err := h.err
  have near := h.near c
  have range := fraction_range inside
  have lo := h.low
  have hi := h.high
  have small := h.small
  generalize ((17:ℝ) + 5*2^e)/2^48 = q at *
  -- The pair itself lies between 1/4 and 4.
  have ends : 1/4 ≤ realPair v ∧ realPair v ≤ 4 := by
    generalize exp X*(2:ℝ)^(-k.toInt) = w at *
    have : q*w ≤ 1/2^38*2.02 := by gcongr
    have n : (1:ℝ)/2^38*2.02 ≤ 0.01 := by norm_num
    have := abs_le.mp err
    constructor <;> linarith [this.1, this.2]
  have S : ((val v.hi + val v.lo : ℤ) : ℝ) = realPair v*2^149 := by
    unfold realPair real; push_cast; field_simp
  have N := nearest_scaled (k := k) h.pair
    (by
      have : ((2^147 : ℤ) : ℝ) ≤ ((val v.hi + val v.lo : ℤ) : ℝ) := by
        rw [S, show ((2^147 : ℤ) : ℝ) = 1/4*2^149 by norm_num]
        exact mul_le_mul_of_nonneg_right ends.1 (by positivity)
      exact_mod_cast this)
    (by
      have : ((val v.hi + val v.lo : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
        rw [S, show ((2^151 : ℤ) : ℝ) = 4*2^149 by norm_num]
        exact mul_le_mul_of_nonneg_right ends.2 (by positivity)
      exact_mod_cast this) (by omega) (by omega)
  have e1 : realPair v*(2:ℝ)^k.toInt = 2^(c/32)*(realPair v*(2:ℝ)^(k.toInt - c/32)) := by
    rw [mul_left_comm, ← zpow_add₀ (by norm_num)]; congr 2; ring
  rw [show (⟨v.hi, v.lo⟩ : DF) = v from rfl, e1] at N
  rw [exp_split c X]
  generalize realPair v*(2:ℝ)^(k.toInt - c/32) = U at *
  generalize fraction c X = w at *
  have : q*w ≤ 1/2^38*3 := by gcongr <;> linarith [range.1, range.2]
  have n1 : (1:ℝ) - 1/2^26 ≤ 1 - 1/2^28 - 1/2^38*3 := by norm_num
  have n2 : (2:ℝ)*(1 + 1/2^27) + 1/2^38*3 ≤ 2*(1 + 1/2^26) := by norm_num
  have n3 : (0:ℝ) < 1/2^38*3 := by norm_num
  have a := abs_le.mp near
  exact nearest_of_sides N (by linarith [a.1, range.1]) (by linarith [a.2, range.2])
    (by linarith [range.1]) (by linarith [range.2]) sides

/-! The centre of a cell, with rounded constants. -/

theorem centre {X T q a b : ℝ} {c : ℤ} (hX : |X| ≤ 128) (ha : |X - T| ≤ a) (a1 : a ≤ 1)
    (hq : |q - log 2/64| ≤ b) (q0 : 0.0108 ≤ q) (h : |T - (2*c+1)*q| ≤ 0.011) :
    |(T - (2*c+1)*q) - (X - (2*c+1)*(log 2/64))| ≤ a + 2^14*b := by
  have hX := abs_le.mp hX
  have ha' := abs_le.mp ha
  have h := abs_le.mp h
  have m : |(2*(c:ℝ)+1)| ≤ 2^14 := by
    rw [abs_le]
    constructor
    · by_contra n
      have : (2*(c:ℝ)+1)*q ≤ -2^14*q := by gcongr; linarith
      linarith [ha'.1, ha'.2, hX.1, h.2]
    · by_contra n
      have : 2^14*q ≤ (2*(c:ℝ)+1)*q := by gcongr; linarith
      linarith [ha'.1, ha'.2, hX.2, h.1]
  rw [show (T - (2*c+1)*q) - (X - (2*c+1)*(log 2/64)) = -(X - T) + -((2*c+1)*(q - log 2/64)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg, abs_mul]
  gcongr

theorem LN_near : |(LN : ℝ)/2^80 - log 2/64| ≤ 1/2^80 ∧ (0.0108:ℝ) ≤ (LN : ℝ)/2^80 ∧
    (LN : ℝ)/2^80 ≤ log 2/64 + 1/2^80 := by
  have h := abs_le.mp ln2_near
  unfold ln2 at h
  have a : (LN : ℝ)/2^80 ≤ 878668439483319573618263538048/2^100/64 + 1/2^81 := by
    unfold LN; push_cast; norm_num
  have b : (878668439483319573618263538048:ℝ)/2^100/64 - 1/2^81 ≤ (LN : ℝ)/2^80 := by
    unfold LN; push_cast; norm_num
  have n : (1:ℝ)/2^81 + 1/2^99/64 ≤ 1/2^80 := by norm_num
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [h.1, h.2]
  · linarith [h.1, h.2]
  · unfold LN; push_cast; norm_num
  · linarith [h.1, h.2]

theorem LN2_near : |(LN2 : ℝ)/2^106 - log 2/64| ≤ 1/2^105 ∧ (0.0108:ℝ) ≤ (LN2 : ℝ)/2^106 ∧
    (LN2 : ℝ)/2^106 ≤ log 2/64 + 1/2^105 := by
  have h := abs_le.mp ln2_near
  have e : (LN2 : ℝ)/2^106 = ln2/64 := by unfold LN2 ln2; push_cast; norm_num
  have n : (1:ℝ)/2^105 = 1/2^99/64 := by norm_num
  rw [e, n]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [h.1, h.2]
  · linarith [h.1, h.2]
  · unfold ln2; norm_num
  · linarith [h.1, h.2]

/-- The point checks bound the distance from the centre, and their polynomial is accurate. -/
theorem point_near {X : ℝ} (hX : |X| ≤ 128) {base g : ℕ} {s c : ℤ}
    (scale : |X - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90) (cell : inCell (offset base g s c) = true) :
    Inside (X - (2*c+1)*(log 2/64)) ∧
      |(offset base g s c : ℝ)/2^160 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^89 ∧
      |(precise base g s c : ℝ)/(3628800*2^1700) - fraction c X| ≤ 1/2^86 := by
  obtain ⟨L1, L2, L3⟩ := LN2_near
  have l := ln2_bounds
  have Y : (offset base g s c : ℝ)/2^160 = s*(base*2^(60-g) : ℕ)/2^160 - (2*c+1)*((LN2:ℝ)/2^106) := by
    unfold offset
    rw [pow_split (a := 106) (b := 54) (c := 160) rfl]
    push_cast; field_simp; ring
  have size : |(offset base g s c : ℝ)/2^160| ≤ (LN2:ℝ)/2^106 + 1/2^30 := by
    have a := Nat.ble_eq.mp cell
    have a : |(offset base g s c : ℝ)| ≤ LN2*2^54 + 2^130 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast a
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^160 by positivity), div_le_iff₀ (by positivity)]
    refine a.trans (le_of_eq ?_)
    rw [add_mul, pow_split (a := 106) (b := 54) (c := 160) rfl]
    generalize (LN2:ℝ) = L
    norm_num; ring
  have n1 : (1:ℝ)/2^105 + 1/2^30 + 0.6932/64 ≤ 0.011 := by norm_num
  have size' : |(offset base g s c : ℝ)/2^160| ≤ 0.011 := by linarith [l.2]
  have near := centre (c := c) hX scale (by norm_num) L1 L2 (by rw [← Y]; exact size')
  rw [← Y] at near
  have near : |(offset base g s c : ℝ)/2^160 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^89 :=
    near.trans (by norm_num)
  have inside : Inside (X - (2*c+1)*(log 2/64)) := by
    have n3 : (1:ℝ)/2^89 + 1/2^105 + 1/2^30 ≤ 1/2^29 := by norm_num
    unfold Inside
    rw [abs_le] at *
    constructor <;> linarith [near.1, near.2, size.1, size.2]
  exact ⟨inside, near, precise_near inside size' near⟩

set_option exponentiation.threshold 400 in
/-- **An input that a sweep clears.** -/
theorem Computed.of_clear {X : ℝ} {e : ℕ} {v : DF} {k : W} (h : Computed X e v k) (hX : |X| ≤ 128)
    {r : Run} {s : ℤ} (step : |X - r.step*s/2^80| ≤ 1.01/2^57) (rel : r.rel = 76 + 21*2^e)
    (ok : r.sound = true) (swept : r.part 0 r.count = true) (lo : r.lo ≤ s) (hi : s < r.hi)
    (soft : (s - r.lo).toNat ∉ r.skip) : Nearest (exp X) (asif_mc_scale_df_pow2 v k) := by
  obtain ⟨c, c1, c2, far⟩ := Run.clear ok swept lo hi soft
  obtain ⟨L1, L2, L3⟩ := LN_near
  have l := ln2_bounds
  have Y : ((r.step*s - (2*c+1)*LN : ℤ) : ℝ)/2^80 = r.step*s/2^80 - (2*c+1)*((LN:ℝ)/2^80) := by
    push_cast; ring
  have size : |((r.step*s - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ (LN:ℝ)/2^80 := by
    have a : |r.step*s - (2*c+1)*LN| ≤ (LN : ℤ) := by rw [abs_le]; constructor <;> linarith
    have a : |((r.step*s - (2*c+1)*LN : ℤ) : ℝ)| ≤ (LN : ℝ) := by exact_mod_cast a
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^80 by positivity)]
    gcongr
  have n1 : (1:ℝ)/2^80 ≤ 1/2^30 := by norm_num
  have n2 : (0.6932:ℝ)/64 + 1/2^30 ≤ 0.010832 := by norm_num
  have size' : |((r.step*s - (2*c+1)*LN : ℤ) : ℝ)/2^80| ≤ 0.010832 := by linarith [l.2]
  have near := centre (c := c) hX step (by norm_num) L1 L2 (by rw [← Y]; linarith)
  rw [← Y] at near
  have near : |((r.step*s - (2*c+1)*LN : ℤ) : ℝ)/2^80 - (X - (2*c+1)*(log 2/64))| ≤ 1/2^56 :=
    near.trans (by norm_num)
  have inside : Inside (X - (2*c+1)*(log 2/64)) := by
    have n3 : (1:ℝ)/2^56 + 1/2^80 ≤ 1/2^29 := by norm_num
    unfold Inside
    rw [abs_le] at *
    constructor <;> linarith [near.1, near.2, size.1, size.2]
  rw [rel] at far
  exact h.nearest inside (sides_of_clear inside size' near far (h.near c))

/-- **A skipped input**, checked on its own. -/
theorem Computed.of_point {X : ℝ} {e : ℕ} {v : DF} {k : W} (h : Computed X e v k) (hX : |X| ≤ 128)
    {base g : ℕ} {s c n : ℤ} (scale : |X - s*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90)
    (cell : inCell (offset base g s c) = true) (hk : k.toInt = n/64)
    (ok : pairOk (precise base g s c) (c/32) n v.hi v.lo = true) :
    Nearest (exp X) (asif_mc_scale_df_pow2 v k) := by
  obtain ⟨inside, -, near⟩ := point_near hX scale cell
  have sides := sides_of_point near ok
  rw [← hk] at sides
  exact h.nearest inside sides

/-- **A hard input**: its result lies between two neighboring midpoints. -/
theorem nearest_between {v : ℝ} {y : BitVec 32} (top : y.toNat ≤ 0x7f800000) (pos : 0 < y.toNat)
    (lo : cut (y.toNat-1) < v) (hi : v < cut y.toNat) : Nearest v y := by
  have mono {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
    have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
    unfold cut; gcongr
  refine ⟨top, fun i _ => ⟨fun lt => .inl ((mono (by omega)).trans_lt lo), fun n => ?_⟩⟩
  by_contra ge
  have := mono (show y.toNat ≤ i by omega)
  rcases n with n | n
  · linarith
  · linarith [n.1]

theorem nearest_of_hard {X : ℝ} (hX : |X| ≤ 128) {base : ℕ} {x y : W} (ok : hardOk base x y = true)
    (scale : ∀ g : ℕ, g = 150 - x.toNat % 2^31 / 2^23 → g ≤ 60 →
      |X - ((if 2^31 ≤ x.toNat then -((2^23 + x.toNat % 2^23 : ℕ) : ℤ)
        else ((2^23 + x.toNat % 2^23 : ℕ) : ℤ) : ℤ) : ℝ)*(base*2^(60-g) : ℕ)/2^160| ≤ 1/2^90) :
    Nearest (exp X) y := by
  unfold hardOk at ok
  extract_lets g m s c P K at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, -⟩, cell⟩, top⟩, pos⟩, k1⟩, k2⟩, lo⟩, hi⟩ := ok
  have near : |(P:ℝ)/(3628800*2^1700) - fraction c X| ≤ 1/2^86 :=
    (point_near hX (scale g rfl hg) cell).2.2
  have near := abs_le.mp near
  have split (i : ℕ) : (((mid i : ℤ)*units (1550-K).toNat : ℤ) : ℝ) =
      cut i*(2:ℝ)^(-K)*(3628800*2^1700) := by
    have e : (2:ℝ)^(1550 - K).toNat = 2^1550*(2:ℝ)^(-K) :=
      split_power (by push_cast; ring) (by omega)
    unfold units cut
    push_cast
    rw [e, pow_split (a := 1550) (b := 150) (c := 1700) rfl]
    generalize (2:ℝ)^1550 = B
    field_simp
  have eD := margin_real
  have N0 : (0:ℝ) < 3628800*2^1700 := by positivity
  have eP : (P:ℝ) = (P:ℝ)/(3628800*2^1700)*(3628800*2^1700) := by field_simp
  have lo : (((mid (y.toNat-1) : ℤ)*units (1550-K).toNat : ℤ) : ℝ) + (units 1615 : ℤ) < (P:ℝ) := by
    exact_mod_cast lo
  have hi : (P:ℝ) + (units 1615 : ℤ) < (((mid y.toNat : ℤ)*units (1550-K).toNat : ℤ) : ℝ) := by
    exact_mod_cast hi
  rw [split, eD, eP, ← add_mul] at lo hi
  clear eP eD split
  generalize (P:ℝ)/(3628800*2^1700) = p at *
  generalize (3628800:ℝ)*2^1700 = N at *
  have lo := lt_of_mul_lt_mul_right lo N0.le
  have hi := lt_of_mul_lt_mul_right hi N0.le
  have n1 : (1:ℝ)/2^86 < 1/2^85 := by norm_num
  have two (i : ℕ) : cut i = 2^K*(cut i*(2:ℝ)^(-K)) := by
    rw [mul_left_comm, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have K0 : (0:ℝ) < 2^K := by positivity
  rw [exp_split c X]
  refine nearest_between top pos ?_ ?_
  · rw [two]; exact mul_lt_mul_of_pos_left (by linarith [near.1]) K0
  · rw [two y.toNat]; exact mul_lt_mul_of_pos_left (by linarith [near.2]) K0

/-! Results that do not depend on the core. -/

/-- Values that round to 1. -/
theorem nearest_one {v : ℝ} (lo : 1 - 1/2^25 < v) (hi : v < 1 + 1/2^24) : Nearest v 0x3f800000#32 := by
  have c1 : cut 0x3f7fffff = 1 - 1/2^25 := by
    unfold cut
    rw [show mid 0x3f7fffff = 2^150-2^125 by decide +kernel, Nat.cast_sub (by norm_num)]
    norm_num
  have c2 : cut 0x3f800000 = 1 + 1/2^24 := by
    unfold cut
    rw [show mid 0x3f800000 = 2^150+2^126 by decide +kernel]
    norm_num
  exact nearest_between (by decide) (by decide) (by rw [← c1] at lo; exact lo)
    (by rw [← c2] at hi; exact hi)

/-- Values that overflow. -/
theorem nearest_top {v : ℝ} (h : (2:ℝ)^128 ≤ v) : Nearest v 0x7f800000#32 := by
  refine ⟨by decide, fun i hi => ⟨fun _ => .inl (lt_of_lt_of_le ?_ h), fun _ => hi⟩⟩
  have : mid i ≤ 2^278 - 1 := (mid_mono (show i ≤ 0x7f7fffff by omega)).trans (by decide +kernel)
  have : (mid i : ℝ) < 2^278 := by exact_mod_cast (by omega : mid i < 2^278)
  unfold cut
  rw [div_lt_iff₀ (by positivity)]
  rwa [← pow_add]

/-- Values that round to 0. -/
theorem nearest_zero {v : ℝ} (h : v ≤ 1/2^150) : Nearest v 0#32 := by
  have low : cut 0 = 1/2^150 := by
    unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  have step {i : ℕ} (h : 1 ≤ i) : cut 0 < cut i := by
    have : 2 ≤ mid i := (show 2 ≤ mid 1 by decide +kernel).trans (mid_mono h)
    have : (2:ℝ) ≤ mid i := by exact_mod_cast this
    rw [low]; unfold cut
    gcongr
    linarith
  refine ⟨by decide, fun i _ => ⟨fun n => by simp at n, ?_⟩⟩
  rintro (n | ⟨n, odd⟩)
  · rcases Nat.eq_zero_or_pos i with z | z
    · subst z; linarith
    · linarith [step z]
  · linarith [step (show 1 ≤ i by omega)]

/-- The exponential of a tiny argument. The lower end `-2^-25` itself is allowed. -/
theorem exp_tiny {X : ℝ} (h : |X| ≤ 1/2^25) : 1 - 1/2^25 < exp X ∧ exp X < 1 + 1/2^24 := by
  have h := abs_le.mp h
  constructor
  · rcases eq_or_ne X 0 with z | z
    · rw [z, exp_zero]; norm_num
    · linarith [add_one_lt_exp z]
  · have a := add_one_le_exp (-X)
    have b : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
    have p := exp_pos X
    have c : exp X*(1 - 1/2^25) ≤ 1 := by rw [← b]; gcongr; linarith
    have q : (1:ℝ) < (1 + 1/2^24)*(1 - 1/2^25) := by norm_num
    by_contra n
    have := mul_le_mul_of_nonneg_right (not_lt.mp n) (show (0:ℝ) ≤ 1 - 1/2^25 by norm_num)
    linarith

/-! The function. -/

/-- The core at a finite argument below 128. -/
theorem computed {x : W} (fx : finite x) {e : ℕ} (he : e ≤ 7) (h : (val x).natAbs ≤ 2^(149+e)) :
    Computed (real x) e (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2 := by
  have z : real (0#32 : W) = 0 := by unfold real; rw [show val (0#32 : W) = 0 by decide +kernel]; simp
  have v : Valid ⟨x, 0#32⟩ e := Valid.word fx he h
  have c := exp_core v
  have r : realPair ⟨x, 0#32⟩ = real x := by unfold realPair; rw [z, add_zero]
  rw [r] at c
  exact ⟨c.1, c.2.1, he, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

theorem real_shape {x : W} {g : ℕ} {s : ℤ} (hg : g ≤ 60) (e : val x = s*2^(149-g)) :
    real x = s/2^g := by
  unfold real
  rw [e, show (2:ℝ)^149 = 2^(149-g)*2^g by rw [← pow_add]; congr 1; omega]
  push_cast
  field_simp

/-- The numerator that `hardOk` reads off the word is the right one. -/
theorem hard_shapes : (hardWords.all fun x =>
    let g := 150 - x.toNat % 2^31 / 2^23
    let m : ℕ := 2^23 + x.toNat % 2^23
    decide (val x = (if 2^31 ≤ x.toNat then -(m : ℤ) else (m : ℤ))*2^(149-g))) = true := by
  decide +kernel

/-- **`as_if_expf_cr` is correctly rounded.** For every finite input, zeros and subnormals
included, the result is the binary32 number nearest to `e^x`, ties to even, with gradual underflow
and with overflow to infinity. -/
theorem expf_correct {x : BitVec 32} (fx : finite x) : Nearest (exp (real x)) (as_if_expf_cr x) := by
  have l := abs_le.mp ln2_near
  have P : (0:ℝ) < 2^149 := by positivity
  by_cases large : 0xb17218*2^132 ≤ val x
  · rw [of_large fx large]
    apply nearest_top
    have h : (0xb17218*2^132 : ℝ) ≤ val x := by exact_mod_cast large
    have h : (0xb17218/2^17 : ℝ) ≤ real x := by
      unfold real
      rw [le_div_iff₀ P]
      calc _ = (0xb17218*2^132 : ℝ) := by norm_num
        _ ≤ _ := h
    have n : 128*(ln2 + 1/2^99) ≤ 0xb17218/2^17 := by unfold ln2; norm_num
    calc (2:ℝ)^128 = exp (128*log 2) := by
          rw [show (128:ℝ)*log 2 = log 2*(128:ℕ) by push_cast; ring, exp_mul, exp_log (by norm_num),
            rpow_natCast]
      _ ≤ _ := exp_le_exp.mpr (by linarith [l.2])
  by_cases small : val x ≤ -104*2^149
  · rw [of_small fx small]
    apply nearest_zero
    have h : (val x : ℝ) ≤ -104*2^149 := by exact_mod_cast small
    have h : real x ≤ -104 := by unfold real; rwa [div_le_iff₀ P]
    have n : 150*(ln2 + 1/2^99) ≤ 104 := by unfold ln2; norm_num
    calc exp (real x) ≤ exp (-(log 2*(150:ℕ))) := exp_le_exp.mpr (by push_cast; linarith [l.2])
      _ = _ := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  by_cases tiny : (val x).natAbs < 2^124 ∨ x = 0xb3000000#32
  · rw [of_tiny fx tiny]
    have h : (val x).natAbs ≤ 2^124 := by
      rcases tiny with h | h
      · omega
      · rw [h]; decide +kernel
    have h : |real x| ≤ 1/2^25 := by
      have : |(val x : ℝ)| ≤ 2^124 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
      unfold real
      rw [abs_div, abs_of_pos P, div_le_iff₀ P]
      calc _ ≤ (2:ℝ)^124 := this
        _ = _ := by norm_num
    exact nearest_one (exp_tiny h).1 (exp_tiny h).2
  obtain ⟨tiny, edge⟩ := not_or.mp tiny
  obtain ⟨g, s, g1, g2, s1, s2, e, w⟩ := word_shape fx (by omega) (by omega)
  have shape := real_shape (by omega) e
  have scale (g : ℕ) (s : ℤ) (hg : g ≤ 60) (e : real x = s/2^g) :
      |real x - s*(2^100*2^(60-g) : ℕ)/2^160| ≤ 1/2^90 := by
    have : real x - s*(2^100*2^(60-g) : ℕ)/2^160 = 0 := by
      rw [e, show (2:ℝ)^160 = 2^100*(2^(60-g)*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
      push_cast; field_simp; ring
    rw [this, abs_zero]; positivity
  have hX : |real x| ≤ 128 := by
    have : |(val x : ℝ)| ≤ 128*2^149 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (by omega : (val x).natAbs ≤ 128*2^149)
    unfold real
    rw [abs_div, abs_of_pos P, div_le_iff₀ P]; exact this
  by_cases hard : x ∈ hardWords
  · refine nearest_of_hard hX (List.all_eq_true.mp entries_ok x hard) fun g eg hg => scale g _ hg ?_
    have h := of_decide_eq_true (List.all_eq_true.mp hard_shapes x hard)
    rw [← eg] at h
    exact real_shape hg h
  rw [ordinary fx (by omega) edge (by omega) (by omega) hard]
  obtain ⟨r, ok, swept, points, rg, rs, rr, lo, hi, g17⟩ := locate g1 g2 s1 s2 (by omega) (by omega)
    (fun h => edge (by rw [← w, h.1, h.2]; decide +kernel))
  have C := computed fx (e := Exp.sizeOf g) (by unfold Exp.sizeOf; omega) (by
    rw [e, Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl]
    calc s.natAbs*2^(149-g) ≤ 2^24*2^(149-g) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(24+(149-g)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold Exp.sizeOf; omega))
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := of_pointRange points soft (by omega)
    rw [show r.lo + ((s - r.lo).toNat : ℤ) = s by omega, rg] at p
    obtain ⟨c, cell, n, hk, pair⟩ := point_sound w hard p
    exact C.of_point hX (scale g s (by omega) shape) cell hk pair
  · refine C.of_clear hX ?_ rr ok swept lo hi soft
    have : real x - r.step*s/2^80 = 0 := by
      rw [shape, rs, show (2:ℝ)^80 = 2^(80-g)*2^g by rw [← pow_add]; congr 1; omega]
      push_cast; field_simp; ring
    rw [this, abs_zero]; positivity

/-- The remaining inputs: `expf(+inf) = +inf`, `expf(-inf) = +0`, and a NaN gives a NaN. -/
theorem expf_special : as_if_expf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_expf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_expf_cr x).toNat % 2^31 := by
  refine ⟨of_infinity.1, of_infinity.2, fun x h => ?_⟩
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
