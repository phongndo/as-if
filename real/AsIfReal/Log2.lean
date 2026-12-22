import AsIfReal.LogTools
import AsIf.MathCore.Log2Main
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
**The C function `as_if_log2f_cr` rounds `log2 x` correctly for every binary32 input.**

The kernel sweeps in `AsIf.MathCore.Log2Sweep*` compare the result with a rational polynomial.
This module bounds the distance between that polynomial and the real function.
-/

open AsIf AsIf.Log2 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.LogTools Real
open AsIfReal.Log

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

namespace AsIfReal.Log2

/-! Constants. -/

theorem log2_low : (693/1000:ℝ) ≤ log 2 := by
  have := (abs_le.mp ln2_near).1
  have : (693/1000:ℝ) + 1/2^99 ≤ (ln2 : ℝ)/2^100 := by unfold ln2; norm_num
  linarith

theorem inverse_near : |1/log 2 - 1828833234529184422442202814989/2^100| ≤ 1/2^97 := by
  have l := log2_low
  have pos : 0 < log 2 := by linarith
  have h := abs_le.mp ln2_near
  have c : |1 - 1828833234529184422442202814989/2^100*((ln2 : ℝ)/2^100)| ≤ 1/2^99 := by
    unfold ln2; norm_num [abs_le]
  have c := abs_le.mp c
  rw [show 1/log 2 - 1828833234529184422442202814989/2^100 = (1 - 1828833234529184422442202814989/2^100*log 2)/log 2 by field_simp,
    abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
  constructor <;> linarith [h.1, h.2, c.1, c.2]

theorem table_ratio : ∀ j < 65, |lnTable.getD j 0*1828833234529184422442202814989 - table.getD j 0*2^100| ≤ 2^101 ∧
    |lnTable.getD j 0| ≤ 2^100 := by decide +kernel

theorem table2_near {j : ℕ} (h : j < 65) :
    |-log ((reciprocals.getD j 0 : ℕ)/256)*(1/log 2) - (table.getD j 0 : ℝ)/2^100| ≤ 1/2^96 := by
  have a := table_near h
  have q := inverse_near
  obtain ⟨r, s⟩ := table_ratio j h
  generalize lnTable.getD j 0 = L at *
  generalize table.getD j 0 = t at *
  generalize -log ((reciprocals.getD j 0 : ℕ)/256) = A at *
  have r : |(L:ℝ)*1828833234529184422442202814989 - t*2^100| ≤ 2^101 := by exact_mod_cast r
  have s : |(L:ℝ)| ≤ 2^100 := by exact_mod_cast s
  have q2 : |1/log 2| ≤ 2 := by
    rw [abs_le] at q ⊢
    have : (1828833234529184422442202814989/2^100:ℝ) + 1/2^97 ≤ 2 := by norm_num
    have : (-2:ℝ) ≤ 1828833234529184422442202814989/2^100 - 1/2^97 := by norm_num
    constructor <;> linarith [q.1, q.2]
  generalize 1/log 2 = Q at *
  have e : A*Q - (t:ℝ)/2^100 = (A - L/2^100)*Q + L/2^100*(Q - 1828833234529184422442202814989/2^100) +
      (L*1828833234529184422442202814989 - t*2^100)/2^200 := by ring
  have b1 : |(A - L/2^100)*Q| ≤ 1/2^99*2 := by rw [abs_mul]; gcongr
  have b2 : |(L:ℝ)/2^100*(Q - 1828833234529184422442202814989/2^100)| ≤ 1*(1/2^97) := by
    rw [abs_mul, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    gcongr
    rwa [div_le_one (by positivity)]
  have b3 : |((L:ℝ)*1828833234529184422442202814989 - t*2^100)/2^200| ≤ 1/2^99 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^200 by positivity), div_le_iff₀ (by positivity)]
    exact r.trans (by norm_num)
  rw [e]
  have := abs_add_le ((A - L/2^100)*Q + L/2^100*(Q - 1828833234529184422442202814989/2^100)) (((L:ℝ)*1828833234529184422442202814989 - t*2^100)/2^200)
  have := abs_add_le ((A - L/2^100)*Q) (L/2^100*(Q - 1828833234529184422442202814989/2^100))
  have : (1:ℝ)/2^99*2 + 1*(1/2^97) + 1/2^99 ≤ 1/2^96 := by norm_num
  linarith

/-! The polynomial. -/

theorem poly2_near {z : ℝ} (h : |z| ≤ 77/2^13) :
    |log (1+z)*(1/log 2) - poly coeffs z| ≤ 1/2^80*(9/10) := by
  have q := inverse_near
  have pow (i : ℕ) : |z^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have term {c d : ℝ} (i : ℕ) (n : |c - d| ≤ 1/2^96) : |c*z^i - d*z^i| ≤ 1/2^96 := by
    rw [← sub_mul, abs_mul]
    calc |c - d| * |z^i| ≤ 1/2^96*1 := by gcongr; exact pow i
      _ = 1/2^96 := by ring
  have t1 := term 1 (c := (1/log 2)/1) (d := 1828833234529184422442202814989/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t2 := term 2 (c := -(1/log 2)/2) (d := -914416617264592211221101407495/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t3 := term 3 (c := (1/log 2)/3) (d := 609611078176394807480734271663/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t4 := term 4 (c := -(1/log 2)/4) (d := -457208308632296105610550703747/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t5 := term 5 (c := (1/log 2)/5) (d := 365766646905836884488440562998/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t6 := term 6 (c := -(1/log 2)/6) (d := -304805539088197403740367135832/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t7 := term 7 (c := (1/log 2)/7) (d := 261261890647026346063171830713/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t8 := term 8 (c := -(1/log 2)/8) (d := -228604154316148052805275351874/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t9 := term 9 (c := (1/log 2)/9) (d := 203203692725464935826911423888/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t10 := term 10 (c := -(1/log 2)/10) (d := -182883323452918442244220281499/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have t11 := term 11 (c := (1/log 2)/11) (d := 166257566775380402040200255908/2^100)
    (by rw [abs_le] at q ⊢; constructor <;> linarith [q.1, q.2])
  have s := log_series h
  have expand : poly coeffs z = 1828833234529184422442202814989/2^100*z^1 + (-914416617264592211221101407495)/2^100*z^2 +
      609611078176394807480734271663/2^100*z^3 + (-457208308632296105610550703747)/2^100*z^4
      + 365766646905836884488440562998/2^100*z^5 +
      (-304805539088197403740367135832)/2^100*z^6 + 261261890647026346063171830713/2^100*z^7
      + (-228604154316148052805275351874)/2^100*z^8 +
      203203692725464935826911423888/2^100*z^9 +
      (-182883323452918442244220281499)/2^100*z^10 +
      166257566775380402040200255908/2^100*z^11 := by
    simp only [coeffs, poly]; push_cast; ring
  have first : |log (1+z)*(1/log 2) - ((1/log 2)/1*z^1 + -(1/log 2)/2*z^2 + (1/log 2)/3*z^3 + -(1/log 2)/4*z^4 + (1/log 2)/5*z^5 +
      -(1/log 2)/6*z^6 + (1/log 2)/7*z^7 + -(1/log 2)/8*z^8 + (1/log 2)/9*z^9 + -(1/log
      2)/10*z^10 + (1/log 2)/11*z^11)| ≤ 1/2^80*(3/5)*(1000/693) := by
    rw [show log (1+z)*(1/log 2) - ((1/log 2)/1*z^1 + -(1/log 2)/2*z^2 + (1/log 2)/3*z^3 + -(1/log 2)/4*z^4 + (1/log 2)/5*z^5 +
      -(1/log 2)/6*z^6 + (1/log 2)/7*z^7 + -(1/log 2)/8*z^8 + (1/log 2)/9*z^9 + -(1/log
      2)/10*z^10 + (1/log 2)/11*z^11) =
      (log (1+z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11))*(1/log 2) by ring, abs_mul]
    gcongr
    have l := log2_low
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [expand]
  have small : (1:ℝ)/2^80*(3/5)*(1000/693) + 11*(1/2^96) ≤ 1/2^80*(9/10) := by norm_num
  clear s expand h q
  rw [abs_le] at *
  constructor <;> linarith [first.1, first.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2, t11.1, t11.2]

/-- The value of an input in terms of its fields. -/
theorem decoded_value {x : BitVec 32} {e : ℤ} {m : ℕ} (d : Decoded x e m) :
    real x = (1 + (m:ℝ)/2^23)*2^e := by
  have v := congrArg (Int.cast (R := ℝ)) d.value
  have k : e = ((e+126).toNat : ℤ) - ((-126-e).toNat : ℤ) - (126:ℕ) := by omega
  rw [k, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, zpow_natCast]
  generalize (e+126).toNat = a at *
  generalize (-126-e).toNat = b at *
  unfold real
  push_cast at v ⊢
  have pb : (0:ℝ) < 2^b := by positivity
  have : (val x : ℝ) = (2^23+m)*2^a/2^b := by field_simp; linarith
  rw [this]
  field_simp

/-- The polynomial for an input is close to its logarithm. -/
theorem target_near {x : BitVec 32} {e : ℤ} {m : ℕ} (d : Decoded x e m) :
    |logb 2 (real x)*2^448 - (target ((m+2^16)/2^17) m e : ℤ)| ≤ 2^368 := by
  have b := d.bound
  have j65 : (m+2^16)/2^17 < 65 := by omega
  have near := near_center (m := m) j65 (by unfold cellLo; omega) (by unfold cellHi; omega)
  have tab := table2_near j65
  obtain ⟨I1, I2⟩ := reciprocal_range _ j65
  unfold target
  rw [eval_line]
  have ser := raised_series ((((2^23+m)*reciprocals.getD ((m+2^16)/2^17) 0 : ℕ) : ℤ) - 2^31) coeffs 0 (by decide)
  generalize table.getD ((m+2^16)/2^17) 0 = t at *
  generalize reciprocals.getD ((m+2^16)/2^17) 0 = I at *
  have I0 : (0:ℝ) < I := by exact_mod_cast (by omega : 0 < I)
  set z : ℝ := ((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)/2^31 with hz
  have small : |z| ≤ 77/2^13 := by
    have : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 := by rw [Int.abs_eq_natAbs]; exact_mod_cast near
    have : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 := by exact_mod_cast this
    rw [hz, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity), div_le_iff₀ (by positivity)]
    exact this.trans (by norm_num)
  have z1 : 0 < 1 + z := by
    have := (abs_le.mp small).1
    have : (77/2^13 : ℝ) < 1 := by norm_num
    linarith
  have split : 1 + (m:ℝ)/2^23 = (1+z)/(I/256) := by
    rw [hz]; push_cast; field_simp; ring
  have l2 : log 2 ≠ 0 := by have := log2_low; intro h; rw [h] at this; norm_num at this
  have v : logb 2 (real x) = log (1+z)*(1/log 2) + -log ((I : ℕ)/256)*(1/log 2) + e := by
    rw [decoded_value d, split, logb, log_mul (by positivity) (by positivity),
      log_div z1.ne' (by positivity), log_zpow]
    field_simp
    ring
  have P : ((Poly.eval (raised 0 coeffs) ((((2^23+m)*I : ℕ) : ℤ) - 2^31) : ℤ) : ℝ) = 2^448*poly coeffs z := by
    have cast (l : List ℤ) (x : ℚ) : ((LogTools.series l x : ℚ) : ℝ) = poly l x := by
      induction l with
      | nil => simp [LogTools.series, poly]
      | cons c l ih => simp only [LogTools.series, poly]; push_cast; rw [ih]
    have := congrArg (Rat.cast (K := ℝ)) ser
    rw [Rat.cast_mul, cast] at this
    simp only [Rat.cast_intCast, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] at this
    rw [hz]; exact this
  have p := poly2_near small
  have c1 : ((t*2^348 : ℤ) : ℝ) = t*2^348 := by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have c2 : ((e*2^448 : ℤ) : ℝ) = e*2^448 := by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [v, Int.cast_add, Int.cast_add, P, c1, c2]
  generalize log (1+z)*(1/log 2) = A at *
  generalize -log ((I : ℕ)/256)*(1/log 2) = B at *
  generalize poly coeffs z = S at *
  have e1 : (A + B + e)*2^448 - ((t:ℝ)*2^348 + 2^448*S + e*2^448) = ((A - S) + (B - t/2^100))*2^448 := by
    ring
  rw [e1, abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity)]
  have s := (abs_add_le (A - S) (B - t/2^100)).trans (add_le_add p tab)
  have k : (1/2^80*(9/10) + 1/2^96 : ℝ)*2^448 ≤ 2^368 := by norm_num
  exact (mul_le_mul_of_nonneg_right s (show (0:ℝ) ≤ 2^448 by positivity)).trans k

/-! The theorem. -/

theorem word_pos {x : BitVec 32} (fx : finite x) (pos : 0 < real x) : 0 < x.toNat ∧ x.toNat < 0x7f800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have v : 0 < val x := by
    unfold real at pos
    have : (0:ℝ) < val x := by
      by_contra c
      exact absurd pos (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp c) (by positivity)))
    exact_mod_cast this
  have c := val_code x
  have l : x.toNat < 2^31 := by
    by_contra n
    have := c.2.2 (by omega)
    omega
  refine ⟨Nat.pos_of_ne_zero fun z => ?_, by omega⟩
  rw [z, show value F.n (0 % 2^31) = 0 by decide +kernel] at c
  omega

end AsIfReal.Log2

namespace AsIfReal
open AsIfReal.Log2

/-- **`as_if_log2f_cr` is correctly rounded.** For every positive finite input except 1, normal or
subnormal, the result is the binary32 number nearest to the real number `log2 x`, ties to even. -/
theorem log2f_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) (one : real x ≠ 1) :
    Rounds (logb 2 (real x)) (as_if_log2f_cr x) := by
  obtain ⟨p, t⟩ := word_pos fx pos
  obtain ⟨e, m, d, h⟩ := selected p t
  rcases h with ⟨z, h⟩ | ⟨-, h⟩
  · subst z
    have r : real x = 2^e := by rw [decoded_value d]; simp
    have ne : e ≠ 0 := by rintro rfl; exact one (by rw [r]; simp)
    obtain ⟨fw, vw⟩ := exp_word d.low d.high
    have v : logb 2 (real x) = real (expWord e) := by
      unfold real at r ⊢
      have l2 : log 2 ≠ 0 := by have := log2_low; intro h; rw [h] at this; norm_num at this
      rw [r, vw, logb, log_zpow, mul_div_assoc, div_self l2]
      push_cast; field_simp; norm_num
    rw [h, v]
    exact rounds_exact fw (by rw [vw]; omega)
  · exact rounds_of_side h (target_near d)

/-- `log2 1 = 0` is exact, with a positive sign. -/
theorem log2f_one {x : BitVec 32} (fx : finite x) (one : real x = 1) : as_if_log2f_cr x = 0#32 := by
  have v : val x = val 0x3f800000#32 := by
    rw [show val 0x3f800000#32 = 2^149 by decide +kernel]
    unfold real at one
    rw [div_eq_one_iff_eq (by positivity)] at one
    exact_mod_cast one
  rw [word_eq fx (by unfold finite; decide) v (by rw [v]; decide +kernel)]
  decide +kernel

/-- The remaining inputs. Zeros of either sign give `-inf`, `+inf` gives `+inf`,
negative numbers and `-inf` give the NaN `0x7fc00000`, and a NaN gives a NaN. -/
theorem log2f_special :
    as_if_log2f_cr 0#32 = 0xff800000#32 ∧ as_if_log2f_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_log2f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_log2f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 →
      0x7f800000 < (as_if_log2f_cr x).toNat % 2^31 := by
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
