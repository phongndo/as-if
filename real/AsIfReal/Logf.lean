import AsIfReal.LogTools
import AsIf.MathCore.LogfMain
import AsIfReal.Log2

/-!
**The C function `as_if_logf_cr` rounds `log x` correctly for every binary32 input.**

Away from 1 the kernel walks over the midpoints of the results in `AsIf.MathCore.LogfWalks`. This module proves
that the inputs whose logarithm is close to a midpoint are in the lists of the walks.
-/

open AsIf AsIf.Logf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.LogTools AsIf.Cross Real
open AsIf.Log2 (Decoded decoded word reciprocals raised raised_series cellLo cellHi)
open AsIfReal.Log
open AsIfReal.Log2 (log2_low decoded_value word_pos)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

namespace AsIfReal.Logf

/-! The polynomials. -/

theorem centers_eq : ∀ j < 65, centers.getD j 0 = lnTable.getD j 0 := by decide +kernel

theorem ln2_eq : AsIf.Logf.ln2 = AsIfReal.Log.ln2 := by decide +kernel

theorem ln_series (l : List ℤ) (x : ℚ) : ((LogTools.series l x : ℚ) : ℝ) = poly l x := by
  induction l with
  | nil => simp [LogTools.series, poly]
  | cons c l ih => simp only [LogTools.series, poly]; push_cast; rw [ih]

theorem ln_poly_near {z : ℝ} (h : |z| ≤ 77/2^13) : |log (1+z) - poly coeffs z| ≤ 1/2^80*(9/10) := by
  have pow (i : ℕ) : |z^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have term {c d : ℝ} (i : ℕ) (n : |c - d| ≤ 1/2^100) : |c*z^i - d*z^i| ≤ 1/2^100 := by
    rw [← sub_mul, abs_mul]
    calc |c - d| * |z^i| ≤ 1/2^100*1 := by gcongr; exact pow i
      _ = 1/2^100 := by ring
  have t1 := term 1 (c := (1/1)) (d := 1267650600228229401496703205376/2^100) (by norm_num [abs_le])
  have t2 := term 2 (c := -(1/2)) (d := -633825300114114700748351602688/2^100) (by norm_num [abs_le])
  have t3 := term 3 (c := (1/3)) (d := 422550200076076467165567735125/2^100) (by norm_num [abs_le])
  have t4 := term 4 (c := -(1/4)) (d := -316912650057057350374175801344/2^100) (by norm_num [abs_le])
  have t5 := term 5 (c := (1/5)) (d := 253530120045645880299340641075/2^100) (by norm_num [abs_le])
  have t6 := term 6 (c := -(1/6)) (d := -211275100038038233582783867563/2^100) (by norm_num [abs_le])
  have t7 := term 7 (c := (1/7)) (d := 181092942889747057356671886482/2^100) (by norm_num [abs_le])
  have t8 := term 8 (c := -(1/8)) (d := -158456325028528675187087900672/2^100) (by norm_num [abs_le])
  have t9 := term 9 (c := (1/9)) (d := 140850066692025489055189245042/2^100) (by norm_num [abs_le])
  have t10 := term 10 (c := -(1/10)) (d := -126765060022822940149670320538/2^100) (by norm_num [abs_le])
  have t11 := term 11 (c := (1/11)) (d := 115240963657111763772427564125/2^100) (by norm_num [abs_le])
  have s := log_series h
  have expand : poly coeffs z = 1267650600228229401496703205376/2^100*z^1 + (-633825300114114700748351602688)/2^100*z^2 +
      422550200076076467165567735125/2^100*z^3 + (-316912650057057350374175801344)/2^100*z^4 +
      253530120045645880299340641075/2^100*z^5 + (-211275100038038233582783867563)/2^100*z^6 +
      181092942889747057356671886482/2^100*z^7 + (-158456325028528675187087900672)/2^100*z^8 +
      140850066692025489055189245042/2^100*z^9 + (-126765060022822940149670320538)/2^100*z^10 +
      115240963657111763772427564125/2^100*z^11 := by
    simp only [coeffs, poly]; push_cast; ring
  rw [expand]
  have small : (1:ℝ)/2^80*(3/5) + 11*(1/2^100) ≤ 1/2^80*(9/10) := by norm_num
  clear expand h
  rw [abs_le] at *
  constructor <;> linarith [s.1, s.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, t9.1,
    t9.2, t10.1, t10.2, t11.1, t11.2]

/-- The polynomial for an input is close to its logarithm. -/
theorem ln_target_near {x : BitVec 32} {e : ℤ} {m : ℕ} (d : Decoded x e m) :
    |log (real x)*2^448 - (target ((m+2^16)/2^17) m e : ℤ)| ≤ 2^368 := by
  have b := d.bound
  have e1 := d.low
  have e2 := d.high
  have j65 : (m+2^16)/2^17 < 65 := by omega
  have near := Log2.near_center (m := m) j65 (by unfold cellLo; omega) (by unfold cellHi; omega)
  have tab := table_near j65
  have two := ln2_near
  obtain ⟨I1, I2⟩ := reciprocal_range _ j65
  unfold target arg
  rw [centers_eq _ j65, ln2_eq]
  have ser := raised_series ((((2^23+m)*reciprocals.getD ((m+2^16)/2^17) 0 : ℕ) : ℤ) - 2^31) coeffs 0 (by decide)
  generalize lnTable.getD ((m+2^16)/2^17) 0 = t at *
  generalize reciprocals.getD ((m+2^16)/2^17) 0 = I at *
  generalize AsIfReal.Log.ln2 = L at *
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
  have v : log (real x) = log (1+z) + -log ((I : ℕ)/256) + e*log 2 := by
    rw [decoded_value d, split, log_mul (by positivity) (by positivity), log_div z1.ne' (by positivity), log_zpow]
    ring
  have P : ((Poly.eval (raised 0 coeffs) ((((2^23+m)*I : ℕ) : ℤ) - 2^31) : ℤ) : ℝ) = 2^448*poly coeffs z := by
    have := congrArg (Rat.cast (K := ℝ)) ser
    rw [Rat.cast_mul, ln_series] at this
    simp only [Rat.cast_intCast, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] at this
    rw [hz]; exact this
  have p := ln_poly_near small
  have c1 : ((t*2^348 : ℤ) : ℝ) = t*2^348 := by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have c2 : ((e*(L*2^348) : ℤ) : ℝ) = e*(L*2^348) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [v, Int.cast_add, Int.cast_add, P, c1, c2]
  have el : |(e:ℝ)*(log 2 - L/2^100)| ≤ 149*(1/2^99) := by
    rw [abs_mul]
    have : |(e:ℝ)| ≤ 149 := by
      have : |e| ≤ 149 := abs_le.mpr ⟨e1, by omega⟩
      exact_mod_cast this
    gcongr
  generalize log (1+z) = A at *
  generalize -log ((I : ℕ)/256) = B at *
  generalize poly coeffs z = S at *
  have e1 : (A + B + e*log 2)*2^448 - ((t:ℝ)*2^348 + 2^448*S + e*(L*2^348)) =
      ((A - S) + (B - t/2^100) + e*(log 2 - L/2^100))*2^448 := by ring
  rw [e1, abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity)]
  have s := (abs_add_le ((A - S) + (B - t/2^100)) (e*(log 2 - L/2^100))).trans
    (add_le_add ((abs_add_le (A - S) (B - t/2^100)).trans (add_le_add p tab)) el)
  have k : (1/2^80*(9/10) + 1/2^99 + 149*(1/2^99) : ℝ)*2^448 ≤ 2^368 := by norm_num
  exact (mul_le_mul_of_nonneg_right s (show (0:ℝ) ≤ 2^448 by positivity)).trans k

/-- The same for the branch near 1. -/
theorem one_target_near {X : ℤ} (h : X.natAbs ≤ 2^18) :
    |log (1 + (X:ℝ)/2^24)*2^448 - (oneTarget X : ℤ)| ≤ 2^368 := by
  have ser := one_series X oneCoeffs 0 (by decide)
  have P : ((oneTarget X : ℤ) : ℝ) = 2^448*poly oneCoeffs ((X:ℝ)/2^24) := by
    have := congrArg (Rat.cast (K := ℝ)) ser
    rw [Rat.cast_mul, ln_series] at this
    simp only [Rat.cast_intCast, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] at this
    unfold oneTarget; exact this
  rw [P]
  have small : |(X:ℝ)/2^24| ≤ 1/2^6 := by
    have : |(X:ℝ)| ≤ 2^18 := by
      have : |X| ≤ 2^18 := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
      exact_mod_cast this
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^24 by positivity), div_le_iff₀ (by positivity)]
    exact this.trans (by norm_num)
  generalize (X:ℝ)/2^24 = z at *
  have s := abs_log_sub_add_sum_range_le (show |-z| < 1 by rw [abs_neg]; exact small.trans_lt (by norm_num)) 13
  rw [abs_neg, sub_neg_eq_add] at s
  have t : |z|^(13+1)/(1-|z|) ≤ 1/2^83 := by
    calc _ ≤ (1/2^6:ℝ)^(13+1)/(1-1/2^6) := by gcongr
      _ ≤ _ := by norm_num
  have s := s.trans t
  have last : |z^13/13| ≤ 1/2^81 := by
    rw [abs_div, abs_pow, abs_of_pos (show (0:ℝ) < 13 by norm_num)]
    calc |z|^13/13 ≤ (1/2^6)^13/13 := by gcongr
      _ ≤ _ := by norm_num
  have pow (i : ℕ) : |z^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (small.trans (by norm_num))
  have term {c d : ℝ} (i : ℕ) (n : |c - d| ≤ 1/2^100) : |c*z^i - d*z^i| ≤ 1/2^100 := by
    rw [← sub_mul, abs_mul]
    calc |c - d| * |z^i| ≤ 1/2^100*1 := by gcongr; exact pow i
      _ = 1/2^100 := by ring
  have t1 := term 1 (c := (1/1)) (d := 1267650600228229401496703205376/2^100) (by norm_num [abs_le])
  have t2 := term 2 (c := -(1/2)) (d := -633825300114114700748351602688/2^100) (by norm_num [abs_le])
  have t3 := term 3 (c := (1/3)) (d := 422550200076076467165567735125/2^100) (by norm_num [abs_le])
  have t4 := term 4 (c := -(1/4)) (d := -316912650057057350374175801344/2^100) (by norm_num [abs_le])
  have t5 := term 5 (c := (1/5)) (d := 253530120045645880299340641075/2^100) (by norm_num [abs_le])
  have t6 := term 6 (c := -(1/6)) (d := -211275100038038233582783867563/2^100) (by norm_num [abs_le])
  have t7 := term 7 (c := (1/7)) (d := 181092942889747057356671886482/2^100) (by norm_num [abs_le])
  have t8 := term 8 (c := -(1/8)) (d := -158456325028528675187087900672/2^100) (by norm_num [abs_le])
  have t9 := term 9 (c := (1/9)) (d := 140850066692025489055189245042/2^100) (by norm_num [abs_le])
  have t10 := term 10 (c := -(1/10)) (d := -126765060022822940149670320538/2^100) (by norm_num [abs_le])
  have t11 := term 11 (c := (1/11)) (d := 115240963657111763772427564125/2^100) (by norm_num [abs_le])
  have t12 := term 12 (c := -(1/12)) (d := -105637550019019116791391933781/2^100) (by norm_num [abs_le])
  have e : ∑ i ∈ Finset.range 13, (-z)^(i+1)/((i:ℝ)+1) =
      -(z^1/1 - z^2/2 + z^3/3 - z^4/4 + z^5/5 - z^6/6 + z^7/7 - z^8/8 + z^9/9 - z^10/10 + z^11/11 - z^12/12 +
      z^13/13) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at s
  have expand : poly oneCoeffs z = 1267650600228229401496703205376/2^100*z^1 + (-633825300114114700748351602688)/2^100*z^2 +
      422550200076076467165567735125/2^100*z^3 + (-316912650057057350374175801344)/2^100*z^4 +
      253530120045645880299340641075/2^100*z^5 + (-211275100038038233582783867563)/2^100*z^6 +
      181092942889747057356671886482/2^100*z^7 + (-158456325028528675187087900672)/2^100*z^8 +
      140850066692025489055189245042/2^100*z^9 + (-126765060022822940149670320538)/2^100*z^10 +
      115240963657111763772427564125/2^100*z^11 + (-105637550019019116791391933781)/2^100*z^12 := by
    simp only [oneCoeffs, poly]; push_cast; ring
  rw [expand]
  have main : |log (1+z) - (1267650600228229401496703205376/2^100*z^1 + (-633825300114114700748351602688)/2^100*z^2 +
      422550200076076467165567735125/2^100*z^3 + (-316912650057057350374175801344)/2^100*z^4 +
      253530120045645880299340641075/2^100*z^5 + (-211275100038038233582783867563)/2^100*z^6 +
      181092942889747057356671886482/2^100*z^7 + (-158456325028528675187087900672)/2^100*z^8 +
      140850066692025489055189245042/2^100*z^9 + (-126765060022822940149670320538)/2^100*z^10 +
      115240963657111763772427564125/2^100*z^11 + (-105637550019019116791391933781)/2^100*z^12)| ≤ 1/2^80 := by
    have small : (1:ℝ)/2^83 + 1/2^81 + 12*(1/2^100) ≤ 1/2^80 := by norm_num
    clear expand e t P ser
    rw [abs_le] at *
    constructor <;> linarith [s.1, s.2, last.1, last.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, t9.1,
    t9.2, t10.1, t10.2, t11.1, t11.2, t12.1, t12.2]
  generalize 1267650600228229401496703205376/2^100*z^1 + (-633825300114114700748351602688)/2^100*z^2 +
      422550200076076467165567735125/2^100*z^3 + (-316912650057057350374175801344)/2^100*z^4 +
      253530120045645880299340641075/2^100*z^5 + (-211275100038038233582783867563)/2^100*z^6 +
      181092942889747057356671886482/2^100*z^7 + (-158456325028528675187087900672)/2^100*z^8 +
      140850066692025489055189245042/2^100*z^9 + (-126765060022822940149670320538)/2^100*z^10 +
      115240963657111763772427564125/2^100*z^11 + (-105637550019019116791391933781)/2^100*z^12 = Y at *
  rw [show log (1+z)*2^448 - 2^448*Y = (log (1+z) - Y)*2^448 by ring, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^448 by positivity)]
  exact (mul_le_mul_of_nonneg_right main (show (0:ℝ) ≤ 2^448 by positivity)).trans (by norm_num)

/-! The powers of `e`. -/

/-- The logarithm of a number `m/2^128` close to 1, from the first terms of the series. -/
theorem first_power {l : List Power} {m : ℕ} {s : ℝ} (hl : l.getD 0 ⟨0, 0⟩ = ⟨m, 0⟩)
    (small : |1 - (m:ℝ)/2^128| ≤ 1/2^30) (pos : (0:ℝ) < m)
    (sum : |-((1 - (m:ℝ)/2^128) + (1 - (m:ℝ)/2^128)^2/2 + (1 - (m:ℝ)/2^128)^3/3 + (1 - (m:ℝ)/2^128)^4/4) - s| ≤ 1/2^123) :
    |plog (l.getD 0 ⟨0, 0⟩) - s| ≤ 1/2^122 := by
  have h := abs_log_sub_add_sum_range_le (small.trans_lt (by norm_num)) 4
  have t : |1 - (m:ℝ)/2^128|^(4+1)/(1-|1 - (m:ℝ)/2^128|) ≤ 1/2^123 := by
    calc _ ≤ (1/2^30:ℝ)^(4+1)/(1-1/2^30) := by gcongr
      _ ≤ _ := by norm_num
  have h := h.trans t
  rw [show 1 - (1 - (m:ℝ)/2^128) = m/2^128 by ring] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [hl]
  have e : plog ⟨m, 0⟩ = log (m/2^128) := by
    unfold plog
    rw [log_div pos.ne' (by positivity), log_two_pow]; push_cast; ring
  rw [e]
  push_cast at h
  generalize log ((m:ℝ)/2^128) = A at *
  have n : (1:ℝ)/2^122 = 1/2^123 + 1/2^123 := by norm_num
  rw [n]
  clear t small e
  generalize 1 - (m:ℝ)/2^128 = z at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, sum.1, sum.2]

theorem power_error {n : ℕ} (hn : n < 38) : (2:ℝ)^n*(1/2^122 + 1/2^122) ≤ 1/2^80 := by
  calc (2:ℝ)^n*(1/2^122 + 1/2^122) ≤ 2^37*(1/2^122 + 1/2^122) := by gcongr <;> [norm_num; omega]
    _ ≤ _ := by norm_num

theorem up_powers {n : ℕ} (hn : n < 38) : |plog (upPowers.getD n ⟨0, 0⟩) - 2^n*(1/2^31)| ≤ 1/2^80 := by
  have ok := powers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  refine (powers_up ok.1.1.1 (s := 1/2^31) (r := 1/2^122) ⟨0, 0⟩ ?_ (by rw [ok.1.2]; exact hn)).trans (power_error hn)
  exact first_power (m := 340282367079394788528796770772001838422) rfl (by norm_num [abs_le]) (by norm_num) (by norm_num [abs_le])

theorem down_powers {n : ℕ} (hn : n < 38) : |plog (downPowers.getD n ⟨0, 0⟩) - 2^n*(-(1/2^31))| ≤ 1/2^80 := by
  have ok := powers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  refine (powers_up ok.1.1.2 (s := -(1/2^31)) (r := 1/2^122) ⟨0, 0⟩ ?_ (by rw [ok.2]; exact hn)).trans (power_error hn)
  exact first_power (m := 340282366762482138471739420386372790955) rfl (by norm_num [abs_le]) (by norm_num) (by norm_num [abs_le])

/-! Inputs away from 1. -/

/-- The error of the arithmetic and the reach of the walks. -/
theorem margin_room {e : ℤ} (e1 : -149 ≤ e) (e2 : e < 128) : margin e ≤ 2^416 ∧
    ((margin e : ℝ) + 2^368)/2^448 + 400/2^60 ≤ 1/2^37 ∧
    ∀ d : ℕ, d ≤ 1 → grain (e-d) ≤ 2^23 ∧ ((margin e : ℝ) + 2^368)/2^448 + 400/2^60 ≤ grain (e-d)/2^60 := by
  have m : margin e = (reach e*30720 + 1538)*2^388 := by unfold margin gap; omega
  have r : reach e ≤ 150 := by unfold reach; split <;> omega
  have c : ((margin e : ℝ) + 2^368)/2^448 = (reach e*30720 + 1538 + 1/2^20)/2^60 := by
    rw [m]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have r' : (reach e : ℝ) ≤ 150 := by exact_mod_cast r
  refine ⟨?_, ?_, fun d hd => ⟨?_, ?_⟩⟩
  · rw [m]
    calc (reach e*30720 + 1538)*2^388 ≤ 2^28*2^388 := Nat.mul_le_mul_right _ (by omega)
      _ = 2^416 := by rw [← pow_add]
  · rw [c]
    calc ((reach e : ℝ)*30720 + 1538 + 1/2^20)/2^60 + 400/2^60 ≤ (150*30720 + 1538 + 1/2^20)/2^60 + 400/2^60 := by gcongr
      _ ≤ _ := by norm_num
  · unfold grain; split <;> omega
  · rw [c, ← add_div]
    have g : reach e*30720 + 1939 ≤ grain (e-d) := by unfold grain reach; split <;> split <;> omega
    have g : (reach e : ℝ)*30720 + 1939 ≤ grain (e-d) := by exact_mod_cast g
    gcongr
    have : (1:ℝ)/2^20 ≤ 1 := by norm_num
    linarith

theorem walk_at {i : ℕ} (hi : i < 14) : ∃ u ∈ ups, ∃ v ∈ downs, Fits (upPowers.getD · ⟨0, 0⟩) i u ∧
    Fits (downPowers.getD · ⟨0, 0⟩) i v ∧ u.blocks ≤ 256 ∧ v.blocks ≤ 256 ∧
    ((i = 13 ∧ u.blocks = 99 ∧ v.blocks = 158) ∨ (u.blocks = 256 ∧ v.blocks = 256)) := by
  have := List.all_eq_true.mp walks_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u v hu hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, v, List.mem_of_getElem? hv, walk_fits this.1.1, walk_fits this.1.2, by omega,
      by omega, by omega⟩
  · exact absurd this (by decide)

/-- The logarithm of an input away from 1 is neither small nor large. -/
theorem log_range {e : ℤ} {m : ℕ} (e1 : -149 ≤ e) (e2 : e < 128) (hm : m < 2^23) (g : generic e m = true) :
    1/2^7 + 1/2^80 ≤ |log ((1 + (m:ℝ)/2^23)*2^e)| ∧ log ((1 + (m:ℝ)/2^23)*2^e) ≤ 88.7229 ∧
      -103.2790 ≤ log ((1 + (m:ℝ)/2^23)*2^e) := by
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
  refine ⟨?_, by rw [v]; nlinarith, by rw [v]; nlinarith⟩
  have n1 : (1:ℝ)/2^7 + 1/2^80 ≤ 1/2^6 - 1/2^12 := by norm_num
  simp only [generic, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, Nat.ble_eq] at g
  by_cases p : 0 ≤ e
  · refine le_trans ?_ (le_abs_self _)
    rw [v]
    by_cases z : e = 0
    · have big : 0x20000 < m := by have := g.1; omega
      have big : (2:ℝ)^17 ≤ m := by exact_mod_cast big.le
      have b : (1:ℝ)/2^6 ≤ m/2^23 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (1:ℝ)*2^23 = 2^17*2^6 := by norm_num
          _ ≤ _ := by gcongr
      have := one_sub_inv_le_log_of_pos (show 0 < 1 + (m:ℝ)/2^23 by linarith)
      have : (1 + (m:ℝ)/2^23)⁻¹ ≤ (1 + 1/2^6)⁻¹ := by gcongr
      have : (1:ℝ)/2^6 - 1/2^12 ≤ 1 - (1 + 1/2^6)⁻¹ := by norm_num
      rw [z, Int.cast_zero, zero_mul]
      linarith
    · have : (1:ℝ) ≤ e := by exact_mod_cast (by omega : 1 ≤ e)
      have : (1:ℝ)/2^6 - 1/2^12 ≤ 0.693 := by norm_num
      nlinarith
  · refine le_trans ?_ (neg_le_abs _)
    by_cases z : e = -1
    · have big : m < 0x7c0000 := by have := g.2; omega
      have big : (m:ℝ) ≤ 0x7c0000 := by exact_mod_cast big.le
      have := log_le_sub_one_of_pos (show 0 < (1 + (m:ℝ)/2^23)*2^e by positivity)
      have b : (m:ℝ)/2^23 ≤ 0x7c0000/2^23 := by gcongr
      have : (1 + (m:ℝ)/2^23)*2^e ≤ (1 + 0x7c0000/2^23)*2^e := by gcongr
      have : (1 + 0x7c0000/2^23 : ℝ)*2^e = 1 - 1/2^6 := by rw [z]; norm_num
      linarith
    · have : (e:ℝ) ≤ -2 := by exact_mod_cast (by omega : e ≤ -2)
      have : (1:ℝ)/2^6 - 1/2^12 ≤ 0.6 := by norm_num
      rw [v]
      nlinarith

/-- **Every input away from 1**: the arithmetic selects the right word, unless the input is in the table of hard
cases. If the logarithm is close to a midpoint, then a walk lists the input, and the kernel has checked it. -/
theorem generic_inputs {x : BitVec 32} {e : ℤ} {m : ℕ} (d : Decoded x e m) (g : generic e m = true) :
    Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨ word e m ∈ hardWords := by
  have b := d.bound
  have e1 := d.low
  have e2 := d.high
  have j65 : (m+2^16)/2^17 < 65 := by omega
  have away : Away ((m+2^16)/2^17) e := by
    simp only [generic, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, Nat.ble_eq] at g
    constructor <;> intro z <;> omega
  obtain ⟨fw, vw⟩ := Log2.exp_word e1 e2
  obtain ⟨fh, fl, near⟩ := sum_near (m := m) j65 (by unfold cellLo; omega) (by unfold cellHi; omega) e1 e2 away fw vw
  have close := ln_target_near d
  obtain ⟨r1, r2, r3⟩ := log_range e1 e2 b g
  rw [← decoded_value d] at r1 r2 r3
  obtain ⟨m416, δ1, δ2⟩ := margin_room e1 e2
  have dec := decoded_value d
  generalize hP : target ((m+2^16)/2^17) m e = P at *
  -- The binade of the result.
  have p1 : 2^441 ≤ P.natAbs := by
    have a : (2:ℝ)^441 ≤ |(P:ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub (log (real x)*2^448) (P:ℝ)
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity)] at h1
      have h2 : (1/2^7 + 1/2^80)*2^448 ≤ |log (real x)| * 2^448 := by gcongr
      have h3 : ((1:ℝ)/2^7 + 1/2^80)*2^448 = 2^441 + 2^368 := by norm_num
      linarith
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← cast_two] at a
    exact Nat.cast_le.mp a
  have p2 : P.natAbs < 2^455 := by
    have a : |(P:ℝ)| < 2^455 := by
      have h1 := abs_sub_abs_le_abs_sub (P:ℝ) (log (real x)*2^448)
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^448 by positivity), abs_sub_comm] at h1
      have h0 : |log (real x)| ≤ 104 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |log (real x)| * 2^448 ≤ 104*2^448 := by gcongr
      have h3 : (104:ℝ)*2^448 + 2^368 < 2^455 := by norm_num
      linarith
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← cast_two] at a
    exact Nat.cast_lt.mp a
  obtain ⟨i, hi, q1, q2⟩ : ∃ i < 14, 2^(441+i) ≤ P.natAbs ∧ P.natAbs < 2^(442+i) := by
    have P0 : P.natAbs ≠ 0 := by
      have : 0 < 2^441 := by positivity
      omega
    have l1 := (Nat.le_log2 P0).mpr p1
    have l2 := (Nat.log2_lt P0).mpr p2
    refine ⟨P.natAbs.log2 - 441, by omega, ?_, ?_⟩
    · rw [show 441 + (P.natAbs.log2 - 441) = P.natAbs.log2 by omega]; exact Nat.log2_self_le P0
    · rw [show 442 + (P.natAbs.log2 - 441) = P.natAbs.log2 + 1 by omega]; exact Nat.lt_log2_self
  clear p1 p2
  have H1 : 2^(441+i) = 2^24*2^(448-(31-i)) := by rw [← pow_add]; congr 1; omega
  have H2 : 2^(442+i) = 2^25*2^(448-(31-i)) := by rw [← pow_add]; congr 1; omega
  rw [H1] at q1
  rw [H2] at q2
  have fine : 2*margin e ≤ 2^(448-(31-i)) := by
    have : 2^417 ≤ 2^(448-(31-i)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2^417 = 2*2^416 := by rw [pow_succ, mul_comm]
    omega
  by_cases far : ∀ z : ℤ, z % 2 = 1 → margin e ≤ (P - z*((2^(448-(31-i)) : ℕ) : ℤ)).natAbs
  · left
    unfold roundC
    exact side_of_sweep (P := P) (D := margin e) fh fl (a := 31-i) (by omega) near fine far q1 q2.le
  -- The logarithm is close to a midpoint.
  simp only [not_forall, not_le] at far
  obtain ⟨z, odd, hit⟩ := far
  have hH : 0 < 2^(448-(31-i)) := by positivity
  have hHr : (2:ℝ)^448*2^i*(1/2^31) = ((2^(448-(31-i)) : ℕ) : ℝ) := by
    rw [cast_two, show 448-(31-i) = 417+i by omega, pow_add]
    norm_num
    ring
  generalize 2^(448-(31-i)) = H at *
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
  have dist : |log (real x) - z*(2^i*(1/2^31))| ≤ ((margin e : ℝ) + 2^368)/2^448 := by
    have h1 : |(P:ℝ) - z*H| ≤ margin e := by
      have : |P - z*(H:ℤ)| ≤ (margin e : ℤ) := by rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr hit.le
      have := (Int.cast_le (R := ℝ)).mpr this
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using this
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (show (0:ℝ) < 2^448 by positivity), ← abs_mul]
    have h2 := abs_add_le (log (real x)*2^448 - (P:ℝ)) ((P:ℝ) - z*H)
    have e : (log (real x) - z*(2^i*(1/2^31)))*2^448 = (log (real x)*2^448 - P) + (P - z*H) := by rw [← hHr]; ring
    rw [e]
    linarith
  have value : real x = ((2^23+m : ℕ) : ℝ)*2^(e-23) := by
    rw [dec, zpow_sub₀ (by norm_num), Nat.cast_add, cast_two]
    norm_num
    ring
  obtain ⟨u, hu, v, hv, fu, fv, bu, bv, blocks⟩ := walk_at hi
  have finish {w : Walk} (all : w.hits.all hitOk = true)
      (lists : ∃ d : ℕ, d ≤ 1 ∧ (t, (2^23+m)*2^d, e-d) ∈ w.hits) :
      Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨ word e m ∈ hardWords := by
    obtain ⟨k, k1, mem⟩ := lists
    have := hit_sound (List.all_eq_true.mp all _ mem) (m := m) (d := k) b k1 rfl
      (by rwa [Int.sub_add_cancel]) (by rwa [Int.sub_add_cancel]) (by rwa [Int.sub_add_cancel])
      (by rw [Int.sub_add_cancel]; exact d.valid)
    rwa [Int.sub_add_cancel] at this
  rw [← hP]
  have δ0 : ((margin e : ℝ) + 2^368)/2^448 ≤ 1/2^37 := by
    have : (0:ℝ) ≤ 400/2^60 := by positivity
    linarith
  have small : (1:ℝ)/2^37 ≤ 1/2^30 := by norm_num
  rcases lt_or_ge 0 z with s | s
  · have cz : (z:ℝ) = 2^24 + 2*t + 1 := by exact_mod_cast (by omega : z = 2^24 + 2*(t:ℤ) + 1)
    rw [cz] at dist
    refine finish (ups_hits u hu) (walk_lists fu (ups_clear u hu) (s := 1/2^31) (fun n hn => up_powers (by omega)) bu
      ?_ (by omega) (by omega) (by rw [← value, mul_assoc]; exact dist) δ1 δ2)
    rcases blocks with ⟨rfl, bu, -⟩ | ⟨bu, -⟩ <;> rw [bu]
    · have h := (abs_le.mp dist).1
      have n2 : (88.7229:ℝ) + 1/2^30 ≤ (2^24 + 2*3244031)*(2^13*(1/2^31)) := by norm_num
      have : (2^24 + 2*(t:ℝ) + 1)*(2^13*(1/2^31)) ≤ (2^24 + 2*3244031)*(2^13*(1/2^31)) := by linarith
      have := le_of_mul_le_mul_right this (by positivity)
      have : (t:ℝ) < 3244032 := by linarith
      have : t < 3244032 := by exact_mod_cast this
      omega
    · omega
  · have cz : (z:ℝ) = -(2^24 + 2*t + 1) := by exact_mod_cast (by omega : z = -(2^24 + 2*(t:ℤ) + 1))
    rw [cz] at dist
    refine finish (downs_hits v hv) (walk_lists fv (downs_clear v hv) (s := -(1/2^31)) (fun n hn => down_powers (by omega)) bv
      ?_ (by omega) (by omega) (by
        rw [← value]
        rwa [show (2^24 + 2*(t:ℝ) + 1)*2^i*-(1/2^31) = -(2^24 + 2*t + 1)*(2^i*(1/2^31)) by ring]) δ1 δ2)
    rcases blocks with ⟨rfl, -, bv⟩ | ⟨-, bv⟩ <;> rw [bv]
    · have h := (abs_le.mp dist).2
      have n2 : (103.2790:ℝ) + 1/2^30 ≤ (2^24 + 2*5177343)*(2^13*(1/2^31)) := by norm_num
      have : (2^24 + 2*(t:ℝ) + 1)*(2^13*(1/2^31)) ≤ (2^24 + 2*5177343)*(2^13*(1/2^31)) := by linarith
      have := le_of_mul_le_mul_right this (by positivity)
      have : (t:ℝ) < 5177344 := by linarith
      have : t < 5177344 := by exact_mod_cast this
      omega
    · omega

/-! The theorem. -/

/-- Close to 1 the C function takes `x-1` without an error. -/
theorem near_one {x : BitVec 32} (lo : 0x3f7c0000 ≤ x.toNat) (hi : x.toNat ≤ 0x3f820000) (one : x.toNat ≠ 0x3f800000) :
    Rounds (log (real x)) (as_if_logf_cr x) := by
  have v : val x = value F.n x.toNat := Log2.val_pos (by omega)
  obtain ⟨X, hX, small, ne, shape⟩ : ∃ X : ℤ, val x = 2^149 + X*2^125 ∧ X.natAbs ≤ 2^18 ∧ X ≠ 0 ∧
      ((∃ n : ℕ, 0 < n ∧ X = n*stride false ∧ n*(stride false).natAbs ≤ 2^18) ∨
        ∃ n : ℕ, 0 < n ∧ X = n*stride true ∧ n*(stride true).natAbs ≤ 2^18) := by
    rw [v, value_fields (by omega)]
    by_cases s : 0x3f800000 ≤ x.toNat
    · refine ⟨((x.toNat - 0x3f800000 : ℕ) : ℤ)*2, ?_, by omega, by omega, .inl ⟨x.toNat - 0x3f800000, by omega, rfl, ?_⟩⟩
      · rw [show x.toNat/2^23 - 1 = 126 by omega, show x.toNat % 2^23 = x.toNat - 0x3f800000 by omega]
        push_cast; ring
      · change _*2 ≤ _; omega
    · refine ⟨((0x3f800000 - x.toNat : ℕ) : ℤ)*(-1), ?_, by omega, by omega, .inr ⟨0x3f800000 - x.toNat, by omega, rfl, ?_⟩⟩
      · rw [show x.toNat/2^23 - 1 = 125 by omega,
          show 2^23 + x.toNat % 2^23 = 2^24 - (0x3f800000 - x.toNat) by omega]
        have : 0x3f800000 - x.toNat ≤ 2^24 := by omega
        rw [Nat.cast_mul, Nat.cast_sub this]
        push_cast; ring
      · change _*1 ≤ _; omega
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have sub := (sub_result fx (show finite 0x3f800000#32 by unfold finite; decide)).exact (by
    rw [hX, show val 0x3f800000#32 = 2^149 by decide +kernel]
    exact fits_of X.natAbs 125 (by rw [show 2^149 + X*2^125 - 2^149 = X*2^125 by ring, Int.natAbs_mul]; rfl)
      (by omega) (by omega))
  rw [hX, show val 0x3f800000#32 = 2^149 by decide +kernel, show 2^149 + X*2^125 - 2^149 = X*2^125 by ring] at sub
  have r : real x = 1 + (X:ℝ)/2^24 := by unfold real; rw [hX]; push_cast; field_simp; ring
  rw [near_branch lo hi one, r]
  refine rounds_of_side ?_ (one_target_near small)
  rcases shape with ⟨n, n0, hn, top⟩ | ⟨n, n0, hn, top⟩
  · rw [hn] at sub ⊢; exact one_sound sub.1 sub.2 n0 top
  · rw [hn] at sub ⊢; exact one_sound sub.1 sub.2 n0 top

end AsIfReal.Logf

namespace AsIfReal
open AsIfReal.Logf

/-- **`as_if_logf_cr` is correctly rounded.** For every positive finite input except 1, normal or
subnormal, the result is the binary32 number nearest to the real number `log x`, ties to even. -/
theorem logf_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) (one : real x ≠ 1) :
    Rounds (log (real x)) (as_if_logf_cr x) := by
  obtain ⟨p, t⟩ := word_pos fx pos
  have ne : x.toNat ≠ 0x3f800000 := by
    intro h
    apply one
    rw [show x = 0x3f800000#32 from BitVec.eq_of_toNat_eq h]
    unfold real
    rw [show val 0x3f800000#32 = 2^149 by decide +kernel]
    rw [Int.cast_pow, Int.cast_ofNat, div_self (by positivity)]
  by_cases near : 0x3f7c0000 ≤ x.toNat ∧ x.toNat ≤ 0x3f820000
  · exact near_one near.1 near.2 ne
  obtain ⟨e, m, d⟩ := decoded p t
  refine rounds_of_side ?_ (ln_target_near d)
  by_cases hard : x ∈ hardWords
  · have := List.all_eq_true.mp entries_ok x hard
    unfold entryOk at this
    dsimp only at this
    rw [d.frac, d.exp] at this
    exact side_of_check this
  rw [ordinary p t near hard, outcome_eq d]
  refine (generic_inputs d ?_).resolve_right (by rw [← d.word]; exact hard)
  -- The fields of an input away from 1.
  have w := congrArg BitVec.toNat d.word
  have b := d.bound
  simp only [generic, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, Nat.ble_eq]
  unfold word at w
  constructor
  · rintro ⟨rfl, h⟩
    rw [ite_eq_left (by omega), toNat_small (by omega)] at w
    exact near ⟨by omega, by omega⟩
  · rintro ⟨rfl, h⟩
    rw [ite_eq_left (by omega), toNat_small (by omega)] at w
    exact near ⟨by omega, by omega⟩

theorem logf_one {x : BitVec 32} (fx : finite x) (one : real x = 1) : as_if_logf_cr x = 0#32 := by
  have v : val x = val 0x3f800000#32 := by
    rw [show val 0x3f800000#32 = 2^149 by decide +kernel]
    unfold real at one
    rw [div_eq_one_iff_eq (by positivity)] at one
    exact_mod_cast one
  rw [word_eq fx (by unfold finite; decide) v (by rw [v]; decide +kernel)]
  exact of_one

/-- The remaining inputs. Zeros of either sign give `-inf`, `+inf` gives `+inf`,
negative numbers and `-inf` give the NaN `0x7fc00000`, and a NaN gives a NaN. -/
theorem logf_special :
    as_if_logf_cr 0#32 = 0xff800000#32 ∧ as_if_logf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_logf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_logf_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 →
      0x7f800000 < (as_if_logf_cr x).toNat % 2^31 := by
  refine ⟨of_zero.1, of_zero.2, of_infinity, fun x h1 h2 => ?_, fun x h => ?_⟩
  · rw [of_invalid (by omega) (by omega), ite_eq_right (by omega)]
  have lt := x.isLt
  rw [of_invalid (by omega) (by omega), ite_eq_left h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
