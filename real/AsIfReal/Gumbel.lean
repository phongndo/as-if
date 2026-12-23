import AsIfReal.AtOver
import AsIfReal.Expm1
import AsIfReal.LogNormPdf
import Mathlib.Analysis.Complex.ExponentialBounds
import AsIf.MathCore.GumbelAll

/-!
**The C function `as_if_gumbel_cdff_cr` rounds the distribution function of the Gumbel distribution correctly for every
binary32 input.**

The function is `exp (-exp (-x))`. The error of the two double-word exponentials is relative and at most
`(E*(21 + 5*|x|) + 18 + 5*E)/2^48` for `E = exp (-x)`, up to the next powers of two. The sweeps show that the result is
farther from every midpoint, except for listed inputs that the kernel evaluates.
-/

namespace AsIfReal.Gumbel
open AsIf AsIf.Gumbel AsIf.MathCore AsIf.EFT.Lane
open AsIf.Grid hiding value step
open AsIf.Alg Real
open AsIf.Exp2 (entry)

set_option maxRecDepth 10000
set_option exponentiation.threshold 700
set_option linter.constructorNameAsVariable false

/-- `exp (-exp (-x))`. -/
noncomputable def G (x : ℝ) : ℝ := exp (-exp (-x))

theorem G_pos (x : ℝ) : 0 < G x := exp_pos _
theorem G_mono {x y : ℝ} (h : x ≤ y) : G x ≤ G y := exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (neg_le_neg h)))

/-! ### The numbers of the kernel -/

theorem U_eq : U = 2^100 := units_ok.1

theorem div_unit (a b : ℕ) : |((a*b/U : ℕ) : ℝ)/2^100 - a/2^100*(b/2^100)| ≤ 1/2^100 := by
  rw [U_eq]
  have l : (((a*b/2^100 : ℕ)) : ℝ)*2^100 ≤ a*b := by exact_mod_cast Nat.div_mul_le_self (a*b) (2^100)
  have h : (a*b : ℝ) < ((a*b/2^100 : ℕ) : ℝ)*2^100 + 2^100 := by
    exact_mod_cast Nat.lt_div_mul_add (a := a*b) (b := 2^100) (Nat.two_pow_pos _)
  generalize ((a*b/2^100 : ℕ) : ℝ) = q at *
  have p : (0:ℝ) < 2^100 := by positivity
  have e : (a:ℝ)/2^100*(b/2^100) = a*b/2^100/2^100 := by ring
  have l := (le_div_iff₀ p).mpr l
  have h : (a*b : ℝ)/2^100 < q+1 := by rw [div_lt_iff₀ p]; linarith
  rw [e, ← sub_div, abs_div, abs_of_pos p, div_le_div_iff_of_pos_right p, abs_le]
  constructor <;> linarith

/-- A quotient of natural numbers, rounded down. -/
theorem floor_near (a : ℕ) {b : ℕ} (hb : 0 < b) : |((a/b : ℕ) : ℝ) - a/b| ≤ 1 := by
  have B : (0:ℝ) < b := by exact_mod_cast hb
  have l : ((a/b : ℕ) : ℝ) ≤ a/b := Nat.cast_div_le
  have h : (a:ℝ)/b < ((a/b : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ B]
    have := Nat.lt_div_mul_add (a := a) hb
    have : (a:ℝ) < ((a/b : ℕ) : ℝ)*b + b := by exact_mod_cast this
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- One step of the series: `r` is close to `ρ`. -/
theorem rise_step {c V : ℕ} {l : List ℕ} {a w ρ : ℝ} (hc : |(c:ℝ)/2^100 - a| ≤ 1/2^100)
    (hr : |((rise l V : ℕ) : ℝ)/2^100 - ρ| ≤ 3/2^100) (hV : (V:ℝ)/2^100 = w) (w0 : 0 ≤ w) (w1 : w ≤ 1/64) :
    |((rise (c::l) V : ℕ) : ℝ)/2^100 - (a + w*ρ)| ≤ 3/2^100 := by
  have d := div_unit V (rise l V)
  rw [rise, Nat.cast_add, add_div]
  rw [hV] at d
  generalize ((V*rise l V/U : ℕ) : ℝ)/2^100 = q at *
  generalize ((rise l V : ℕ) : ℝ)/2^100 = r at *
  generalize (c:ℝ)/2^100 = c at *
  have m : |w*r - w*ρ| ≤ 1/64*(3/2^100) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg w0]; gcongr
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith [hc.1, hc.2, d.1, d.2, m.1, m.2]

/-- The first twelve terms of the exponential series. -/
noncomputable def expSeries (w : ℝ) : ℝ := 1 + w*(1 + w*(1/2 + w*(1/6 + w*(1/24 + w*(1/120 + w*(1/720 + w*(1/5040 +
  w*(1/40320 + w*(1/362880 + w*(1/3628800 + w*(1/39916800 + w*0)))))))))))

theorem series_exp {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1/64) : |expSeries w - exp w| ≤ 1/2^100 := by
  have b := exp_bound (x := w) (by rw [abs_of_nonneg w0]; linarith) (n := 12) (by norm_num)
  have e : expSeries w = ∑ m ∈ Finset.range 12, w^m/(m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, expSeries]
    push_cast; ring
  rw [e, abs_sub_comm]
  refine b.trans ?_
  rw [abs_of_nonneg w0]
  calc _ ≤ (1/64:ℝ)^12*((Nat.succ 12 : ℕ)/((Nat.factorial 12 : ℕ)*(12:ℕ)) : ℝ) := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

theorem rise_near {V : ℕ} {w : ℝ} (hV : (V:ℝ)/2^100 = w) (w0 : 0 ≤ w) (w1 : w ≤ 1/64) :
    |((rise facts V : ℕ) : ℝ)/2^100 - exp w| ≤ 4/2^100 := by
  have r12 : |((rise [] V : ℕ) : ℝ)/2^100 - 0| ≤ 3/2^100 := by rw [rise]; norm_num
  have r11 := rise_step (c := 31757320231787853773265) (a := 1/39916800) (by rw [abs_le]; norm_num) r12 hV w0 w1
  have r10 := rise_step (c := 349330522549666391505925) (a := 1/3628800) (by rw [abs_le]; norm_num) r11 hV w0 w1
  have r9 := rise_step (c := 3493305225496663915059257) (a := 1/362880) (by rw [abs_le]; norm_num) r10 hV w0 w1
  have r8 := rise_step (c := 31439747029469975235533313) (a := 1/40320) (by rw [abs_le]; norm_num) r9 hV w0 w1
  have r7 := rise_step (c := 251517976235759801884266509) (a := 1/5040) (by rw [abs_le]; norm_num) r8 hV w0 w1
  have r6 := rise_step (c := 1760625833650318613189865563) (a := 1/720) (by rw [abs_le]; norm_num) r7 hV w0 w1
  have r5 := rise_step (c := 10563755001901911679139193378) (a := 1/120) (by rw [abs_le]; norm_num) r6 hV w0 w1
  have r4 := rise_step (c := 52818775009509558395695966890) (a := 1/24) (by rw [abs_le]; norm_num) r5 hV w0 w1
  have r3 := rise_step (c := 211275100038038233582783867562) (a := 1/6) (by rw [abs_le]; norm_num) r4 hV w0 w1
  have r2 := rise_step (c := 633825300114114700748351602688) (a := 1/2) (by rw [abs_le]; norm_num) r3 hV w0 w1
  have r1 := rise_step (c := 1267650600228229401496703205376) (a := 1) (by rw [abs_le]; norm_num) r2 hV w0 w1
  have r0 := rise_step (c := 1267650600228229401496703205376) (a := 1) (by rw [abs_le]; norm_num) r1 hV w0 w1
  have r0 : |((rise facts V : ℕ) : ℝ)/2^100 - expSeries w| ≤ 3/2^100 := r0
  have s := series_exp w0 w1
  have := abs_sub_le (((rise facts V : ℕ) : ℝ)/2^100) (expSeries w) (exp w)
  have e : (3:ℝ)/2^100 + 1/2^100 = 4/2^100 := by ring
  linarith

/-- A mantissa of the kernel. The number `y` is close to `V/2^100`. -/
theorem mant_near {j V : ℕ} (hj : j < 64) (hV : V ≤ 2^94) {y δ : ℝ} (near : |(V:ℝ)/2^100 - y| ≤ δ) (hδ : δ ≤ 1/2^80) :
    |((entry j*rise facts V/U : ℕ) : ℝ)/2^100 - 2^((j:ℝ)/64)*exp y| ≤ 2^((j:ℝ)/64)*exp y*(1001/1000*δ + 12/2^100) := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans near
  obtain ⟨w, hw⟩ : ∃ w, (V:ℝ)/2^100 = w := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [← hw]; positivity
  have w1 : w ≤ 1/64 := by
    have : (V:ℝ) ≤ 2^94 := by exact_mod_cast hV
    rw [← hw, div_le_iff₀ (by positivity)]
    exact this.trans (le_of_eq (by norm_num))
  have r := rise_near hw w0 w1
  have d := div_unit (entry j) (rise facts V)
  have tn := entry_near hj
  have t1 : (1:ℝ) ≤ 2^((j:ℝ)/64) := one_le_rpow (by norm_num) (by positivity)
  have t2 : (2:ℝ)^((j:ℝ)/64) ≤ 2 := by
    calc (2:ℝ)^((j:ℝ)/64) ≤ 2^(1:ℝ) := by
          apply rpow_le_rpow_of_exponent_le (by norm_num)
          rw [div_le_one (by norm_num)]; exact_mod_cast hj.le
      _ = 2 := rpow_one _
  have e1 : exp w ≤ 1.02 := by
    have := abs_exp_sub_one_le (x := w) (by rw [abs_of_nonneg w0]; linarith)
    rw [abs_of_nonneg w0] at this
    have := abs_le.mp this
    have b := exp_bound (x := w) (by rw [abs_of_nonneg w0]; linarith) (n := 2) (by norm_num)
    rw [abs_of_nonneg w0] at b
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
    have := (abs_le.mp b).2
    have : w^2 ≤ (1/64)^2 := by gcongr
    norm_num at *
    linarith
  have ew : 1 ≤ exp w := one_le_exp w0
  rw [hw] at near
  -- The exponentials of `w` and `y`.
  have ey : |exp w - exp y| ≤ exp y*(1001/1000*δ) := by
    have n : |w - y| ≤ 1 := near.trans (hδ.trans (by norm_num))
    have q := abs_exp_sub_one_sub_id_le n
    rw [show exp w - exp y = exp y*(exp (w-y) - 1) by rw [mul_sub, ← exp_add]; ring_nf, abs_mul, abs_of_pos (exp_pos _)]
    gcongr
    have s : (w-y)^2 ≤ 1/2^80*δ := by
      rw [← sq_abs, sq]
      exact mul_le_mul (near.trans hδ) near (abs_nonneg _) (by norm_num)
    have s' : 1/2^80*δ ≤ 1/1000*δ := by gcongr; norm_num
    have := abs_sub_abs_le_abs_sub (exp (w-y) - 1) (w-y)
    rw [show exp (w-y) - 1 - (w-y) = exp (w-y) - 1 - (w-y) from rfl] at this
    linarith
  have ey1 : 99/100 ≤ exp y := by
    have := (abs_le.mp near).2
    have := add_one_le_exp y
    have : (1:ℝ)/2^80 ≤ 1/100 := by norm_num
    linarith
  generalize (2:ℝ)^((j:ℝ)/64) = t at *
  generalize ((entry j : ℕ) : ℝ)/2^100 = T at *
  generalize ((rise facts V : ℕ) : ℝ)/2^100 = R at *
  generalize ((entry j*rise facts V/U : ℕ) : ℝ)/2^100 = Q at *
  generalize exp w = W at *
  generalize exp y = Y at *
  -- The rounding errors are at most `11/2^100`, and `t*Y` is at least 0.99.
  have a1 : |T*R - t*W| ≤ 10/2^100 := by
    rw [show T*R - t*W = -((t-T)*W) + t*(R-W) - (t-T)*(R-W) by ring]
    have b1 : |(t-T)*W| ≤ 1/2^100*1.02 := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ W)]; gcongr
    have b2 : |t*(R-W)| ≤ 2*(4/2^100) := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]; gcongr
    have b3 : |(t-T)*(R-W)| ≤ 1/2^100*(4/2^100) := by rw [abs_mul]; gcongr
    rw [abs_le] at *
    norm_num at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have a2 : |t*W - t*Y| ≤ t*(Y*(1001/1000*δ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]; gcongr
  have a3 : (99/100 : ℝ) ≤ t*Y := by
    calc (99/100 : ℝ) = 1*(99/100) := by norm_num
      _ ≤ t*Y := by gcongr
  have a4 : (11:ℝ)/2^100 ≤ t*Y*(12/2^100) := by
    calc (11:ℝ)/2^100 ≤ 99/100*(12/2^100) := by norm_num
      _ ≤ _ := by gcongr
  have a5 : (10:ℝ)/2^100 + 1/2^100 = 11/2^100 := by ring
  have a6 : t*Y*(1001/1000*δ + 12/2^100) = t*(Y*(1001/1000*δ)) + t*Y*(12/2^100) := by ring
  rw [a6]
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, d.1, d.2]

theorem ln2_close : |(AsIf.Gumbel.ln2:ℝ)/2^100 - log 2| ≤ 1/2^99 := by
  have h := AsIfReal.ln2_near
  unfold AsIfReal.ln2 at h
  unfold AsIf.Gumbel.ln2
  rw [abs_sub_comm]
  push_cast; exact h

theorem log2_low : 0.69 ≤ log 2 := by have := log_two_gt_d9; linarith

theorem ln2_pos : 0 < AsIf.Gumbel.ln2 := by decide +kernel
theorem ln2_size : AsIf.Gumbel.ln2 ≤ 2^100 ∧ 64*2^94 = 2^100 := by decide +kernel

/-- **`e^z` in the kernel.** -/
theorem grow_near {Z : ℕ} (hZ : Z ≤ 2^108) {z : ℝ} (e : z = Z/2^100) :
    |((growM Z*2^(growN Z/64) : ℕ) : ℝ)/2^100 - exp z| ≤ exp z*((3*z + 14)/2^100) := by
  have L := ln2_pos
  obtain ⟨n, hn⟩ : ∃ n, growN Z = n := ⟨_, rfl⟩
  have n1 : n*AsIf.Gumbel.ln2 ≤ 64*Z := by rw [← hn]; exact Nat.div_mul_le_self _ _
  have n2 : 64*Z < n*AsIf.Gumbel.ln2 + AsIf.Gumbel.ln2 := by rw [← hn]; exact Nat.lt_div_mul_add L
  have z0 : 0 ≤ z := by rw [e]; positivity
  have zb : z ≤ 2^8 := by
    rw [e, div_le_iff₀ (by positivity)]
    have : (Z:ℝ) ≤ 2^108 := by exact_mod_cast hZ
    exact this.trans (le_of_eq (by norm_num))
  have lc := ln2_close
  have ll := log2_low
  have LL : (0.68:ℝ) ≤ (AsIf.Gumbel.ln2:ℝ)/2^100 := by have := (abs_le.mp lc).1; linarith
  have n64 : (n:ℝ)/64 ≤ 1.471*z := by
    have a : (n*AsIf.Gumbel.ln2 : ℝ) ≤ 64*Z := by exact_mod_cast n1
    have b : (n:ℝ)*((AsIf.Gumbel.ln2:ℝ)/2^100) ≤ 64*z := by rw [e]; rw [← mul_div_assoc, ← mul_div_assoc]; gcongr
    have c : (n:ℝ)*0.68 ≤ n*((AsIf.Gumbel.ln2:ℝ)/2^100) := by gcongr
    rw [div_le_iff₀ (by norm_num)]
    linarith
  -- The reduced argument.
  obtain ⟨V, hv⟩ : ∃ V, (64*Z - n*AsIf.Gumbel.ln2)/64 = V := ⟨_, rfl⟩
  have near : |(V:ℝ)/2^100 - (z - n/64*log 2)| ≤ (3*z + 1)/2^100 := by
    have f := floor_near (64*Z - n*AsIf.Gumbel.ln2) (show 0 < 64 by norm_num)
    rw [hv, Nat.cast_sub n1] at f
    push_cast at f
    have g : |(n:ℝ)/64*((AsIf.Gumbel.ln2:ℝ)/2^100 - log 2)| ≤ 1.471*z*(1/2^99) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have h : |((V:ℝ) - (64*Z - n*AsIf.Gumbel.ln2)/64)/2^100| ≤ 1/2^100 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]; gcongr
    have k : (V:ℝ)/2^100 - (z - n/64*log 2) = ((V:ℝ) - (64*Z - n*AsIf.Gumbel.ln2)/64)/2^100 - (n:ℝ)/64*((AsIf.Gumbel.ln2:ℝ)/2^100 - log 2) := by
      rw [e]; ring
    rw [k]
    refine (abs_sub _ _).trans ((add_le_add h g).trans ?_)
    have : (1.471:ℝ)*z*(1/2^99) ≤ 3*z/2^100 := by
      have : (1.471:ℝ)*z*(1/2^99) = 2.942*z/2^100 := by norm_num; ring
      rw [this]; gcongr; norm_num
    rw [add_div]; linarith
  have M := mant_near (j := n%64) (V := V) (by omega) (by rw [← hv]; have := ln2_size; omega) near (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have whole : exp z = 2^(n/64)*((2:ℝ)^(((n%64 : ℕ) : ℝ)/64)*exp (z - n/64*log 2)) := by
    rw [rpow_def_of_pos (by norm_num), ← exp_add, ← rpow_natCast, rpow_def_of_pos (by norm_num), ← exp_add]
    congr 1
    have : (n:ℝ) = 64*((n/64 : ℕ) : ℝ) + ((n%64 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod n 64).symm
    rw [this]; ring
  unfold growM
  rw [hn, hv, whole, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm _ ((2:ℝ)^(n/64)), mul_div_assoc, ← mul_sub, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^(n/64) by positivity), mul_assoc]
  gcongr
  refine M.trans ?_
  gcongr
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **`e^-z` in the kernel.** -/
theorem fall_near {Z : ℕ} (hZ : Z ≤ 2^108) {z : ℝ} (e : z = Z/2^100) :
    |((fallM Z : ℕ) : ℝ)/2^100/2^fallQ Z - exp (-z)| ≤ exp (-z)*((3*z + 17)/2^100) := by
  have L := ln2_pos
  obtain ⟨n, hn⟩ : ∃ n, fallN Z = n := ⟨_, rfl⟩
  have n1 : 64*Z < n*AsIf.Gumbel.ln2 := by
    rw [← hn, fallN, Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add L
  have n2 : n*AsIf.Gumbel.ln2 ≤ 64*Z + AsIf.Gumbel.ln2 := by
    rw [← hn, fallN, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have z0 : 0 ≤ z := by rw [e]; positivity
  have zb : z ≤ 2^8 := by
    rw [e, div_le_iff₀ (by positivity)]
    have : (Z:ℝ) ≤ 2^108 := by exact_mod_cast hZ
    exact this.trans (le_of_eq (by norm_num))
  have lc := ln2_close
  have ll := log2_low
  have LL : (0.68:ℝ) ≤ (AsIf.Gumbel.ln2:ℝ)/2^100 := by have := (abs_le.mp lc).1; linarith
  have n64 : (n:ℝ)/64 ≤ 1.471*z + 1/64 := by
    have a : (n*AsIf.Gumbel.ln2 : ℝ) ≤ 64*Z + AsIf.Gumbel.ln2 := by exact_mod_cast n2
    have b : ((n:ℝ)-1)*((AsIf.Gumbel.ln2:ℝ)/2^100) ≤ 64*z := by
      rw [e, ← mul_div_assoc, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have n0 : (1:ℝ) ≤ n := by
      have : 1 ≤ n := by rw [← hn, fallN]; exact Nat.le_add_left 1 _
      exact_mod_cast this
    have c : ((n:ℝ)-1)*0.68 ≤ (n-1)*((AsIf.Gumbel.ln2:ℝ)/2^100) := by gcongr
    rw [div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨V, hv⟩ : ∃ V, (n*AsIf.Gumbel.ln2 - 64*Z)/64 = V := ⟨_, rfl⟩
  have near : |(V:ℝ)/2^100 - (n/64*log 2 - z)| ≤ (3*z + 2)/2^100 := by
    have f := floor_near (n*AsIf.Gumbel.ln2 - 64*Z) (show 0 < 64 by norm_num)
    rw [hv, Nat.cast_sub n1.le] at f
    push_cast at f
    have g : |(n:ℝ)/64*((AsIf.Gumbel.ln2:ℝ)/2^100 - log 2)| ≤ (1.471*z + 1/64)*(1/2^99) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have h : |((V:ℝ) - (n*AsIf.Gumbel.ln2 - 64*Z)/64)/2^100| ≤ 1/2^100 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]; gcongr
    have k : (V:ℝ)/2^100 - (n/64*log 2 - z) = ((V:ℝ) - (n*AsIf.Gumbel.ln2 - 64*Z)/64)/2^100 + (n:ℝ)/64*((AsIf.Gumbel.ln2:ℝ)/2^100 - log 2) := by
      rw [e]; ring
    rw [k]
    refine (abs_add_le _ _).trans ((add_le_add h g).trans ?_)
    have : (1:ℝ)/2^100 + (1.471*z + 1/64)*(1/2^99) = (2.942*z + 1.03125)/2^100 := by norm_num; ring
    rw [this]; gcongr <;> norm_num
  obtain ⟨Q, hQ⟩ : ∃ Q, fallQ Z = Q := ⟨_, rfl⟩
  have q1 : n ≤ 64*Q ∧ 64*Q - n < 64 := by rw [← hQ, fallQ, hn]; omega
  have M := mant_near (j := 64*Q - n) (V := V) q1.2 (by rw [← hv]; have := ln2_size; omega) near (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have whole : exp (-z) = (2:ℝ)^(((64*Q - n : ℕ) : ℝ)/64)*exp (n/64*log 2 - z)/2^Q := by
    rw [eq_div_iff (by positivity), rpow_def_of_pos (by norm_num), ← exp_add, ← rpow_natCast, rpow_def_of_pos (by norm_num),
      ← exp_add]
    congr 1
    rw [Nat.cast_sub q1.1]; push_cast; ring
  unfold fallM
  rw [hQ, hn, hv, whole, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^Q by positivity), div_mul_eq_mul_div _ ((2:ℝ)^Q)]
  gcongr
  refine M.trans ?_
  gcongr
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### The cubic -/

/-- The first terms of `exp (-E*(e^t-1))`. -/
noncomputable def P (E t : ℝ) : ℝ := 1 - E*t + (E^2-E)/2*t^2 - (E^3-3*E^2+E)/6*t^3

/-- The rest of the Taylor series of `exp (-E*(e^t-1))`. -/
theorem quartic {E t : ℝ} (hE : 0 ≤ E) (ht : |t| ≤ 1/64) (hEt : E * |t| ≤ 1/31.9) :
    |exp (-(E*(exp t - 1))) - P E t| ≤ |t|^4*(E^4 + 7*E^3 + 8*E^2 + 2*E)/22.5 := by
  obtain ⟨s, hs⟩ : ∃ s, |t| = s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, exp t - 1 = q := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [← hs]; exact abs_nonneg _
  -- `e^t - 1` to the fourth order.
  have r1 : |q - (t + t^2/2 + t^3/6)| ≤ 5/96*s^4 := by
    have b := exp_bound (x := t) (by rw [hs]; rw [hs] at ht; linarith) (n := 4) (by norm_num)
    rw [hs] at b
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
    push_cast at b
    have e : exp t - (0 + t^0/1 + t^1/1 + t^2/2 + t^3/6) = q - (t + t^2/2 + t^3/6) := by rw [← hq]; ring
    have b' : |q - (t + t^2/2 + t^3/6)| ≤ s^4*(5/96) := by
      rw [← e]; convert b using 2; norm_num
    linarith
  rw [hs] at ht hEt
  rw [hq, hs]
  have s2 : s^2 = t^2 := by rw [← hs, sq_abs]
  have ts : |t| ≤ s := hs.le
  -- `q = t + t^2/2 + w`.
  have w1 : |q - t - t^2/2| ≤ 17/100*s^3 := by
    have a : |t^3/6| ≤ s^3/6 := by rw [abs_div, abs_pow, hs, abs_of_pos (show (0:ℝ) < 6 by norm_num)]
    have b : 5/96*s^4 ≤ 5/96*(1/64)*s^3 := by
      have := mul_le_mul_of_nonneg_right ht (pow_nonneg s0 3); nlinarith
    have c := abs_add_le (q - (t + t^2/2 + t^3/6)) (t^3/6)
    rw [show q - (t + t^2/2 + t^3/6) + t^3/6 = q - t - t^2/2 by ring] at c
    have := pow_nonneg s0 3
    linarith
  have w2 : |q - t| ≤ 505/1000*s^2 := by
    have a : |t^2/2| ≤ s^2/2 := by rw [abs_div, abs_pow, hs, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have b : 17/100*s^3 ≤ 17/100*(1/64)*s^2 := by
      have := mul_le_mul_of_nonneg_right ht (pow_nonneg s0 2); nlinarith
    have c := abs_add_le (q - t - t^2/2) (t^2/2)
    rw [show q - t - t^2/2 + t^2/2 = q - t by ring] at c
    have := pow_nonneg s0 2
    linarith
  have w3 : |q| ≤ 1008/1000*s := by
    have b : 505/1000*s^2 ≤ 505/1000*(1/64)*s := by nlinarith
    have c := abs_add_le (q - t) t
    rw [show q - t + t = q by ring, hs] at c
    linarith
  -- The powers of `q`.
  have p2 : |q^2 - t^2 - t^3| ≤ 6/10*s^4 := by
    rw [show q^2 - t^2 - t^3 = 2*t*(q - t - t^2/2) + (q-t)*(q-t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, hs, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc 2*s*|q - t - t^2/2| + |q-t| * |q-t| ≤ 2*s*(17/100*s^3) + 505/1000*s^2*(505/1000*s^2) := by gcongr
      _ = (34/100 + 505/1000*(505/1000))*s^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  have p3 : |q^3 - t^3| ≤ 153/100*s^4 := by
    rw [show q^3 - t^3 = (q-t)*(3*(t*t) + 3*(t*(q-t)) + (q-t)*(q-t)) by ring, abs_mul]
    have a : |3*(t*t) + 3*(t*(q-t)) + (q-t)*(q-t)| ≤ 3*(s*s) + 3*(s*(505/1000*s^2)) + 505/1000*s^2*(505/1000*s^2) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_mul, hs, abs_of_pos (show (0:ℝ) < 3 by norm_num)]
      · rw [abs_mul, abs_mul, hs, abs_of_pos (show (0:ℝ) < 3 by norm_num)]; gcongr
      · rw [abs_mul]; gcongr
    have b : 3*(s*s) + 3*(s*(505/1000*s^2)) + 505/1000*s^2*(505/1000*s^2) ≤ 3027/1000*s^2 := by
      have b1 : s^3 ≤ 1/64*s^2 := by have := mul_le_mul_of_nonneg_right ht (pow_nonneg s0 2); nlinarith
      have b2 : s^4 ≤ 1/4096*s^2 := by
        have : s^2 ≤ (1/64)^2 := by gcongr
        have := mul_le_mul_of_nonneg_right this (pow_nonneg s0 2); nlinarith
      nlinarith [pow_nonneg s0 2]
    calc |q-t| * |3*(t*t) + 3*(t*(q-t)) + (q-t)*(q-t)| ≤ 505/1000*s^2*(3027/1000*s^2) := by
          gcongr; exact a.trans b
      _ = 505/1000*(3027/1000)*s^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  have p4 : |q|^4 ≤ 1033/1000*s^4 := by
    calc |q|^4 ≤ (1008/1000*s)^4 := by gcongr
      _ = (1008/1000)^4*s^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  -- The outer exponential.
  have u1 : |-(E*q)| ≤ 1/31 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hE]
    calc E * |q| ≤ E*(1008/1000*s) := by gcongr
      _ = 1008/1000*(E*s) := by ring
      _ ≤ 1008/1000*(1/31.9) := by gcongr
      _ ≤ _ := by norm_num
  have r2 : |exp (-(E*q)) - (1 - E*q + (E*q)^2/2 - (E*q)^3/6 + (E*q)^4/24)| ≤ 1/3100*(E*|q|)^4 := by
    have b := exp_bound (x := -(E*q)) (u1.trans (by norm_num)) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
    push_cast at b
    have b' : |exp (-(E*q)) - (1 - E*q + (E*q)^2/2 - (E*q)^3/6 + (E*q)^4/24)| ≤ |-(E*q)|^5*(1/100) := by
      convert b using 2
      · congr 1; norm_num; ring
      · norm_num
    refine b'.trans ?_
    have n : |-(E*q)| = E * |q| := by rw [abs_neg, abs_mul, abs_of_nonneg hE]
    rw [n] at u1 ⊢
    have g : 0 ≤ E * |q| := by positivity
    calc (E * |q|)^5*(1/100) = (E * |q|)^4*(E * |q|)*(1/100) := by ring
      _ ≤ (E * |q|)^4*(1/31)*(1/100) := by gcongr
      _ = _ := by ring
  -- All together.
  have e : exp (-(E*q)) - P E t = (exp (-(E*q)) - (1 - E*q + (E*q)^2/2 - (E*q)^3/6 + (E*q)^4/24)) +
      (-(E*(q - (t + t^2/2 + t^3/6))) + E^2/2*(q^2 - t^2 - t^3) - E^3/6*(q^3 - t^3) + E^4/24*q^4) := by
    unfold P; ring
  rw [e]
  have a1 : |E*(q - (t + t^2/2 + t^3/6))| ≤ E*(5/96*s^4) := by rw [abs_mul, abs_of_nonneg hE]; gcongr
  have a2 : |E^2/2*(q^2 - t^2 - t^3)| ≤ E^2/2*(6/10*s^4) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E^2/2)]; gcongr
  have a3 : |E^3/6*(q^3 - t^3)| ≤ E^3/6*(153/100*s^4) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E^3/6)]; gcongr
  have a4 : |E^4/24*q^4| ≤ E^4/24*(1033/1000*s^4) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E^4/24), abs_pow]; gcongr
  have a5 : 1/3100*(E*|q|)^4 ≤ 1/3100*(E^4*(1033/1000*s^4)) := by rw [mul_pow]; gcongr
  have E1 : 0 ≤ E*s^4 := by positivity
  have E2 : 0 ≤ E^2*s^4 := by positivity
  have E3 : 0 ≤ E^3*s^4 := by positivity
  have E4 : 0 ≤ E^4*s^4 := by positivity
  rw [show s^4*(E^4 + 7*E^3 + 8*E^2 + 2*E)/22.5 = (E^4*s^4 + 7*(E^3*s^4) + 8*(E^2*s^4) + 2*(E*s^4))/22.5 by ring]
  rw [show E*(5/96*s^4) = 5/96*(E*s^4) by ring] at a1
  rw [show E^2/2*(6/10*s^4) = 3/10*(E^2*s^4) by ring] at a2
  rw [show E^3/6*(153/100*s^4) = 153/600*(E^3*s^4) by ring] at a3
  rw [show E^4/24*(1033/1000*s^4) = 1033/24000*(E^4*s^4) by ring] at a4
  rw [show 1/3100*(E^4*(1033/1000*s^4)) = 1033/3100000*(E^4*s^4) by ring] at a5
  have r2 := r2.trans a5
  generalize exp (-(E*q)) - (1 - E*q + (E*q)^2/2 - (E*q)^3/6 + (E*q)^4/24) = z0 at *
  generalize E*(q - (t + t^2/2 + t^3/6)) = z1 at *
  generalize E^2/2*(q^2 - t^2 - t^3) = z2 at *
  generalize E^3/6*(q^3 - t^3) = z3 at *
  generalize E^4/24*q^4 = z4 at *
  generalize E*s^4 = e1 at *
  generalize E^2*s^4 = e2 at *
  generalize E^3*s^4 = e3 at *
  generalize E^4*s^4 = e4 at *
  clear w1 w2 w3 p2 p3 p4 r1 e hq hs s2 ts u1
  norm_num
  rw [abs_le] at *
  constructor <;> linarith [r2.1, r2.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-! ### The numbers of a block -/

theorem unit_real : (U:ℝ) = 2^100 := by rw [U_eq, Nat.cast_pow, Nat.cast_ofNat]

/-- The integer cubic is the cubic of the slope, up to the roundings. Here `c` is the value at the start of the block, `r`
is the rate, and `δ` is the step of the exponent. -/
theorem terms_near {neg : Bool} {b C X i B : ℕ} {c0 c1 c2 c3 : ℤ} (cu : Cubic neg b C X c0 c1 c2 c3) (hi : i ≤ B) (hB : 1 ≤ B)
    {c : ℕ} (hc : value (rate neg b X) C = c) (cb : c ≤ 2^92) {r δ : ℝ} (hr : ((rate neg b X : ℕ) : ℝ)/2^100 = r)
    (hδ : ((step b : ℕ) : ℝ)/2^100 = δ) (d1 : δ ≤ 1/64) (rd : r*δ ≤ 1/31.9) :
    |((cubicAt c0 c1 c2 c3 i : ℤ) : ℝ) - c*P r (cond neg 1 (-1)*(i*δ))| ≤ 3*(Sweep.powers B : ℕ) := by
  have r0 : 0 ≤ r := by rw [← hr]; positivity
  have δ0 : 0 ≤ δ := by rw [← hδ]; positivity
  have Q : (0:ℝ) < 2^100 := by positivity
  -- The slope.
  obtain ⟨e, he⟩ : ∃ e, AsIf.Gumbel.slope (step b) (rate neg b X) = e := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, step b = d := ⟨_, rfl⟩
  rw [hd] at hδ
  have es : |(e:ℝ) - r*δ*2^100| ≤ 1 := by
    have := floor_near (rate neg b X*step b) (b := U) (by rw [U_eq]; positivity)
    rw [← he, AsIf.Gumbel.slope]
    rw [unit_real] at this
    push_cast at this
    rw [show r*δ*2^100 = ((rate neg b X : ℕ) : ℝ)*(step b)/2^100 by rw [← hr, ← hδ, hd]; field_simp]
    exact this
  obtain ⟨σ, hσ⟩ : ∃ σ, r*δ = σ := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [← hσ]; positivity
  rw [hσ] at es rd
  have e0 : (0:ℝ) ≤ e := by positivity
  have c0' : (0:ℝ) ≤ c := by positivity
  have cb' : (c:ℝ) ≤ 2^92 := by exact_mod_cast cb
  -- `e = 2^100*ε` with `ε` close to `σ`.
  obtain ⟨ε, hε⟩ : ∃ ε, (e:ℝ)/2^100 = ε := ⟨_, rfl⟩
  have ee : (e:ℝ) = ε*2^100 := by rw [← hε]; field_simp
  have ε0 : 0 ≤ ε := by rw [← hε]; positivity
  have dd : (d:ℝ) = δ*2^100 := by rw [← hδ]; field_simp
  have en : |ε - σ| ≤ 1/2^100 := by
    rw [ee, ← sub_mul, abs_mul, abs_of_pos Q] at es
    rw [le_div_iff₀ Q]; exact es
  have ε1 : ε ≤ 1/31 := by have := (abs_le.mp en).2; linarith
  have t1 : |((term1 c e : ℕ) : ℝ) - c*σ| ≤ 2 := by
    have f := floor_near (c*e) (b := U) (by rw [U_eq]; positivity)
    rw [unit_real] at f
    push_cast at f
    change |((term1 c e : ℕ) : ℝ) - _| ≤ 1 at f
    rw [ee, show (c:ℝ)*(ε*2^100)/2^100 = c*ε by field_simp] at f
    have g : |(c:ℝ)*(ε-σ)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg c0']
      calc (c:ℝ)*|ε-σ| ≤ 2^92*(1/2^100) := by gcongr
        _ ≤ 1 := by norm_num
    have h := abs_add_le ((term1 c e : ℕ) - (c:ℝ)*ε) (c*(ε-σ))
    rw [show ((term1 c e : ℕ) - (c:ℝ)*ε) + c*(ε-σ) = (term1 c e : ℕ) - c*σ by ring] at h
    linarith
  -- The higher terms.
  have en1 := abs_le.mp en
  have σ1 : σ ≤ 1/31 := by linarith
  have t2 : |((term2 c e : ℕ) : ℝ) - c*(σ^2/2)| ≤ 1.01 := by
    have f := floor_near (c*(e*e)) (b := 2^201) (by positivity)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at f
    change |((term2 c e : ℕ) : ℝ) - _| ≤ 1 at f
    rw [ee, show (c:ℝ)*(ε*2^100*(ε*2^100))/2^201 = c*(ε^2/2) by rw [show (2:ℝ)^201 = 2^100*2^100*2 by norm_num]; field_simp] at f
    have g : |(c:ℝ)*(ε^2/2-σ^2/2)| ≤ 0.01 := by
      rw [abs_mul, abs_of_nonneg c0', show ε^2/2-σ^2/2 = (ε-σ)*((ε+σ)/2) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ (ε+σ)/2)]
      calc (c:ℝ)*(|ε-σ| * ((ε+σ)/2)) ≤ 2^92*(1/2^100*1) := by gcongr; linarith
        _ ≤ _ := by norm_num
    have h := abs_add_le ((term2 c e : ℕ) - (c:ℝ)*(ε^2/2)) (c*(ε^2/2-σ^2/2))
    rw [show ((term2 c e : ℕ) - (c:ℝ)*(ε^2/2)) + c*(ε^2/2-σ^2/2) = (term2 c e : ℕ) - c*(σ^2/2) by ring] at h
    linarith
  have t2' : |((term2' c d e : ℕ) : ℝ) - c*(σ*δ/2)| ≤ 1.01 := by
    have f := floor_near (c*(e*d)) (b := 2^201) (by positivity)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at f
    change |((term2' c d e : ℕ) : ℝ) - _| ≤ 1 at f
    rw [ee, dd, show (c:ℝ)*(ε*2^100*(δ*2^100))/2^201 = c*(ε*δ/2) by
      rw [show (2:ℝ)^201 = 2^100*2^100*2 by norm_num]; field_simp] at f
    have g : |(c:ℝ)*(ε*δ/2-σ*δ/2)| ≤ 0.01 := by
      rw [abs_mul, abs_of_nonneg c0', show ε*δ/2-σ*δ/2 = (ε-σ)*(δ/2) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ δ/2)]
      calc (c:ℝ)*(|ε-σ| * (δ/2)) ≤ 2^92*(1/2^100*1) := by gcongr; linarith
        _ ≤ _ := by norm_num
    have h := abs_add_le ((term2' c d e : ℕ) - (c:ℝ)*(ε*δ/2)) (c*(ε*δ/2-σ*δ/2))
    rw [show ((term2' c d e : ℕ) - (c:ℝ)*(ε*δ/2)) + c*(ε*δ/2-σ*δ/2) = (term2' c d e : ℕ) - c*(σ*δ/2) by ring] at h
    linarith
  have t3 : |((term3 c d e : ℕ) : ℝ) - c*(σ*(σ^2+δ^2)/6)| ≤ 1.01 := by
    have f := floor_near (c*(e*(e*e+d*d))) (b := 6*2^300) (by positivity)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at f
    change |((term3 c d e : ℕ) : ℝ) - _| ≤ 1 at f
    rw [ee, dd, show (c:ℝ)*(ε*2^100*(ε*2^100*(ε*2^100) + δ*2^100*(δ*2^100)))/(6*2^300) = c*(ε*(ε^2+δ^2)/6) by
      rw [show (2:ℝ)^300 = 2^100*2^100*2^100 by norm_num]; field_simp] at f
    have g : |(c:ℝ)*(ε*(ε^2+δ^2)/6-σ*(σ^2+δ^2)/6)| ≤ 0.01 := by
      rw [abs_mul, abs_of_nonneg c0', show ε*(ε^2+δ^2)/6-σ*(σ^2+δ^2)/6 = (ε-σ)*((ε^2+ε*σ+σ^2+δ^2)/6) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (ε^2+ε*σ+σ^2+δ^2)/6)]
      calc (c:ℝ)*(|ε-σ| * ((ε^2+ε*σ+σ^2+δ^2)/6)) ≤ 2^92*(1/2^100*(((1/31)^2+1/31*(1/31)+(1/31)^2+(1/64)^2)/6)) := by gcongr
        _ ≤ _ := by norm_num
    have h := abs_add_le ((term3 c d e : ℕ) - (c:ℝ)*(ε*(ε^2+δ^2)/6)) (c*(ε*(ε^2+δ^2)/6-σ*(σ^2+δ^2)/6))
    rw [show ((term3 c d e : ℕ) - (c:ℝ)*(ε*(ε^2+δ^2)/6)) + c*(ε*(ε^2+δ^2)/6-σ*(σ^2+δ^2)/6) =
      (term3 c d e : ℕ) - c*(σ*(σ^2+δ^2)/6) by ring] at h
    linarith
  have t3' : |((term3' c d e : ℕ) : ℝ) - c*(σ^2*δ/2)| ≤ 1.01 := by
    have f := floor_near (c*(e*e*d)) (b := 2^301) (by positivity)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at f
    change |((term3' c d e : ℕ) : ℝ) - _| ≤ 1 at f
    rw [ee, dd, show (c:ℝ)*(ε*2^100*(ε*2^100)*(δ*2^100))/2^301 = c*(ε^2*δ/2) by
      rw [show (2:ℝ)^301 = 2^100*2^100*2^100*2 by norm_num]; field_simp] at f
    have g : |(c:ℝ)*(ε^2*δ/2-σ^2*δ/2)| ≤ 0.01 := by
      rw [abs_mul, abs_of_nonneg c0', show ε^2*δ/2-σ^2*δ/2 = (ε-σ)*((ε+σ)*δ/2) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (ε+σ)*δ/2)]
      calc (c:ℝ)*(|ε-σ| * ((ε+σ)*δ/2)) ≤ 2^92*(1/2^100*((1/31+1/31)*(1/64)/2)) := by gcongr
        _ ≤ _ := by norm_num
    have h := abs_add_le ((term3' c d e : ℕ) - (c:ℝ)*(ε^2*δ/2)) (c*(ε^2*δ/2-σ^2*δ/2))
    rw [show ((term3' c d e : ℕ) - (c:ℝ)*(ε^2*δ/2)) + c*(ε^2*δ/2-σ^2*δ/2) = (term3' c d e : ℕ) - c*(σ^2*δ/2) by ring] at h
    linarith
  -- The coefficients.
  obtain ⟨g, hg, g1⟩ : ∃ g : ℝ, cond neg 1 (-1) = g ∧ (g = 1 ∨ g = -1) := by cases neg <;> simp
  have gz : ((cond neg (-1) 1 : ℤ) : ℝ) = -g := by rw [← hg]; cases neg <;> simp
  have k0 : (c0:ℝ) = c := by rw [cu.c0, hc]; push_cast; rfl
  have k1 : |(c1:ℝ) + g*(c*σ)| ≤ 2 := by
    rw [cu.c1, hc, he, Int.cast_mul, gz, Int.cast_natCast, show -g*((term1 c e : ℕ) : ℝ) + g*(c*σ) =
      -g*((term1 c e : ℕ) - c*σ) by ring, abs_mul, abs_neg]
    rcases g1 with rfl | rfl <;> simpa using t1
  have k2 : |(c2:ℝ) - c*(σ^2/2 - σ*δ/2)| ≤ 2.02 := by
    rw [cu.c2, hc, he, hd]
    push_cast
    rw [abs_le] at *
    constructor <;> linarith [t2.1, t2.2, t2'.1, t2'.2]
  have k3 : |(c3:ℝ) + g*(c*(σ*(σ^2+δ^2)/6 - σ^2*δ/2))| ≤ 2.02 := by
    have h : |((term3 c d e : ℕ) : ℝ) - (term3' c d e : ℕ) - c*(σ*(σ^2+δ^2)/6 - σ^2*δ/2)| ≤ 2.02 := by
      rw [abs_le] at *
      constructor <;> linarith [t3.1, t3.2, t3'.1, t3'.2]
    rw [cu.c3, hc, he, hd, Int.cast_mul, gz]
    push_cast
    rw [show -g*(((term3 c d e : ℕ) : ℝ) - (term3' c d e : ℕ)) + g*(c*(σ*(σ^2+δ^2)/6 - σ^2*δ/2)) =
      -g*(((term3 c d e : ℕ) : ℝ) - (term3' c d e : ℕ) - c*(σ*(σ^2+δ^2)/6 - σ^2*δ/2)) by ring, abs_mul, abs_neg]
    rcases g1 with rfl | rfl <;> simpa using h
  have gg : g^2 = 1 := by rcases g1 with rfl | rfl <;> norm_num
  have ggg : g^3 = g := by rw [pow_succ, gg, one_mul]
  have form : ((cubicAt c0 c1 c2 c3 i : ℤ) : ℝ) - c*P r (g*(i*δ)) =
      (c1 + g*(c*σ))*i + (c2 - c*(σ^2/2 - σ*δ/2))*(i*i) + (c3 + g*(c*(σ*(σ^2+δ^2)/6 - σ^2*δ/2)))*(i*i*i) := by
    unfold cubicAt P
    push_cast
    rw [k0, ← hσ]
    have e2 : (g*(i*δ))^2 = (i*δ)^2 := by rw [mul_pow, gg, one_mul]
    have e3 : (g*(i*δ))^3 = g*(i*δ)^3 := by rw [mul_pow, ggg]
    rw [e2, e3]; ring
  rw [hg, form]
  have ib : (i:ℝ) ≤ B := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := by positivity
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have p : 2*(B:ℝ) + 2.02*(B*B) + 2.02*(B*B*B) ≤ 3*(Sweep.powers B : ℕ) := by
    have b2 : (0:ℝ) ≤ B*B := by positivity
    have b3 : (0:ℝ) ≤ B*B*B := by positivity
    unfold Sweep.powers; push_cast; linarith
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_).trans p)
  · rw [abs_mul, abs_of_nonneg i0]; gcongr
  · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ i*i)]; gcongr
  · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ i*i*i)]; gcongr

/-! ### The numbers of the kernel are close to the exact ones -/

/-- `exp (-x)` for the significand `m` in the binade `b`. -/
noncomputable def er (neg : Bool) (z : ℝ) : ℝ := exp (cond neg 1 (-1)*z)

theorem er_pos (neg : Bool) (z : ℝ) : 0 < er neg z := exp_pos _

theorem rate_near (neg : Bool) {Z : ℕ} {z : ℝ} (e : z = Z/2^100) (hz : z ≤ 20) :
    |((expo neg Z : ℕ) : ℝ)/2^100 - er neg z| ≤ (er neg z + 1)/2^93 := by
  have hZ : Z ≤ 2^108 := by
    rw [e, div_le_iff₀ (by positivity)] at hz
    have : (Z:ℝ) ≤ 2^108 := hz.trans (by norm_num)
    exact_mod_cast this
  have z0 : 0 ≤ z := by rw [e]; positivity
  cases neg with
  | true =>
    have g := grow_near hZ e
    unfold expo er
    rw [Bool.cond_true, Bool.cond_true, one_mul]
    refine g.trans ?_
    have p := exp_pos z
    calc exp z*((3*z + 14)/2^100) ≤ exp z*((3*20 + 14)/2^100) := by gcongr
      _ ≤ exp z*(1/2^93) := mul_le_mul_of_nonneg_left (by norm_num) p.le
      _ ≤ _ := by rw [mul_one_div]; gcongr; linarith
  | false =>
    have g := fall_near hZ e
    unfold expo er
    rw [Bool.cond_false, Bool.cond_false, neg_one_mul]
    have f := floor_near (fallM Z) (b := 2^fallQ Z) (by positivity)
    push_cast at f
    have p := exp_pos (-z)
    have f' : |((fallM Z/2^fallQ Z : ℕ) : ℝ)/2^100 - (fallM Z : ℝ)/2^100/2^fallQ Z| ≤ 1/2^100 := by
      rw [show ((fallM Z/2^fallQ Z : ℕ) : ℝ)/2^100 - (fallM Z : ℝ)/2^100/2^fallQ Z =
        (((fallM Z/2^fallQ Z : ℕ) : ℝ) - (fallM Z : ℝ)/2^fallQ Z)/2^100 by ring, abs_div,
        abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
      gcongr
    have h := abs_sub_le (((fallM Z/2^fallQ Z : ℕ) : ℝ)/2^100) ((fallM Z : ℝ)/2^100/2^fallQ Z) (exp (-z))
    refine h.trans ((add_le_add f' g).trans ?_)
    calc 1/2^100 + exp (-z)*((3*z + 17)/2^100) ≤ 1/2^93 + exp (-z)*((3*20 + 17)/2^100) := by gcongr <;> norm_num
      _ ≤ 1/2^93 + exp (-z)*(1/2^93) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (by norm_num) p.le)
      _ = _ := by ring

/-- `|e^d - 1|` for a small `d`. -/
theorem exp_small {d : ℝ} (h : |d| ≤ 1/100) : |exp d - 1| ≤ 101/100*|d| := by
  have a := abs_exp_sub_one_sub_id_le (h.trans (by norm_num))
  have b := abs_add_le (exp d - 1 - d) d
  rw [show exp d - 1 - d + d = exp d - 1 by ring] at b
  have c : d^2 ≤ 1/100*|d| := by rw [← sq_abs, sq]; gcongr
  linarith

theorem exp_up {d a : ℝ} (h : |d| ≤ a) (a1 : a ≤ 1) : exp d ≤ 1 + a + a^2 ∧ |exp d - 1| ≤ |d| * (1 + a) := by
  have q := abs_exp_sub_one_sub_id_le (h.trans a1)
  have d2 : d^2 ≤ a^2 := by rw [← sq_abs]; gcongr
  have d3 : d^2 ≤ |d| * a := by rw [← sq_abs, sq]; gcongr
  have b := abs_add_le (exp d - 1 - d) d
  rw [show exp d - 1 - d + d = exp d - 1 by ring] at b
  constructor
  · linarith [(abs_le.mp q).2, (abs_le.mp h).2]
  · linarith

theorem value_near {E : ℕ} {e : ℝ} (n : |(E:ℝ)/2^100 - e| ≤ (e+1)/2^93) (e0 : 0 ≤ e) (e1 : e ≤ 200) :
    |((fallM E : ℕ) : ℝ)/2^100/2^fallQ E - exp (-e)| ≤ exp (-e)*((e+1)/2^92) := by
  obtain ⟨y, hy⟩ : ∃ y, (E:ℝ)/2^100 = y := ⟨_, rfl⟩
  rw [hy] at n
  have tiny : (e+1)/2^93 ≤ 1/2^80 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have n1 := abs_le.mp (n.trans tiny)
  have y1 : y ≤ 2^8 := by linarith [n1.1, show (1:ℝ)/2^80 ≤ 1 by norm_num]
  have hE : E ≤ 2^108 := by
    rw [← hy, div_le_iff₀ (by positivity)] at y1
    have : (E:ℝ) ≤ 2^108 := y1.trans (by norm_num)
    exact_mod_cast this
  have f := fall_near hE hy.symm
  have d := exp_small (d := e - y) (by rw [abs_sub_comm]; exact (n.trans tiny).trans (by norm_num))
  rw [abs_sub_comm e y] at d
  have F := exp_pos (-e)
  have s : exp (-y) = exp (-e)*exp (e-y) := by rw [← exp_add]; ring_nf
  have w : exp (e-y) ≤ 1.01 := by
    have := (abs_le.mp d).2
    have := n.trans tiny
    linarith
  have a1 : |exp (-y) - exp (-e)| ≤ exp (-e)*(101/100*((e+1)/2^93)) := by
    rw [s, show exp (-e)*exp (e-y) - exp (-e) = exp (-e)*(exp (e-y) - 1) by ring, abs_mul, abs_of_pos F]
    gcongr; exact d.trans (by gcongr)
  have a2 : exp (-y)*((3*y+17)/2^100) ≤ exp (-e)*(1.01*((18*(e+1))/2^100)) := by
    rw [s, mul_assoc]
    have : 3*y + 17 ≤ 18*(e+1) := by linarith [n1.2]
    have : 0 ≤ 3*y + 17 := by linarith [n1.1]
    gcongr
  have h := abs_sub_le (((fallM E : ℕ) : ℝ)/2^100/2^fallQ E) (exp (-y)) (exp (-e))
  refine h.trans ((add_le_add (f.trans a2) a1).trans ?_)
  rw [← mul_add]
  gcongr
  have : 0 ≤ e+1 := by linarith
  linarith

/-- `value` against the exponential of the same rate. -/
theorem value_self {E full : ℕ} {r : ℝ} (hE : E ≤ 2^108) (hr : r = (E:ℝ)/2^100) :
    |((value E (2^full) : ℕ) : ℝ) - 2^full*exp (-r)| ≤ 1 + 2^full*exp (-r)*((3*r+17)/2^100) := by
  have f := floor_near (fallM E*2^full) (b := 2^(100+fallQ E)) (by positivity)
  change |((value E (2^full) : ℕ) : ℝ) - _| ≤ 1 at f
  push_cast at f
  have C : (0:ℝ) < 2^full := by positivity
  rw [show ((fallM E : ℕ) : ℝ)*2^full/2^(100+fallQ E) = 2^full*(((fallM E : ℕ) : ℝ)/2^100/2^fallQ E) by
    rw [pow_add]; field_simp] at f
  have g := mul_le_mul_of_nonneg_left (fall_near hE hr) C.le
  rw [← abs_of_pos C, ← abs_mul, abs_of_pos C, mul_sub, ← mul_assoc] at g
  exact (abs_sub_le _ _ _).trans (add_le_add f g)

/-- `value`, with its rounding. -/
theorem value_real {E full : ℕ} {e : ℝ} (n : |(E:ℝ)/2^100 - e| ≤ (e+1)/2^93) (e0 : 0 ≤ e) (e1 : e ≤ 200) :
    ((value E (2^full) : ℕ) : ℝ) ≤ 2^full*exp (-e)*(1 + (e+1)/2^92) ∧
      2^full*exp (-e)*(1 - (e+1)/2^92) ≤ (value E (2^full) : ℕ) + 1 := by
  have v := abs_le.mp (value_near n e0 e1)
  have f := floor_near (fallM E*2^full) (b := 2^(100+fallQ E)) (by positivity)
  have l : ((value E (2^full) : ℕ) : ℝ) ≤ ((fallM E*2^full : ℕ) : ℝ)/((2^(100+fallQ E) : ℕ) : ℝ) := Nat.cast_div_le
  have f := (abs_le.mp f).1
  change _ ≤ ((value E (2^full) : ℕ) : ℝ) - _ at f
  push_cast at f l
  have C : (0:ℝ) < 2^full := by positivity
  rw [show ((fallM E : ℕ) : ℝ)*2^full/2^(100+fallQ E) = 2^full*(((fallM E : ℕ) : ℝ)/2^100/2^fallQ E) by
    rw [pow_add]; field_simp] at f l
  have a := mul_le_mul_of_nonneg_left v.1 C.le
  have b := mul_le_mul_of_nonneg_left v.2 C.le
  rw [mul_sub] at a b
  generalize 2^full*(((fallM E : ℕ) : ℝ)/2^100/2^fallQ E) = w at *
  constructor
  · linarith
  · linarith

/-! ### The runs -/

/-- What a run knows about its rates and its results, for the significand `m`. -/
structure Ends (u : Run) (e : ℝ) : Prop where
  small : e ≤ 2^7*(1 + 1/2^60)
  high : e ≤ (u.high:ℝ)/2^100*(1 + 1/2^60)
  top : 2^u.full*exp (-e) ≤ u.top*(1 + 1/2^80)
  lo : u.h = 150 ∨ 2^24 ≤ exp (-e)*2^u.h
  hi : exp (-e)*2^u.h ≤ 2^25

theorem ok_split {u : Run} (ok : u.ok = true) : 99 ≤ u.b ∧ u.b ≤ 131 ∧ u.k ≤ 13 ∧ u.h ≤ 150 ∧ u.e ≤ 7 ∧ 2^23 ≤ u.X ∧ u.X = u.lo ∧
    u.lo < u.hi ∧ u.hi ≤ u.X + u.n*2^u.k ∧ u.hi ≤ 2^24 ∧ u.high*(2^20+1) ≤ 2^(u.e+120) ∧
    u.high*2^u.k*32 ≤ U*2^(150-u.b) ∧ u.k + u.b ≤ 144 ∧ restOk u u.high = true ∧ u.slack + u.need + 1 ≤ u.D ∧
    2*u.D ≤ 2^(26+3*u.k) ∧ (u.h = 150 ∨ 2^84 + 2^10 ≤ value u.high (2^(u.h+60))) ∧
    value u.low (2^(u.h+60)) + 2^10 ≤ 2^85 ∧ u.top ≤ 2^91 ∧ (u.hi-1)*step u.b ≤ 20*U := by
  unfold Run.ok at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, -⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩, c1⟩, c2⟩ := ok
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2⟩

/-- `m*step b` in units of `2^-100`. -/
theorem step_real {b : ℕ} (hb : 50 ≤ b) (m : ℕ) : ((m*step b : ℕ) : ℝ)/2^100 = m*2^b/2^150 := by
  unfold AsIf.Gumbel.step
  push_cast
  rw [show (2:ℝ)^b = 2^(b-50)*2^50 by rw [← pow_add]; congr 1; omega, show (2:ℝ)^150 = 2^100*2^50 by rw [← pow_add]]
  field_simp

theorem er_mono {neg : Bool} {y z : ℝ} (h : cond neg y z ≤ cond neg z y) : er neg y ≤ er neg z := by
  unfold er
  cases neg
  · rw [Bool.cond_false] at *; apply exp_le_exp.mpr; simp only [Bool.cond_false] at *; linarith
  · rw [Bool.cond_true] at *; apply exp_le_exp.mpr; simp only [Bool.cond_true] at *; linarith

theorem undo {X T δ : ℝ} (X0 : 0 ≤ X) (h : X*(1-δ) ≤ T) (d0 : 0 ≤ δ) (d1 : δ ≤ 1/2) : X ≤ T*(1+2*δ) := by
  have a := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1+2*δ)
  have b : 0 ≤ X*(δ*(1-2*δ)) := mul_nonneg X0 (mul_nonneg d0 (by linarith))
  nlinarith

theorem ends_of {u : Run} (ok : u.ok = true) {m : ℕ} (lo : u.lo ≤ m) (hi : m < u.hi) :
    Ends u (er u.neg (m*2^u.b/2^150)) ∧ 1/2^29 ≤ er u.neg (m*2^u.b/2^150) ∧ (m:ℝ)*2^u.b/2^150 ≤ 20 := by
  obtain ⟨b1, b2, -, h1, e1, -, -, lh, -, -, he, -, -, -, -, -, mid1, mid2, -, z20⟩ := ok_split ok
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, ∀ m, z m = (m:ℝ)*2^u.b/2^150 := ⟨fun m => (m:ℝ)*2^u.b/2^150, fun _ => rfl⟩
  have zm {i j : ℕ} (h : i ≤ j) : z i ≤ z j := by
    rw [hz, hz]
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have top : z (u.hi-1) ≤ 20 := by
    rw [hz, ← step_real (by omega)]
    rw [div_le_iff₀ (by positivity), ← unit_real]
    exact_mod_cast z20
  have near (i : ℕ) (h : i ≤ u.hi-1) := rate_near u.neg (Z := i*step u.b) (z := z i) (by rw [hz, step_real (by omega)])
    ((zm h).trans top)
  rw [← hz]
  -- The two ends, by the size of the rate.
  have nl := near (cond u.neg u.lo (u.hi-1)) (by cases u.neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)
  have nh := near (cond u.neg (u.hi-1) u.lo) (by cases u.neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)
  change |(u.low : ℝ)/2^100 - _| ≤ _ at nl
  change |(u.high : ℝ)/2^100 - _| ≤ _ at nh
  have ml : er u.neg (z (cond u.neg u.lo (u.hi-1))) ≤ er u.neg (z m) := by
    apply er_mono
    cases u.neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> apply zm <;> omega
  have mh : er u.neg (z m) ≤ er u.neg (z (cond u.neg (u.hi-1) u.lo)) := by
    apply er_mono
    cases u.neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> apply zm <;> omega
  have low (i : ℕ) (h : i ≤ u.hi-1) : 1/2^29 ≤ er u.neg (z i) := by
    have p : 0 ≤ z i := by rw [hz]; positivity
    have q : z i ≤ 20 := (zm h).trans top
    have s : exp (-20) ≤ er u.neg (z i) := by
      unfold er; apply exp_le_exp.mpr
      cases u.neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
    refine le_trans ?_ s
    rw [exp_neg, one_div]
    apply inv_anti₀ (exp_pos _)
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num, exp_natCast_mul]
    calc exp 1^20 ≤ 2.7182818286^20 := by gcongr; exact exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  have l0 := low m (by omega)
  refine ⟨?_, l0, (zm (by omega)).trans top⟩
  have el0 := (er_pos u.neg (z (cond u.neg u.lo (u.hi-1)))).le
  generalize er u.neg (z (cond u.neg u.lo (u.hi-1))) = el at *
  generalize er u.neg (z (cond u.neg (u.hi-1) u.lo)) = eh at *
  generalize er u.neg (z m) = e at *
  have hH : (u.high : ℝ)/2^100 ≤ 2^7*(1 - 1/2^21) := by
    have : (u.high : ℝ)*(2^20+1) ≤ 2^(u.e+120) := by exact_mod_cast he
    have p : (2:ℝ)^(u.e+120) ≤ 2^127 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have eh0 : 1/2^29 ≤ eh := l0.trans mh
  have eh1 : eh ≤ (u.high : ℝ)/2^100*(1 + 1/2^60) := by
    have := (abs_le.mp nh).1
    have q : (eh+1)/2^93 ≤ eh/2^63 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have eh2 : eh ≤ 2^7*(1 + 1/2^60) := eh1.trans (by linarith)
  have small : ∀ t : ℝ, t ≤ eh → (t+1)/2^92 ≤ 1/2^84 := by
    intro t h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have l1 := small el (ml.trans mh)
  have h1 := small eh le_rfl
  have vl := (value_real (full := u.full) nl el0 (by linarith)).2
  have wl := (value_real (full := u.h+60) nl el0 (by linarith)).2
  have wh := (value_real (full := u.h+60) nh (by linarith) (by linarith)).1
  have d1 : exp (-e) ≤ exp (-el) := exp_le_exp.mpr (neg_le_neg ml)
  have d2 : exp (-eh) ≤ exp (-e) := exp_le_exp.mpr (neg_le_neg mh)
  have pow : (2:ℝ)^(u.h+60) = 2^u.h*2^60 := pow_add _ _ _
  refine ⟨mh.trans eh2, mh.trans eh1, ?_, ?_, ?_⟩
  · have T : 2^u.full*exp (-el) ≤ ((value u.low (2^u.full) : ℕ) + 1)*(1 + 2*(1/2^84)) := by
      refine undo (by positivity) (le_trans ?_ vl) (by norm_num) (by norm_num)
      gcongr
    have c : ((u.top : ℕ) : ℝ) = ((value u.low (2^u.full) : ℕ) : ℝ) + 1 := by unfold Run.top; push_cast; rfl
    rw [← c] at T
    calc 2^u.full*exp (-e) ≤ 2^u.full*exp (-el) := by gcongr
      _ ≤ _ := T
      _ ≤ _ := by gcongr; norm_num
  · rcases mid1 with a | a
    · exact .inl a
    · right
      have a : (2:ℝ)^84 + 2^10 ≤ (value u.high (2^(u.h+60)) : ℕ) := by exact_mod_cast a
      have c : 2^(u.h+60)*exp (-eh)*(1 + (eh+1)/2^92) ≤ 2^(u.h+60)*exp (-eh)*(1 + 1/2^84) := by gcongr
      have q : (2:ℝ)^84 ≤ 2^(u.h+60)*exp (-eh) := by
        by_contra k
        rw [not_le] at k
        have := a.trans (wh.trans c)
        linarith
      have r : 2^(u.h+60)*exp (-eh) ≤ exp (-e)*2^u.h*2^60 := by
        rw [pow]
        calc 2^u.h*2^60*exp (-eh) ≤ 2^u.h*2^60*exp (-e) := by gcongr
          _ = _ := by ring
      have := q.trans r
      linarith
  · have a : ((value u.low (2^(u.h+60)) : ℕ) : ℝ) + 2^10 ≤ 2^85 := by exact_mod_cast mid2
    have T : 2^(u.h+60)*exp (-el) ≤ ((value u.low (2^(u.h+60)) : ℕ) + 1)*(1 + 2*(1/2^84)) := by
      refine undo (by positivity) (le_trans ?_ wl) (by norm_num) (by norm_num)
      gcongr
    have r : exp (-e)*2^u.h*2^60 ≤ 2^(u.h+60)*exp (-el) := by
      rw [pow]
      calc exp (-e)*2^u.h*2^60 = 2^u.h*2^60*exp (-e) := by ring
        _ ≤ _ := by gcongr
    have := r.trans T
    generalize ((value u.low (2^(u.h+60)) : ℕ) : ℝ) = v at *
    linarith

/-- The sum of the rests of the Taylor series of a block. -/
theorem rest_le {u : Run} (ok : restOk u u.high = true) {E s : ℝ} (hb : u.b ≤ 150) (E0 : 0 ≤ E)
    (hE : E ≤ (u.high:ℝ)/2^100*(1 + 1/2^20)) (s0 : 0 ≤ s) (hs : s ≤ 2^u.k*2^u.b/2^150) :
    u.top*(s^4*(E^4 + 7*E^3 + 8*E^2 + 2*E)/22.5) ≤ 0.98*u.R := by
  unfold restOk at ok
  have ok := Nat.ble_eq.mp ok
  obtain ⟨H, hH⟩ : ∃ H, (u.high:ℝ)/2^100 = H := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [← hH]; positivity
  have cast : (u.top:ℝ)*(2^u.k)^4*((u.high:ℝ)^4 + 7*u.high^3*2^100 + 8*u.high^2*(2^100)^2 + 2*u.high*(2^100)^3) ≤
      u.R*(22*(2^100)^4*2^(4*(150-u.b))) := by
    rw [← unit_real]; exact_mod_cast ok
  have hh : (u.high:ℝ) = H*2^100 := by rw [← hH]; field_simp
  rw [hh] at cast
  obtain ⟨w, hw⟩ : ∃ w : ℝ, 2^u.k*2^u.b/2^150 = w := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [← hw]; positivity
  have B : (2:ℝ)^150 = 2^(150-u.b)*2^u.b := by rw [← pow_add]; congr 1; omega
  have kw : (2:ℝ)^u.k = w*2^(150-u.b) := by rw [← hw, B]; field_simp
  have main : u.top*(w^4*(H^4 + 7*H^3 + 8*H^2 + 2*H)/22) ≤ u.R := by
    rw [kw, pow_mul' (2:ℝ) 4 (150-u.b)] at cast
    have p : (0:ℝ) < (2^100)^4*(2^(150-u.b))^4 := by positivity
    have q : u.top*(w^4*(H^4 + 7*H^3 + 8*H^2 + 2*H)/22)*((2^100)^4*(2^(150-u.b))^4)*22 ≤ u.R*((2^100)^4*(2^(150-u.b))^4)*22 := by
      refine le_trans (le_of_eq ?_) (cast.trans (le_of_eq ?_)) <;> ring
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right q (by norm_num)) p
  rw [hw] at hs
  rw [hH] at hE
  have g : (1:ℝ) ≤ 1 + 1/2^20 := by norm_num
  have poly : E^4 + 7*E^3 + 8*E^2 + 2*E ≤ (1 + 1/2^20)^4*(H^4 + 7*H^3 + 8*H^2 + 2*H) := by
    have x4 : E^4 ≤ (1 + 1/2^20)^4*H^4 := by rw [← mul_pow, mul_comm]; gcongr
    have x3 : E^3 ≤ (1 + 1/2^20)^4*H^3 := by
      calc E^3 ≤ (H*(1 + 1/2^20))^3 := by gcongr
        _ = (1 + 1/2^20)^3*H^3 := by ring
        _ ≤ _ := by gcongr; norm_num
    have x2 : E^2 ≤ (1 + 1/2^20)^4*H^2 := by
      calc E^2 ≤ (H*(1 + 1/2^20))^2 := by gcongr
        _ = (1 + 1/2^20)^2*H^2 := by ring
        _ ≤ _ := by gcongr; norm_num
    have x1 : E ≤ (1 + 1/2^20)^4*H := by
      calc E ≤ (1 + 1/2^20)^1*H := by rw [pow_one, mul_comm]; exact hE
        _ ≤ _ := by gcongr; norm_num
    linarith
  have T0 : (0:ℝ) ≤ u.top := by positivity
  calc u.top*(s^4*(E^4 + 7*E^3 + 8*E^2 + 2*E)/22.5)
      ≤ u.top*(w^4*((1 + 1/2^20)^4*(H^4 + 7*H^3 + 8*H^2 + 2*H))/22.5) := by gcongr
    _ = (1 + 1/2^20)^4*22/22.5*(u.top*(w^4*(H^4 + 7*H^3 + 8*H^2 + 2*H)/22)) := by ring
    _ ≤ 0.98*(u.top*(w^4*(H^4 + 7*H^3 + 8*H^2 + 2*H)/22)) := by gcongr; norm_num
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- **The sweep in real numbers.** The result is away from the odd multiples of `2^-h`. -/
theorem run_far {u : Run} (ok : u.ok = true) (clear : u.clear (Packed.moments (28+6*u.k) u.k) = true) {m : ℕ}
    (lo : u.lo ≤ m) (hi : m < u.hi) (hl : m ∉ u.skip) (z : ℤ) (hz : z % 2 = 1) :
    ((u.D:ℝ) - u.slack)/2^(26+3*u.k) ≤ |exp (-er u.neg (m*2^u.b/2^150))*2^u.h - z| := by
  obtain ⟨b1, b2, k13, h1, e1, -, xl, lh, cnt, -, he, eb, kb, rest, -, -, -, -, top91, z20⟩ := ok_split ok
  obtain ⟨Z, c0, c1, c2, c3, Z1, Z2, Z3, cu, far⟩ := run_cubic clear (by omega) (by omega) hl
  have far := far z hz
  obtain ⟨N, hN⟩ : ∃ N, 26+3*u.k = N := ⟨_, rfl⟩
  rw [hN] at far ⊢
  obtain ⟨endm, em29, -⟩ := ends_of ok lo hi
  obtain ⟨endz, ez29, zz20⟩ := ends_of ok (m := Z) (by omega) (by omega)
  have full : u.full = N + u.h := by unfold Run.full; omega
  -- The step of the exponent, and the distance from the start of the block.
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 2^u.b/2^150 = δ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [← hδ]; positivity
  have sδ : ((step u.b : ℕ) : ℝ)/2^100 = δ := by
    have := step_real (b := u.b) (by omega) 1; rw [Nat.one_mul, Nat.cast_one, one_mul, hδ] at this; exact this
  obtain ⟨i, hi'⟩ : ∃ i, m - Z = i := ⟨_, rfl⟩
  have ib : i < 2^u.k := by omega
  rw [hi'] at far
  have mz : (m:ℝ)*δ = Z*δ + i*δ := by rw [← add_mul]; congr 1; exact_mod_cast (show m = Z + i by omega)
  rw [show (m:ℝ)*2^u.b/2^150 = m*δ by rw [← hδ]; ring] at endm em29 ⊢
  rw [show (Z:ℝ)*2^u.b/2^150 = Z*δ by rw [← hδ]; ring] at endz ez29 zz20
  have B1 : ((2^u.k : ℕ) : ℝ) = 2^u.k := by push_cast; rfl
  have kδ : 2^u.k*δ ≤ 1/64 := by
    rw [← hδ, ← mul_div_assoc, ← pow_add, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc (2:ℝ)^(u.k+u.b)*64 ≤ 2^144*64 := by gcongr; norm_num
      _ = 2^150 := by norm_num
  have ib' : (i:ℝ) ≤ 2^u.k := by rw [← B1]; exact_mod_cast ib.le
  obtain ⟨s, hs⟩ : ∃ s, (i:ℝ)*δ = s := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [← hs]; positivity
  have s1 : s ≤ 2^u.k*δ := by rw [← hs]; gcongr
  obtain ⟨t, ht⟩ : ∃ t : ℝ, cond u.neg 1 (-1)*s = t := ⟨_, rfl⟩
  have ts : |t| = s := by rw [← ht]; cases u.neg <;> simp [abs_of_nonneg s0]
  -- The rate at the start of the block, in the kernel and exactly.
  have rn := rate_near u.neg (Z := Z*step u.b) (z := Z*δ) (by
    rw [step_real (by omega), ← hδ]; ring) zz20
  change |((rate u.neg u.b Z : ℕ) : ℝ)/2^100 - _| ≤ _ at rn
  have move : er u.neg (m*δ) = er u.neg (Z*δ)*exp t := by
    unfold er; rw [← exp_add, mz, hs, ← ht]; congr 1; ring
  rw [move] at endm em29 ⊢
  obtain ⟨ez, hez⟩ : ∃ e, er u.neg (Z*δ) = e := ⟨_, rfl⟩
  rw [hez] at rn endz ez29 endm em29 ⊢
  obtain ⟨r, hr⟩ : ∃ r, ((rate u.neg u.b Z : ℕ) : ℝ)/2^100 = r := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [← hr]; positivity
  have ez7 := endz.small
  have rough : (ez+1)/2^93 ≤ ez/2^50 ∧ (ez+1)/2^93 ≤ 1/2^84 := by
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> norm_num at * <;> linarith
  have rn0 := rn
  rw [hr] at rn
  have rb := abs_le.mp rn
  have rH : r ≤ (u.high:ℝ)/2^100*(1 + 1/2^20) := by
    have := endz.high
    have H0 : (0:ℝ) ≤ (u.high:ℝ)/2^100 := by positivity
    linarith
  have Hs : (u.high:ℝ)/2^100*(2^u.k*δ) ≤ 1/32 := by
    have : (u.high:ℝ)*2^u.k*32 ≤ 2^100*2^(150-u.b) := by rw [← unit_real]; exact_mod_cast eb
    have B : (2:ℝ)^150 = 2^(150-u.b)*2^u.b := by rw [← pow_add]; congr 1; omega
    rw [← hδ, B, show (u.high:ℝ)/2^100*(2^u.k*(2^u.b/(2^(150-u.b)*2^u.b))) = (u.high:ℝ)*2^u.k/(2^100*2^(150-u.b)) by field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have rs : r*(2^u.k*δ) ≤ 1/31.9 := by
    calc r*(2^u.k*δ) ≤ (u.high:ℝ)/2^100*(1 + 1/2^20)*(2^u.k*δ) := by gcongr
      _ = (u.high:ℝ)/2^100*(2^u.k*δ)*(1 + 1/2^20) := by ring
      _ ≤ 1/32*(1 + 1/2^20) := by gcongr
      _ ≤ _ := by norm_num
  have t64 : |t| ≤ 1/64 := by rw [ts]; exact s1.trans kδ
  have δ64 : δ ≤ 1/64 := by
    refine le_trans ?_ kδ
    have : (1:ℝ) ≤ 2^u.k := one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left δ0.le this
  have rδ : r*δ ≤ 1/31.9 := by
    refine le_trans ?_ rs
    have : (1:ℝ) ≤ 2^u.k := one_le_pow₀ (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left δ0.le this) r0
  -- The value at the start of the block.
  obtain ⟨c, hc⟩ : ∃ c, value (rate u.neg u.b Z) (2^u.full) = c := ⟨_, rfl⟩
  have r8 : r ≤ 2^8 := by linarith
  have E108 : rate u.neg u.b Z ≤ 2^108 := by
    rw [← hr, div_le_iff₀ (by positivity)] at r8
    have : ((rate u.neg u.b Z : ℕ) : ℝ) ≤ 2^108 := r8.trans (by norm_num)
    exact_mod_cast this
  have A3 := value_self (full := u.full) E108 hr.symm
  rw [hc] at A3
  have T0 : (0:ℝ) ≤ u.top := by positivity
  have T91 : (u.top:ℝ) ≤ 2^91 := by exact_mod_cast top91
  have T1 : (1:ℝ) ≤ u.top := by exact_mod_cast (show 1 ≤ u.top by unfold Run.top; omega)
  have cT : (c:ℝ) ≤ u.top*(1 + 1/2^10) := by
    have v := (value_real (full := u.full) (E := rate u.neg u.b Z) (e := ez) (by rw [hr]; exact rn) (by linarith)
      (by linarith)).1
    rw [hc] at v
    have w : (ez+1)/2^92 ≤ 1/2^83 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc (c:ℝ) ≤ 2^u.full*exp (-ez)*(1 + (ez+1)/2^92) := v
      _ ≤ u.top*(1 + 1/2^80)*(1 + 1/2^83) := 
          mul_le_mul endz.top (by linarith) (by rw [← hez]; have := er_pos u.neg (Z*δ); positivity) (by positivity)
      _ = u.top*((1 + 1/2^80)*(1 + 1/2^83)) := by ring
      _ ≤ u.top*(1 + 1/2^10) := by gcongr; norm_num
  have cb : c ≤ 2^92 := by
    have : (c:ℝ) ≤ 2^92 := by linarith
    exact_mod_cast this
  have A1 := terms_near cu ib.le (Nat.one_le_two_pow) hc cb hr sδ δ64 rδ
  rw [hs, ht] at A1
  have A2 := quartic r0 t64 (by rw [ts]; exact (mul_le_mul_of_nonneg_left s1 r0).trans rs)
  rw [ts] at A2
  obtain ⟨w, hw⟩ : ∃ w, exp (-(r*(exp t - 1))) = w := ⟨_, rfl⟩
  rw [hw] at A2
  obtain ⟨x1, x2⟩ := exp_up t64 (by norm_num)
  have x1 : exp t ≤ 1.02 := x1.trans (by norm_num)
  have ept := exp_pos t
  have w1 : w ≤ 1.04 ∧ 0 < w := by
    refine ⟨?_, by rw [← hw]; exact exp_pos _⟩
    rw [← hw]
    refine (exp_up (d := -(r*(exp t - 1))) (a := 1/31) ?_ (by norm_num)).1.trans (by norm_num)
    rw [abs_neg, abs_mul, abs_of_nonneg r0]
    calc r*|exp t - 1| ≤ r*(|t| * (1 + 1/64)) := by gcongr
      _ = r*s*(1 + 1/64) := by rw [ts]; ring
      _ ≤ r*(2^u.k*δ)*(1 + 1/64) := by gcongr
      _ ≤ 1/31.9*(1 + 1/64) := by gcongr
      _ ≤ _ := by norm_num
  -- The Taylor series.
  have R1 : |(c:ℝ)*w - c*P r t| ≤ (u.R:ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ c)]
    have q := rest_le rest (by omega) r0 rH s0 (by rw [mul_div_assoc, hδ]; exact s1)
    have p0 : 0 ≤ s^4*(r^4 + 7*r^3 + 8*r^2 + 2*r)/22.5 := by positivity
    calc (c:ℝ)*|w - P r t| ≤ u.top*(1 + 1/2^10)*(s^4*(r^4 + 7*r^3 + 8*r^2 + 2*r)/22.5) := by gcongr
      _ = (1 + 1/2^10)*(u.top*(s^4*(r^4 + 7*r^3 + 8*r^2 + 2*r)/22.5)) := by ring
      _ ≤ (1 + 1/2^10)*(0.98*u.R) := by gcongr
      _ = (1 + 1/2^10)*0.98*u.R := by ring
      _ ≤ 1*u.R := by gcongr; norm_num
      _ = _ := one_mul _
  -- The value at the input.
  obtain ⟨Y, hY⟩ : ∃ Y, 2^u.full*exp (-(ez*exp t)) = Y := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [← hY]; positivity
  have YT : Y ≤ u.top*(1 + 1/2^80) := by rw [← hY]; exact endm.top
  have shift : exp (-r)*w = exp (-(ez*exp t))*exp ((ez-r)*exp t) := by
    rw [← hw, ← exp_add, ← exp_add]; congr 1; ring
  have dr : |(ez-r)*exp t| ≤ 1.02*((ez+1)/2^93) := by
    rw [abs_mul, abs_of_pos ept, abs_sub_comm, mul_comm]; gcongr
  have dr' : 1.02*((ez+1)/2^93) ≤ 1/2^80 := by
    calc 1.02*((ez+1)/2^93) ≤ 1.02*(1/2^84) := mul_le_mul_of_nonneg_left rough.2 (by norm_num)
      _ ≤ _ := by norm_num
  obtain ⟨y1, y2⟩ := exp_up (dr.trans dr') (by norm_num)
  have y3 : |exp ((ez-r)*exp t) - 1| ≤ 1.03*((ez+1)/2^93) := by
    refine y2.trans ?_
    have : 0 ≤ (ez+1)/2^93 := by linarith [abs_nonneg (r-ez)]
    calc |(ez-r)*exp t| * (1 + 1/2^80) ≤ 1.02*((ez+1)/2^93)*(1 + 1/2^80) := by gcongr
      _ = 1.02*(1 + 1/2^80)*((ez+1)/2^93) := by ring
      _ ≤ _ := by gcongr; norm_num
  have y1 : exp ((ez-r)*exp t) ≤ 1.01 := y1.trans (by norm_num)
  have q0 : 0 ≤ ez+1 := by linarith
  have A4 : |(c:ℝ)*w - Y| ≤ 1.04 + Y*((ez+1)/2^92) := by
    have a : |(c:ℝ)*w - 2^u.full*exp (-r)*w| ≤ 1.04 + Y*(1.01*(18*(ez+1)/2^100)) := by
      rw [← sub_mul, abs_mul, abs_of_pos w1.2]
      have b : 3*r + 17 ≤ 18*(ez+1) := by linarith [rb.2, rough.2, show (1:ℝ)/2^84 ≤ 1/100 by norm_num]
      calc |(c:ℝ) - 2^u.full*exp (-r)| * w ≤ (1 + 2^u.full*exp (-r)*((3*r+17)/2^100))*w := by
            have := w1.2.le; gcongr
        _ = w + 2^u.full*(exp (-r)*w)*((3*r+17)/2^100) := by ring
        _ = w + Y*exp ((ez-r)*exp t)*((3*r+17)/2^100) := by rw [shift, ← hY]; ring
        _ ≤ 1.04 + Y*1.01*(18*(ez+1)/2^100) := by gcongr; exact w1.1
        _ = _ := by ring
    have b : |2^u.full*exp (-r)*w - Y| ≤ Y*(1.03*((ez+1)/2^93)) := by
      rw [show 2^u.full*exp (-r)*w - Y = Y*(exp ((ez-r)*exp t) - 1) by rw [mul_assoc, shift, ← hY]; ring, abs_mul, abs_of_pos Y0]
      gcongr
    refine (abs_sub_le _ _ _).trans ((add_le_add a b).trans ?_)
    rw [add_assoc, ← mul_add]
    gcongr; linarith
  -- The slack of the run.
  have sl : 3*((Sweep.powers (2^u.k) : ℕ) : ℝ) + u.R + Y*((ez+1)/2^92) + 6 ≤ u.slack := by
    have f := (abs_le.mp (floor_near (u.top*(u.high+U)) (b := U*2^92) (by rw [U_eq]; positivity))).1
    push_cast at f
    rw [unit_real] at f
    have a : ((u.slack : ℕ) : ℝ) = 3*((Sweep.powers (2^u.k) : ℕ) : ℝ) + u.R + ((u.top*(u.high+U)/(U*2^92) : ℕ) : ℝ) + 8 := by
      unfold Run.slack; push_cast; rfl
    have H0 : 0 ≤ (u.high:ℝ)/2^100 := by positivity
    have b : Y*((ez+1)/2^92) ≤ (u.top:ℝ)*(u.high+2^100)/(2^100*2^92) + 1 := by
      have e7 : (ez+1)/2^92 ≤ ((u.high:ℝ)/2^100+1)*(1 + 1/2^60)/2^92 :=
        div_le_div_of_nonneg_right (by have := endz.high; linarith) (by positivity)
      have H7 : (u.high:ℝ)/2^100 ≤ 2^7 := by
        have : (u.high:ℝ)*(2^20+1) ≤ 2^(u.e+120) := by exact_mod_cast he
        have p : (2:ℝ)^(u.e+120) ≤ 2^127 := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_iff₀ (by positivity)]
        linarith
      have M : (u.top:ℝ)*((u.high:ℝ)/2^100+1) ≤ 2^91*(2^7+1) := mul_le_mul T91 (by linarith) (by positivity) (by positivity)
      calc Y*((ez+1)/2^92) ≤ (u.top:ℝ)*(1 + 1/2^80)*(((u.high:ℝ)/2^100+1)*(1 + 1/2^60)/2^92) :=
            mul_le_mul YT e7 (div_nonneg q0 (by positivity)) (by positivity)
        _ = ((u.top:ℝ)*((u.high:ℝ)/2^100+1))*((1 + 1/2^80)*(1 + 1/2^60)/2^92) := by ring
        _ ≤ ((u.top:ℝ)*((u.high:ℝ)/2^100+1))/2^92 + 1 := by
            generalize (u.top:ℝ)*((u.high:ℝ)/2^100+1) = μ at *
            linarith
        _ = _ := by ring
    rw [a]
    linarith
  have total : |((cubicAt c0 c1 c2 c3 i : ℤ) : ℝ) - Y| ≤ (u.slack:ℝ) := by
    have a := abs_sub_le ((cubicAt c0 c1 c2 c3 i : ℤ) : ℝ) (c*P r t) (c*w)
    have b := abs_sub_le ((cubicAt c0 c1 c2 c3 i : ℤ) : ℝ) (c*w) Y
    rw [abs_sub_comm (c*P r t) (c*w)] at a
    linarith
  have farR : (u.D:ℝ) ≤ |((cubicAt c0 c1 c2 c3 i : ℤ) : ℝ) - z*2^N| := by
    have := (Nat.cast_le (α := ℝ)).mpr far
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    push_cast at this
    exact this
  have G2 : exp (-(ez*exp t))*2^u.h - z = (Y - z*2^N)/2^N := by
    rw [← hY, full, pow_add]; field_simp
  have p : (0:ℝ) < 2^N := by positivity
  rw [G2, abs_div, abs_of_pos p]
  gcongr
  have := abs_sub_le ((cubicAt c0 c1 c2 c3 i : ℤ) : ℝ) Y ((z:ℝ)*2^N)
  linarith

/-! ### The arithmetic -/

open AsIfReal.Expm1 (scale_rounds)

theorem fneg_val (w : W) : val (fneg w) = -val w := neg_val w

theorem pair_ends {v : DF} (p : Exp.Pair v.hi v.lo) {a b : ℝ} (lo : a ≤ realPair v) (hi : realPair v ≤ b) (a0 : 0 < a) :
    finite v.hi ∧ finite v.lo ∧ |real v.lo| ≤ 1/2^24 * |real v.hi| ∧ a*(1 - 1/2^23) ≤ real v.hi ∧
      real v.hi ≤ b*(1 + 1/2^23) := by
  have r : |real v.lo| ≤ 1/2^24 * |real v.hi| := by
    unfold real
    exact AsIfReal.Softsign.natAbs_real p.ratio
  have r' := abs_le.mp r
  unfold realPair at lo hi
  have pos : 0 ≤ real v.hi := by
    by_contra c
    rw [not_le] at c
    rw [abs_of_neg c] at r'
    linarith [r'.2]
  rw [abs_of_nonneg pos] at r'
  exact ⟨p.hi, p.lo, r, by linarith [r'.2], by linarith [r'.1]⟩

/-- The exponent of the first exponential. -/
theorem exponent_ends {e W : ℝ} {K : ℤ} (h : W = e*2^(-K)) (lo : 0.98 ≤ W) (hi : W ≤ 2.02) (e0 : 1/2^29 ≤ e) (e1 : e ≤ 2^8) :
    -40 ≤ K ∧ K ≤ 10 := by
  have back : e = W*2^K := by
    rw [h, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  constructor
  · by_contra c
    have a : (2:ℝ)^K ≤ 2^(-41:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : e ≤ 2.02*2^(-41:ℤ) := by rw [back]; gcongr
    linarith
  · by_contra c
    have a : (2:ℝ)^(11:ℤ) ≤ 2^K := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : 0.98*(2:ℝ)^(11:ℤ) ≤ e := by rw [back]; gcongr
    linarith

set_option maxHeartbeats 2000000 in
/-- **The argument of the second exponential** is `-exp (-x)`, up to a small relative error. -/
theorem inner_real {x : W} (fx : finite x) {e1 : ℕ} (he : e1 ≤ 7) (hx : (val x).natAbs ≤ 2^(149+e1))
    {e : ℝ} (hexp : e = exp (-real x)) (e29 : 1/2^29 ≤ e) (e8 : e ≤ 2^8) :
    finite (inner (fneg x)).hi ∧ finite (inner (fneg x)).lo ∧
      2^24*(val (inner (fneg x)).lo).natAbs ≤ (val (inner (fneg x)).hi).natAbs ∧
      |realPair (inner (fneg x)) + e| ≤ e*((18.1 + 5*2^e1)/2^48) ∧
      |real (inner (fneg x)).hi| ≤ e*(1 + 1/2^21) ∧ real (inner (fneg x)).hi ≤ -(e*(1 - 1/2^21)) := by
  have fn : finite (fneg x) := finite_neg fx
  have hv : (val (fneg x)).natAbs ≤ 2^(149+e1) := by rw [fneg_val, Int.natAbs_neg]; exact hx
  have c := AsIfReal.computed fn he hv
  rw [AsIfReal.Softsign.real_neg] at c
  unfold AsIf.Gumbel.inner
  generalize (asif_exp_df_scaled ⟨fneg x, 0#32⟩).1 = v at *
  generalize (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2 = k at *
  obtain ⟨W, hW⟩ : ∃ W, W = e*2^(-k.toInt) := ⟨_, rfl⟩
  have low := c.low
  have high := c.high
  have err := c.err
  have tiny := AsIfReal.tiny_error he
  have p1 : (1:ℝ) ≤ 2^e1 := one_le_pow₀ (by norm_num)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ((17:ℝ) + 5*2^e1)/2^48 = ρ := ⟨_, rfl⟩
  rw [← hexp, ← hW] at low high err
  rw [hρ] at err tiny
  have ρ0 : 0 ≤ ρ := by rw [← hρ]; positivity
  obtain ⟨k1, k2⟩ := exponent_ends hW low high e29 e8
  obtain ⟨fw, vw⟩ := scale_word k1 k2
  have near := abs_le.mp err
  have ρW : ρ*W ≤ 1/2^38*W := by gcongr
  obtain ⟨fh, fl, ratio, h1, h2⟩ := pair_ends c.pair (a := W*(1 - 1/2^38)) (b := W*(1 + 1/2^38))
    (by linarith [near.1]) (by linarith [near.2]) (by linarith)
  -- The scale.
  obtain ⟨S, hS⟩ : ∃ S : ℝ, (2:ℝ)^k.toInt = S := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [← hS]; positivity
  have back : e = W*S := by
    rw [hW, ← hS, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have rw' : real (scaleWord k) = S := by
    unfold real
    rw [vw, ← hS, show (2:ℝ)^149 = 2^(149:ℤ) by norm_num, div_eq_mul_inv, ← zpow_neg]
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (show 0 ≤ 149 + k.toInt by linarith),
      show (149:ℤ) + k.toInt + -149 = k.toInt by ring]
  have fh' : finite (fneg v.hi) := finite_neg fh
  have fl' : finite (fneg v.lo) := finite_neg fl
  have hreal : ((val v.hi : ℤ) : ℝ) = real v.hi*2^149 := by unfold real; field_simp
  have hpos : 0 < real v.hi := lt_of_lt_of_le (by linarith) h1
  have habs : (((val v.hi).natAbs : ℕ) : ℝ) = real v.hi*2^149 := by
    rw [Nat.cast_natAbs, Int.cast_abs, hreal, abs_of_pos (by positivity)]
  have size1 : 2^147 ≤ (val (fneg v.hi)).natAbs := by
    rw [fneg_val, Int.natAbs_neg]
    have : (2:ℝ)^147 ≤ (((val v.hi).natAbs : ℕ) : ℝ) := by rw [habs]; linarith
    exact_mod_cast this
  have size2 : (val (fneg v.hi)).natAbs ≤ 2^151 := by
    rw [fneg_val, Int.natAbs_neg]
    have : (((val v.hi).natAbs : ℕ) : ℝ) ≤ 2^151 := by rw [habs]; linarith
    exact_mod_cast this
  obtain ⟨g1, g2, g3, g4⟩ := scaled_pair fh' fl' fw
    (by rw [fneg_val, fneg_val, Int.natAbs_neg, Int.natAbs_neg]; exact c.pair.ratio)
    (p := (149 + k.toInt).toNat) (by omega) (by omega) (by exact_mod_cast vw) size1 size2
  have A1 : real (fmul (fneg v.hi) (scaleWord k)) = -(real v.hi*S) := by
    have h : ((val (fmul (fneg v.hi) (scaleWord k)) : ℤ) : ℝ)*2^149 = ((val (fneg v.hi) : ℤ) : ℝ)*((val (scaleWord k) : ℤ) : ℝ) := by
      rw [vw]; exact_mod_cast g3
    have a : real (fmul (fneg v.hi) (scaleWord k)) = real (fneg v.hi)*real (scaleWord k) := by
      unfold real; rw [div_mul_div_comm, ← h]; field_simp
    rw [a, rw', AsIfReal.Softsign.real_neg, neg_mul]
  -- The low word.
  have hS1 : real v.hi*S ≤ e*(1 + 1/2^22) := by
    rw [back]
    calc real v.hi*S ≤ W*(1 + 1/2^38)*(1 + 1/2^23)*S := by gcongr
      _ = W*S*((1 + 1/2^38)*(1 + 1/2^23)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hS2 : e*(1 - 1/2^22) ≤ real v.hi*S := by
    rw [back]
    calc W*S*(1 - 1/2^22) ≤ W*S*((1 - 1/2^38)*(1 - 1/2^23)) := by gcongr; norm_num
      _ = W*(1 - 1/2^38)*(1 - 1/2^23)*S := by ring
      _ ≤ _ := by gcongr
  have lS : |real v.lo*S| ≤ 1/2^24*(e*(1 + 1/2^22)) := by
    rw [abs_mul, abs_of_pos S0]
    calc |real v.lo| * S ≤ 1/2^24*|real v.hi| * S := by gcongr
      _ = 1/2^24*(real v.hi*S) := by rw [abs_of_pos hpos]; ring
      _ ≤ _ := by gcongr
  have A2 := (AsIfReal.Softsign.mul_real fl' fw (by
    rw [AsIfReal.Softsign.real_neg, rw', neg_mul, abs_neg]; refine lS.trans ?_; linarith)).2
  rw [AsIfReal.Softsign.real_neg, rw', neg_mul, abs_neg] at A2
  have A2 : |real (fmul (fneg v.lo) (scaleWord k)) + real v.lo*S| ≤ e*(1.05/2^48) := by
    rw [← sub_neg_eq_add]
    refine A2.trans ?_
    calc 8388609/2^47*|real v.lo*S| + 1/2^149 ≤ 8388609/2^47*(1/2^24*(e*(1 + 1/2^22))) + 1/2^149 := by gcongr
      _ = e*(8388609/2^47*(1/2^24)*(1 + 1/2^22)) + 1/2^149 := by ring
      _ ≤ e*(1.04/2^48) + e*(0.01/2^48) := by
          gcongr
          · norm_num
          · calc (1:ℝ)/2^149 ≤ 1/2^29*(0.01/2^48) := by norm_num
              _ ≤ _ := by gcongr
      _ = _ := by ring
  refine ⟨g1, g2, g4, ?_, ?_, ?_⟩
  · unfold realPair arg
    dsimp only
    rw [A1]
    have m : |(realPair v - W)*S| ≤ ρ*e := by
      rw [abs_mul, abs_of_pos S0, back, ← mul_assoc]; gcongr
    unfold realPair at m
    have t := abs_add_le (real (fmul (fneg v.lo) (scaleWord k)) + real v.lo*S) (-((real v.hi + real v.lo - W)*S))
    rw [abs_neg, show real (fmul (fneg v.lo) (scaleWord k)) + real v.lo*S + -((real v.hi + real v.lo - W)*S) =
      -(real v.hi*S) + real (fmul (fneg v.lo) (scaleWord k)) + W*S by ring, ← back] at t
    refine t.trans ((add_le_add A2 m).trans ?_)
    have e0 : 0 ≤ e := le_trans (by positivity) e29
    rw [← hρ, show e*(1.05/2^48) + (17 + 5*2^e1)/2^48*e = e*((18.05 + 5*2^e1)/2^48) by ring]
    gcongr; norm_num
  · unfold arg
    dsimp only
    rw [A1, abs_neg, abs_of_pos (by positivity)]
    refine hS1.trans ?_
    gcongr <;> norm_num
  · unfold arg
    dsimp only
    rw [A1]
    apply neg_le_neg
    refine le_trans ?_ hS2
    gcongr <;> norm_num

/-- **The arithmetic.** The result rounds a number `s` close to `exp (-e)`. -/
theorem next_near {x : W} (fx : finite x) {e1 e2 : ℕ} (he : e1 ≤ 7) (hx : (val x).natAbs ≤ 2^(149+e1)) (he2 : e2 ≤ 7)
    {e : ℝ} (hexp : e = exp (-real x)) (e29 : 1/2^29 ≤ e) (e8 : e ≤ 2^8)
    (size : |real (inner (fneg x)).hi| ≤ 2^e2) :
    ∃ s, 0 < s ∧ Nearest s (next x) ∧
      |s - exp (-e)| ≤ exp (-e)*((e*(18.2 + 5*2^e1) + (17.1 + 5*2^e2))/2^48) := by
  have p2 : (2:ℝ)^e2 ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he2
  have p1 : (2:ℝ)^e1 ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  obtain ⟨f1, f2, ratio, near, -, -⟩ := inner_real fx he hx hexp e29 e8
  unfold next
  generalize inner (fneg x) = a at *
  have V : Exp.Valid a e2 := ⟨f1, f2, ratio, he2, by
    have h := size
    unfold real at h
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)] at h
    have : (((val a.hi).natAbs : ℕ) : ℝ) ≤ 2^(149+e2) := by
      rw [Nat.cast_natAbs, Int.cast_abs, pow_add, mul_comm]; exact h
    exact_mod_cast this⟩
  have c := AsIfReal.exp_core V
  dsimp only at c
  obtain ⟨p, small, err, low, high⟩ := c
  have tiny := AsIfReal.tiny_error he2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ((17:ℝ) + 5*2^e2)/2^48 = ρ := ⟨_, rfl⟩
  rw [hρ] at err tiny
  have ρ0 : 0 ≤ ρ := by rw [← hρ]; positivity
  generalize (asif_exp_df_scaled a).1 = v at *
  generalize (asif_exp_df_scaled a).2 = k at *
  obtain ⟨A, hA⟩ : ∃ A, realPair a = A := ⟨_, rfl⟩
  rw [hA] at near err low high
  obtain ⟨S, hS⟩ : ∃ S : ℝ, (2:ℝ)^k.toInt = S := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [← hS]; positivity
  have inv : (2:ℝ)^(-k.toInt)*S = 1 := by rw [← hS, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  obtain ⟨W, hW⟩ : ∃ W, exp A*2^(-k.toInt) = W := ⟨_, rfl⟩
  rw [hW] at err low high
  have back : exp A = W*S := by rw [← hW, mul_assoc, inv, mul_one]
  have ρW : ρ*W ≤ 1/2^38*2.02 := by gcongr
  have b := abs_le.mp err
  have vlo : 0.9 ≤ realPair v := by linarith [b.1]
  have vhi : realPair v ≤ 3 := by linarith [b.2]
  have R := scale_rounds p (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_of_nonneg (by linarith)]; norm_num; linarith) small
  rw [hS] at R
  have s0 : 0 < realPair v*S := by apply mul_pos _ S0; linarith
  refine ⟨realPair v*S, s0, ?_, ?_⟩
  · rcases R with ⟨-, n⟩ | ⟨n, -⟩
    · exact n
    · exact absurd n (not_lt.mpr s0.le)
  -- The two errors.
  obtain ⟨η, hη⟩ : ∃ η, e*((18.1 + 5*2^e1)/2^48) = η := ⟨_, rfl⟩
  rw [hη] at near
  have η0 : 0 ≤ η := by rw [← hη]; have : 0 ≤ e := by linarith [show (0:ℝ) < 1/2^29 by norm_num]
                        positivity
  have η1 : η ≤ 1/2^30 := by
    rw [← hη]
    calc e*((18.1 + 5*2^e1)/2^48) ≤ 2^8*((18.1 + 5*2^7)/2^48) := by gcongr
      _ ≤ _ := by norm_num
  have F := exp_pos (-e)
  have split : exp A = exp (-e)*exp (A+e) := by rw [← exp_add]; ring_nf
  obtain ⟨g1, g2⟩ := exp_up (near.trans η1) (by norm_num)
  have m1 : |realPair v*S - exp A| ≤ ρ*exp A := by
    rw [back, ← sub_mul, abs_mul, abs_of_pos S0, ← mul_assoc]; gcongr
  have m2 : |exp A - exp (-e)| ≤ exp (-e)*(η*(1 + 1/2^30)) := by
    rw [split, show exp (-e)*exp (A+e) - exp (-e) = exp (-e)*(exp (A+e) - 1) by ring, abs_mul, abs_of_pos F]
    gcongr
    exact g2.trans (by gcongr)
  have m3 : ρ*exp A ≤ exp (-e)*(ρ*(1 + 1/2^29)) := by
    rw [split]
    calc ρ*(exp (-e)*exp (A+e)) = exp (-e)*(ρ*exp (A+e)) := by ring
      _ ≤ _ := by gcongr; exact g1.trans (by norm_num)
  refine (abs_sub_le _ _ _).trans ((add_le_add (m1.trans m3) m2).trans ?_)
  rw [← mul_add]
  gcongr
  rw [← hρ, ← hη]
  have e0 : 0 ≤ e := by linarith [show (0:ℝ) < 1/2^29 by norm_num]
  have t1 : (17 + 5*2^e2)*(1 + 1/2^29) ≤ (17.1:ℝ) + 5*2^e2 := by linarith
  have t2 : (18.1 + 5*2^e1)*(1 + 1/2^30) ≤ (18.2:ℝ) + 5*2^e1 := by linarith
  calc (17 + 5*2^e2)/2^48*(1 + 1/2^29) + e*((18.1 + 5*2^e1)/2^48)*(1 + 1/2^30)
      = (e*((18.1 + 5*2^e1)*(1 + 1/2^30)) + (17 + 5*2^e2)*(1 + 1/2^29))/2^48 := by ring
    _ ≤ _ := by gcongr

/-! ### Every input -/

/-- The input, from its code. -/
theorem code_real {x : W} (lo : 2^23 ≤ x.toNat % 2^31) :
    -real x = cond (decide (2^31 ≤ x.toNat)) 1 (-1)*(((2^23 + x.toNat%2^23 : ℕ) : ℝ)*2^(x.toNat%2^31/2^23)/2^150) := by
  have m := AsIf.Atan.mag_toNat x
  have r := (Atan.real_code (a := AsIf.Atan.mag x) rfl rfl (by omega) (by omega)).2
  rw [m, show x.toNat % 2^31 % 2^23 = x.toNat % 2^23 by omega] at r
  rw [← r]
  unfold real
  rw [AsIf.MathCore.val_signed x, AsIf.MathCore.val_signed (AsIf.Atan.mag x), m, Nat.mod_mod, ite_eq_right (show ¬2^31 ≤ x.toNat % 2^31 by omega)]
  by_cases s : 2^31 ≤ x.toNat
  · rw [ite_eq_left s, decide_eq_true s, Bool.cond_true]; push_cast; ring
  · rw [ite_eq_right s, decide_eq_false s, Bool.cond_false]; push_cast; ring

theorem size_val {x : W} (lo : 2^23 ≤ x.toNat % 2^31) (_hi : x.toNat % 2^31 < 2^31) {e : ℕ} (h : x.toNat%2^31/2^23 ≤ e + 126) :
    (val x).natAbs ≤ 2^(149+e) := by
  rw [(val_code x).1, value_fields lo]
  calc (2^23 + x.toNat%2^31%2^23)*2^(x.toNat%2^31/2^23-1) ≤ 2^24*2^(e+125) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The arithmetic in a run. -/
theorem run_nearest {x : W} (fx : finite x) (lo : 2^23 ≤ x.toNat % 2^31) {u : Run} (ok : u.ok = true)
    (hneg : u.neg = decide (2^31 ≤ x.toNat)) (hb : u.b = x.toNat%2^31/2^23)
    (l1 : u.lo ≤ 2^23 + x.toNat%2^23) (l2 : 2^23 + x.toNat%2^23 < u.hi)
    (clear : u.clear (Packed.moments (28+6*u.k) u.k) = true) (hl : 2^23 + x.toNat%2^23 ∉ u.skip) :
    Nearest (G (real x)) (next x) := by
  have far := run_far ok clear l1 l2 hl
  obtain ⟨ends, e29, -⟩ := ends_of ok l1 l2
  obtain ⟨b1, b2, -, h1, e7, -, -, -, -, -, he, -, -, -, room, half, -, -, -, -⟩ := ok_split ok
  have c := code_real lo
  have e : er u.neg (((2^23 + x.toNat%2^23 : ℕ) : ℝ)*2^u.b/2^150) = exp (-real x) := by
    unfold er; rw [c, hneg, hb]
  rw [e] at far ends e29
  obtain ⟨r, hr⟩ : ∃ r, r = exp (-real x) := ⟨_, rfl⟩
  have g : G (real x) = exp (-r) := by unfold G; rw [hr]
  rw [← hr] at far ends e29
  have r0 : 0 ≤ r := by rw [hr]; positivity
  rw [g]
  have small := ends.small
  have r8 : r ≤ 2^8 := by linarith
  have hx := size_val (e := u.b-126) lo (by omega) (by omega)
  have top := (inner_real fx (by omega) hx hr e29 r8).2.2.2.2.1
  have T0 : (0:ℝ) ≤ u.top := by positivity
  have H0 : 0 ≤ (u.high:ℝ)/2^100 := by positivity
  obtain ⟨s, -, n, near⟩ := next_near fx (by omega) hx e7 hr e29 r8 (by
    refine top.trans ?_
    have a : (u.high : ℝ)*(2^20+1) ≤ 2^(u.e+120) := by exact_mod_cast he
    have b : (u.high : ℝ)/2^100*(1 + 1/2^20) ≤ 2^u.e := by
      rw [pow_add] at a
      rw [show (u.high : ℝ)/2^100*(1 + 1/2^20) = u.high*(2^20+1)/2^120 by ring, div_le_iff₀ (by positivity)]
      exact a
    have := ends.high
    linarith)
  obtain ⟨N, hN⟩ : ∃ N, 26+3*u.k = N := ⟨_, rfl⟩
  rw [hN] at far half
  have full : u.full = N + u.h := by unfold Run.full; omega
  obtain ⟨δ, hδ⟩ : ∃ δ, ((u.D:ℝ) - u.slack)/2^N = δ := ⟨_, rfl⟩
  rw [hδ] at far
  have N0 : (0:ℝ) < 2^N := by positivity
  have h0 : (0:ℝ) < 2^u.h := by positivity
  have half : δ ≤ 1/2 := by
    have : 2*(u.D:ℝ) ≤ 2^N := by exact_mod_cast half
    rw [← hδ, div_le_iff₀ N0]
    have : (0:ℝ) ≤ u.slack := by positivity
    linarith
  have all := AtOver.far_low h1 ends.lo ends.hi half far
  -- The largest error of the arithmetic.
  have need : u.top*(((u.high:ℝ)/2^100*(21 + 5*2^(u.b-126)) + (18 + 5*2^u.e))/2^48) ≤ u.need := by
    have f1 := (abs_le.mp (floor_near (u.high*(21 + 5*2^(u.b-126)) + (18 + 5*2^u.e)*U) (b := 2^48) (by positivity))).1
    have f2 := (abs_le.mp (floor_near (u.top*errAt u.b u.e u.high) (b := U) (by rw [U_eq]; positivity))).1
    have a1 : ((errAt u.b u.e u.high : ℕ) : ℝ) = (((u.high*(21 + 5*2^(u.b-126)) + (18 + 5*2^u.e)*U)/2^48 : ℕ) : ℝ) + 1 := by
      unfold errAt; push_cast; rfl
    have a2 : ((u.need : ℕ) : ℝ) = ((u.top*errAt u.b u.e u.high/U : ℕ) : ℝ) + 1 := by unfold Run.need; push_cast; rfl
    push_cast at f1 f2
    rw [unit_real] at f1 f2
    have q : ((u.high:ℝ)*(21 + 5*2^(u.b-126)) + (18 + 5*2^u.e)*2^100)/2^48 ≤ (errAt u.b u.e u.high : ℕ) := by rw [a1]; linarith
    rw [a2]
    calc _ = (u.top:ℝ)*(((u.high:ℝ)*(21 + 5*2^(u.b-126)) + (18 + 5*2^u.e)*2^100)/2^48)/2^100 := by field_simp
      _ ≤ (u.top:ℝ)*(errAt u.b u.e u.high : ℕ)/2^100 := by gcongr
      _ ≤ _ := by linarith
  have err : |s - exp (-r)| * 2^u.h < δ := by
    rw [← hδ, lt_div_iff₀ N0]
    have a : (u.slack:ℝ) + u.need + 1 ≤ u.D := by exact_mod_cast room
    have p1 : (1:ℝ) ≤ 2^(u.b-126) := one_le_pow₀ (by norm_num)
    have p2 : (1:ℝ) ≤ 2^u.e := one_le_pow₀ (by norm_num)
    calc |s - exp (-r)| * 2^u.h*2^N
        ≤ exp (-r)*((r*(18.2 + 5*2^(u.b-126)) + (17.1 + 5*2^u.e))/2^48)*2^u.h*2^N := by gcongr
      _ = 2^u.full*exp (-r)*((r*(18.2 + 5*2^(u.b-126)) + (17.1 + 5*2^u.e))/2^48) := by rw [full, pow_add]; ring
      _ ≤ u.top*(1 + 1/2^80)*(((u.high:ℝ)/2^100*(1 + 1/2^60)*(18.2 + 5*2^(u.b-126)) + (17.1 + 5*2^u.e))/2^48) := by
          exact mul_le_mul ends.top (div_le_div_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_right ends.high (by positivity)) le_rfl) (by positivity)) (by positivity) (by positivity)
      _ = u.top*(((u.high:ℝ)/2^100*((1 + 1/2^80)*(1 + 1/2^60)*(18.2 + 5*2^(u.b-126))) + (1 + 1/2^80)*(17.1 + 5*2^u.e))/2^48) := by ring
      _ ≤ u.top*(((u.high:ℝ)/2^100*(21 + 5*2^(u.b-126)) + (18 + 5*2^u.e))/2^48) := by
          have q1 : (2:ℝ)^(u.b-126) ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (by omega)
          have q2 : (2:ℝ)^u.e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) e7
          gcongr
          · linarith
          · linarith
      _ ≤ u.need := need
      _ < _ := by linarith
  refine Softsign.nearest_far (ε := δ/2^u.h) n ((lt_div_iff₀ h0).mpr err) fun i => ?_
  rw [div_le_iff₀ h0]
  exact all i

/-! ### Listed inputs -/

theorem cut_zero_le (i : ℕ) : cut 0 ≤ cut i := by
  unfold cut
  have : (mid 0 : ℝ) ≤ mid i := by exact_mod_cast mid_mono (Nat.zero_le i)
  gcongr

theorem inside_nearest {y : W} {E : ℕ} (ok : inside y.toNat E = true) {e : ℝ} (n : |(E:ℝ)/2^100 - e| ≤ (e+1)/2^93)
    (e0 : 0 ≤ e) (e1 : e ≤ 200) : Nearest (exp (-e)) y := by
  unfold inside at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at ok
  obtain ⟨⟨top, lo⟩, hi⟩ := ok
  have v := value_near n e0 e1
  have tiny : (e+1)/2^92 ≤ 1/2^83 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have F := exp_pos (-e)
  have v := abs_le.mp (v.trans (mul_le_mul_of_nonneg_left tiny F.le))
  obtain ⟨M, hM⟩ : ∃ M, fallM E = M := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, fallQ E = q := ⟨_, rfl⟩
  rw [hM, hq] at lo hi v
  have q0 : (0:ℝ) < 2^q := by positivity
  obtain ⟨V, hV⟩ : ∃ V, (M:ℝ)/2^100/2^q = V := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [← hV]; positivity
  rw [hV] at v
  have margin : ((M*2^50 : ℕ) : ℝ)/2^80 ≤ ((M*2^50/2^80 + 1 : ℕ) : ℝ) := by
    have := (abs_le.mp (floor_near (M*2^50) (b := 2^80) (by positivity))).1
    push_cast at this ⊢
    linarith
  have mV : ((M*2^50 : ℕ) : ℝ) = V*2^150*2^q := by
    rw [← hV, show (2:ℝ)^150 = 2^100*2^50 by rw [← pow_add]]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  rw [mV] at margin
  have hi : V*(1 + 1/2^80) < cut y.toNat := by
    have : ((M*2^50 : ℕ) : ℝ) + ((M*2^50/2^80 + 1 : ℕ) : ℝ) < (mid y.toNat : ℝ)*2^q := by exact_mod_cast hi
    rw [mV] at this
    unfold cut
    rw [lt_div_iff₀ (by positivity)]
    have : V*(1 + 1/2^80)*2^150*2^q < (mid y.toNat : ℝ)*2^q := by
      calc _ = V*2^150*2^q + V*2^150*2^q/2^80 := by ring
        _ < _ := by linarith
    exact lt_of_mul_lt_mul_right this q0.le
  have fh : exp (-e) < cut y.toNat := by
    refine lt_of_le_of_lt (undo F.le (T := V) (δ := 1/2^83) (by linarith [v.1]) (by norm_num) (by norm_num)) (lt_of_le_of_lt ?_ hi)
    gcongr; norm_num
  rcases lo with z | lo
  · rw [z] at fh
    refine ⟨by omega, fun i _ => ?_⟩
    rw [z]
    have c := cut_zero_le i
    constructor
    · intro h; omega
    · rintro (h | ⟨h, -⟩) <;> linarith
  · rcases Nat.eq_zero_or_pos y.toNat with z | pos
    · rw [z] at fh
      refine ⟨by omega, fun i _ => ?_⟩
      rw [z]
      have c := cut_zero_le i
      constructor
      · intro h; omega
      · rintro (h | ⟨h, -⟩) <;> linarith
    refine LogNormPdf.nearest_of_cuts pos top.le ?_ fh
    have lo : cut (y.toNat-1) < V*(1 - 1/2^80) := by
      have : (mid (y.toNat-1) : ℝ)*2^q + ((M*2^50/2^80 + 1 : ℕ) : ℝ) < ((M*2^50 : ℕ) : ℝ) := by exact_mod_cast lo
      rw [mV] at this
      unfold cut
      rw [div_lt_iff₀ (by positivity)]
      have : (mid (y.toNat-1) : ℝ)*2^q < V*(1 - 1/2^80)*2^150*2^q := by
        calc _ < V*2^150*2^q - V*2^150*2^q/2^80 := by linarith
          _ = _ := by ring
      exact lt_of_mul_lt_mul_right this q0.le
    refine lo.trans_le ?_
    have a : V*(1 - 1/2^80) ≤ exp (-e)*((1 + 1/2^83)*(1 - 1/2^80)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [v.2]) (by norm_num)
    refine a.trans ?_
    calc exp (-e)*((1 + 1/2^83)*(1 - 1/2^80)) ≤ exp (-e)*1 := by gcongr; norm_num
      _ = _ := mul_one _

/-- `exp (-x)` for the inputs that are computed. -/
theorem rate_bounds {x : W} (lo : 0x31800000 ≤ x.toNat % 2^31) (pos : x.toNat < 2^31 → x.toNat < 0x41a00000)
    (negs : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40a00000) :
    |((rateAt x.toNat : ℕ) : ℝ)/2^100 - exp (-real x)| ≤ (exp (-real x)+1)/2^93 ∧ exp (-real x) ≤ 148.5 ∧
      1/2^29 ≤ exp (-real x) := by
  have c := code_real (x := x) (by omega)
  have m := AsIf.Atan.mag_toNat x
  have r := (Atan.real_code (a := AsIf.Atan.mag x) rfl rfl (by omega) (by omega)).2
  rw [m, show x.toNat % 2^31 % 2^23 = x.toNat % 2^23 by omega] at r
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((2^23 + x.toNat%2^23 : ℕ) : ℝ)*2^(x.toNat%2^31/2^23)/2^150 := ⟨_, rfl⟩
  rw [← hz] at c r
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have low {n : ℕ} {j : ℕ} (h : x.toNat % 2^31 < j) (hj : Grid.value F.n j = n*2^149) : z ≤ n := by
    have b := (Hypot1.abs_between (x := x) (i := 0) (j := j) (by omega) h.le).2
    rw [hj] at b
    have : |real x| = z := by
      rw [← abs_neg, c]
      by_cases s : 2^31 ≤ x.toNat
      · rw [decide_eq_true s, Bool.cond_true, one_mul, abs_of_nonneg z0]
      · rw [decide_eq_false s, Bool.cond_false, neg_one_mul, abs_neg, abs_of_nonneg z0]
    rw [this] at b
    refine b.trans (le_of_eq ?_)
    push_cast; field_simp; norm_num
  have z20 : z ≤ 20 := by
    have := low (n := 20) (j := 0x41a00000) (by
      rcases Nat.lt_or_ge x.toNat (2^31) with s | s
      · have := pos s; omega
      · have := negs s; omega) (by decide +kernel)
    exact_mod_cast this
  have small : 1/2^29 ≤ exp (-20) := by
    rw [exp_neg, one_div]
    apply inv_anti₀ (exp_pos _)
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num, exp_natCast_mul]
    calc exp 1^20 ≤ 2.7182818286^20 := by gcongr; exact exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  have near := rate_near (decide (2^31 ≤ x.toNat)) (Z := (2^23 + x.toNat%2^23)*step (x.toNat%2^31/2^23)) (z := z) (by
    rw [step_real (by omega), hz]) z20
  have e : er (decide (2^31 ≤ x.toNat)) z = exp (-real x) := by unfold er; rw [c]
  rw [e] at near
  refine ⟨?_, ?_, ?_⟩
  · unfold rateAt rate
    rw [show Nat.ble (2^31) x.toNat = decide (2^31 ≤ x.toNat) by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]]
    exact near
  · rw [c]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true, one_mul]
      have z5 := low (n := 5) (negs s) (by decide +kernel)
      calc exp z ≤ exp ((5:ℕ)*1) := by apply exp_le_exp.mpr; push_cast at *; linarith
        _ = exp 1^5 := exp_natCast_mul _ _
        _ ≤ 2.7182818286^5 := by gcongr; exact exp_one_lt_d9.le
        _ ≤ _ := by norm_num
    · rw [decide_eq_false s, Bool.cond_false, neg_one_mul]
      calc exp (-z) ≤ exp 0 := by apply exp_le_exp.mpr; linarith
        _ = 1 := exp_zero
        _ ≤ _ := by norm_num
  · refine small.trans ?_
    rw [c]
    apply exp_le_exp.mpr
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true, one_mul]; linarith
    · rw [decide_eq_false s, Bool.cond_false, neg_one_mul]; linarith

/-- The result for a word whose exact rate the kernel has compared. -/
theorem rate_nearest {x y : W} (ok : inside y.toNat (rateAt x.toNat) = true) (lo : 0x31800000 ≤ x.toNat % 2^31)
    (pos : x.toNat < 2^31 → x.toNat < 0x41a00000) (negs : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40a00000) :
    Nearest (G (real x)) y := by
  obtain ⟨n, e1, -⟩ := rate_bounds lo pos negs
  exact inside_nearest ok n (exp_pos _).le (e1.trans (by norm_num))

/-! ### Results below the subnormal numbers -/

theorem cut_zero : cut 0 = 1/2^150 := by
  unfold cut; rw [show mid 0 = 1 by decide +kernel, Nat.cast_one]

theorem nearest_low {s v : ℝ} {w : W} (r : Nearest s w) (hs : s < 1/2^150) (hv : v < 1/2^150) : Nearest v w := by
  refine ⟨r.1, fun i hi => ?_⟩
  have c := cut_zero_le i
  rw [cut_zero] at c
  rw [r.2 i hi]
  constructor <;> rintro (h | ⟨h, -⟩) <;> linarith

/-- The second exponential for arguments below -128. -/
theorem wide_small {v : DF} {k : W} {q d : ℚ} (h : Exp.Power q d v k) (hq : q ≤ -160) (hd : d ≤ 1) :
    ∃ s, 0 < s ∧ s < 1/2^150 ∧ Nearest s (asif_mc_scale_df_pow2 v k) := by
  obtain ⟨p, n, r, T, hn, hk, hx, hr, hT, hV⟩ := h
  have small : k.toInt.natAbs ≤ 512 := by omega
  have h' : Exp.Power ((n:ℚ)/64 + r) 0 v k :=
    ⟨p, n, r, T, hn, hk, ⟨by linarith, by linarith⟩, hr, hT, hV⟩
  obtain ⟨err, low, high⟩ := AsIfReal.power_real h' le_rfl (by norm_num) (y := (((n:ℚ)/64 + r : ℚ) : ℝ)) (by simp)
  have y1 : (((n:ℚ)/64 + r : ℚ) : ℝ) ≤ -159 := by
    have : (n:ℚ)/64 + r ≤ -159 := by linarith [hx.1]
    exact_mod_cast this
  generalize (((n:ℚ)/64 + r : ℚ) : ℝ) = y at *
  obtain ⟨S, hS⟩ : ∃ S : ℝ, (2:ℝ)^k.toInt = S := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [← hS]; positivity
  have inv : (2:ℝ)^(-k.toInt)*S = 1 := by rw [← hS, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  obtain ⟨W, hW⟩ : ∃ W, (2:ℝ)^y*2^(-k.toInt) = W := ⟨_, rfl⟩
  rw [hW] at err low high
  have back : (2:ℝ)^y = W*S := by rw [← hW, mul_assoc, inv, mul_one]
  have ym : (2:ℝ)^y ≤ 2^(-159:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) y1
  have yn : (2:ℝ)^(-159:ℝ) = 1/2^159 := by
    rw [rpow_neg (by norm_num), one_div, show (159:ℝ) = ((159:ℕ):ℝ) by norm_num, rpow_natCast]
  rw [yn, back] at ym
  have b := abs_le.mp err
  push_cast at b
  have vlo : 0.9 ≤ realPair v := by linarith [b.1]
  have vhi : realPair v ≤ 2*W := by linarith [b.2]
  have R := scale_rounds p (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_of_nonneg (by linarith)]; norm_num; linarith) small
  rw [hS] at R
  have s0 : 0 < realPair v*S := by apply mul_pos _ S0; linarith
  refine ⟨_, s0, ?_, ?_⟩
  · calc realPair v*S ≤ 2*W*S := by gcongr
      _ = 2*(W*S) := by ring
      _ ≤ 2*(1/2^159) := by gcongr
      _ < _ := by norm_num
  · rcases R with ⟨-, n⟩ | ⟨n, -⟩
    · exact n
    · exact absurd n (not_lt.mpr s0.le)

/-- The results from `edge` on. -/
theorem edge_small {x : W} (s : 2^31 ≤ x.toNat) (h : 129*2^23 + (edge - 2^23) ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x40a00000) :
    G (real x) ≤ 1/2^150*(1 - 1/2^11) := by
  have e129 : x.toNat%2^31/2^23 = 129 := by unfold edge at h; omega
  have c := code_real (x := x) (by omega)
  rw [decide_eq_true s, Bool.cond_true, one_mul, e129] at c
  have zb : ((edge : ℕ) : ℝ)*2^129/2^150 ≤ 5 := by unfold edge; norm_num
  have n := rate_near true (Z := edge*step 129) (z := (edge : ℕ)*2^129/2^150) (step_real (by norm_num) edge).symm (by linarith)
  have eb : er true ((edge : ℕ)*2^129/2^150) ≤ 200 := by
    unfold er
    rw [Bool.cond_true, one_mul]
    calc exp _ ≤ exp ((5:ℕ)*1) := by apply exp_le_exp.mpr; push_cast at *; linarith
      _ = exp 1^5 := exp_natCast_mul _ _
      _ ≤ 2.7182818286^5 := by gcongr; exact exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  have v := (value_real (full := 210) n (er_pos _ _).le eb).2
  have ok : ((value (rate true 129 edge) (2^210) : ℕ) : ℝ) ≤ 2^60 - 2^50 := by
    refine (Nat.cast_le.mpr edge_ok).trans (le_of_eq ?_)
    rw [Nat.cast_sub (by norm_num)]; norm_num
  change _ ≤ ((value (rate true 129 edge) (2^210) : ℕ) : ℝ) + 1 at v
  have mono : er true ((edge : ℕ)*2^129/2^150) ≤ exp (-real x) := by
    unfold er
    rw [Bool.cond_true, one_mul, c]
    apply exp_le_exp.mpr
    have : ((edge : ℕ) : ℝ) ≤ ((2^23 + x.toNat%2^23 : ℕ) : ℝ) := by
      have : edge ≤ 2^23 + x.toNat%2^23 := by unfold edge at *; omega
      exact_mod_cast this
    gcongr
  have g : G (real x) ≤ exp (-er true ((edge : ℕ)*2^129/2^150)) := exp_le_exp.mpr (neg_le_neg mono)
  refine g.trans ?_
  have tiny : (er true ((edge : ℕ)*2^129/2^150)+1)/2^92 ≤ 1/2^83 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  generalize er true ((edge : ℕ)*2^129/2^150) = e at *
  have u := undo (X := 2^210*exp (-e)) (T := 2^60 - 2^50 + 1) (δ := 1/2^83) (by positivity)
    ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (v.trans (by linarith))) (by norm_num) (by norm_num)
  linarith

theorem tail_nearest {x : W} (fx : finite x) (s : 2^31 ≤ x.toNat) (h : 129*2^23 + (edge - 2^23) ≤ x.toNat % 2^31)
    (hi : x.toNat % 2^31 < 0x40a00000) : Nearest (G (real x)) (next x) := by
  have g := edge_small s h hi
  have g' : G (real x) < 1/2^150 := g.trans_lt (by norm_num)
  have low : 0x31800000 ≤ x.toNat % 2^31 := by unfold edge at h; omega
  obtain ⟨-, e1, e29⟩ := rate_bounds low (by omega) (fun _ => hi)
  obtain ⟨e, he⟩ : ∃ e, e = exp (-real x) := ⟨_, rfl⟩
  rw [← he] at e1 e29
  have hx := size_val (x := x) (e := 3) (by omega) (by omega) (by omega)
  have e8 : e ≤ 2^8 := e1.trans (by norm_num)
  obtain ⟨f1, f2, ratio, -, top, bot⟩ := inner_real fx (by norm_num) hx he e29 e8
  rcases le_or_gt (|real (inner (fneg x)).hi|) (2^7) with a | a
  · obtain ⟨t, -, n, near⟩ := next_near fx (by norm_num) hx le_rfl he e29 e8 a
    refine nearest_low n ?_ g'
    have F : G (real x) = exp (-e) := by unfold G; rw [he]
    rw [F] at g
    have b := (abs_le.mp near).2
    have F0 := exp_pos (-e)
    have q : (e*(18.2 + 5*2^3) + (17.1 + 5*2^7))/2^48 ≤ (1:ℝ)/2^30 := by linarith
    have r : exp (-e)*((e*(18.2 + 5*2^3) + (17.1 + 5*2^7))/2^48) ≤ exp (-e)*(1/2^30) := by gcongr
    calc t ≤ exp (-e)*(1 + 1/2^30) := by linarith
      _ ≤ 1/2^150*(1 - 1/2^11)*(1 + 1/2^30) := by gcongr
      _ < _ := by norm_num
  · unfold next
    generalize inner (fneg x) = b at *
    have neg : real b.hi < 0 := by
      have : 0 < e*(1 - 1/2^21) := by apply mul_pos <;> linarith
      linarith
    have back : ((val b.hi : ℤ) : ℝ) = real b.hi*2^149 := by unfold real; field_simp
    have vneg : val b.hi < 0 := by
      have : ((val b.hi : ℤ) : ℝ) < 0 := by rw [back]; exact mul_neg_of_neg_of_pos neg (by positivity)
      exact_mod_cast this
    have habs : (((val b.hi).natAbs : ℕ) : ℝ) = |real b.hi| * 2^149 := by
      rw [Nat.cast_natAbs, Int.cast_abs, back, abs_mul, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
    have lo156 : 2^156 ≤ (val b.hi).natAbs := by
      have : (2:ℝ)^156 ≤ (((val b.hi).natAbs : ℕ) : ℝ) := by
        rw [habs, show (2:ℝ)^156 = 2^7*2^149 by rw [← pow_add]]; gcongr
      exact_mod_cast this
    have hi149 : (val b.hi).natAbs ≤ 149*2^149 := by
      have : (((val b.hi).natAbs : ℕ) : ℝ) ≤ 149*2^149 := by
        rw [habs]
        have : |real b.hi| ≤ 149 := by linarith
        gcongr
      exact_mod_cast this
    have w := core_wide f1 f2 ratio vneg lo156 hi149
    obtain ⟨t, -, t1, n⟩ := wide_small w (by
      have r1 : Real32.rv b.hi ≤ -128 := by
        have : real b.hi ≤ -128 := by rw [abs_of_neg neg] at a; linarith
        rw [← AsIfReal.real_rv] at this
        exact_mod_cast this
      have r2 : Real32.rv b.hi + Real32.rv b.lo ≤ Real32.rv b.hi*(1 - 1/2^24) := by
        have l : |real b.lo| ≤ 1/2^24*|real b.hi| := by unfold real; exact AsIfReal.Softsign.natAbs_real ratio
        have : real b.lo ≤ 1/2^24*(-real b.hi) := by rw [abs_of_neg neg] at l; exact (le_abs_self _).trans l
        rw [← AsIfReal.real_rv, ← AsIfReal.real_rv] at this
        have : Real32.rv b.lo ≤ 1/2^24*(-Real32.rv b.hi) :=
          (Rat.cast_le (K := ℝ)).mp (by push_cast; linarith)
        linarith
      have r3 : (1.44:ℚ) ≤ (Exp.rate:ℚ)/2^100 := by unfold Exp.rate; norm_num
      have r4 : Real32.rv b.hi + Real32.rv b.lo ≤ -127.9 := by linarith
      nlinarith) (by norm_num)
    exact nearest_low n t1 g'

/-! ### The ends -/

theorem large_nearest {x : ℝ} (h : 20 ≤ x) : Nearest (G x) 0x3f800000#32 := by
  have p := exp_pos (-x)
  refine AtOver.nearest_unit ?_ ?_
  · have a : exp (-x) ≤ 1/2^27 := by
      have : (2:ℝ)^27 ≤ exp x := by
        calc (2:ℝ)^27 ≤ 2.7^20 := by norm_num
          _ ≤ exp 1^20 := by gcongr; linarith [exp_one_gt_d9]
          _ = exp ((20:ℕ)*1) := (exp_natCast_mul _ _).symm
          _ ≤ _ := by apply exp_le_exp.mpr; push_cast; linarith
      rw [exp_neg, one_div]
      exact inv_anti₀ (by positivity) this
    have b := add_one_le_exp (-exp (-x))
    unfold G
    linarith
  · unfold G; rw [exp_le_one_iff]; linarith

theorem small_nearest {x : ℝ} (h : x ≤ -5) : Nearest (G x) 0#32 := by
  refine AsIfReal.nearest_zero (le_of_lt ?_)
  have a : (147:ℝ) ≤ exp (-x) := by
    calc (147:ℝ) ≤ 2.718^5 := by norm_num
      _ ≤ exp 1^5 := by gcongr; linarith [exp_one_gt_d9]
      _ = exp ((5:ℕ)*1) := (exp_natCast_mul _ _).symm
      _ ≤ _ := by apply exp_le_exp.mpr; push_cast; linarith
  have b : G x ≤ exp (-147) := exp_le_exp.mpr (neg_le_neg a)
  refine b.trans_lt ?_
  rw [exp_neg, one_div]
  apply inv_strictAnti₀ (by positivity)
  calc (2:ℝ)^150 < 2.7^147 := by norm_num
    _ ≤ exp 1^147 := by gcongr; linarith [exp_one_gt_d9]
    _ = exp ((147:ℕ)*1) := (exp_natCast_mul _ _).symm
    _ = _ := by norm_num

theorem tiny_nearest {x : ℝ} (h : |x| ≤ 1/2^28) : Nearest (G x) 0x3ebc5ab2#32 := by
  obtain ⟨a, b⟩ := tiny_ok
  rw [insideF_eq] at a b
  have z : (1:ℝ)/2^28 = ((2^72 : ℕ) : ℝ)/2^100 := by norm_num
  have n1 := inside_nearest (y := 0x3ebc5ab2#32) a (rate_near true z (by norm_num)) (er_pos _ _).le (by
    unfold er; rw [Bool.cond_true, one_mul]
    exact (exp_up (d := 1/2^28) (a := 1/2^28) (by rw [abs_of_pos (by positivity)]) (by norm_num)).1.trans (by norm_num))
  have n2 := inside_nearest (y := 0x3ebc5ab2#32) b (rate_near false z (by norm_num)) (er_pos _ _).le (by
    unfold er; rw [Bool.cond_false, neg_one_mul]
    exact (exp_le_one_iff.mpr (by norm_num)).trans (by norm_num))
  unfold er at n1 n2
  rw [Bool.cond_true, one_mul] at n1
  rw [Bool.cond_false, neg_one_mul] at n2
  have h := abs_le.mp h
  have l : exp (-exp (1/2^28)) ≤ G x := exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (by linarith [h.1])))
  have r : G x ≤ exp (-exp (-(1/2^28))) := exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (by linarith [h.2])))
  refine ⟨n1.1, fun i hi => ?_⟩
  constructor
  · intro k
    rcases (n1.2 i hi).mp k with c | ⟨c, d⟩
    · exact .inl (c.trans_le l)
    · rcases l.lt_or_eq with e | e
      · exact .inl (by rw [c]; exact e)
      · exact .inr ⟨by rw [c]; exact e, d⟩
  · intro k
    apply (n2.2 i hi).mpr
    rcases k with c | ⟨c, d⟩
    · exact .inl (c.trans_le r)
    · rcases r.lt_or_eq with e | e
      · exact .inl (by rw [c]; exact e)
      · exact .inr ⟨by rw [c]; exact e, d⟩

/-- Every input between the ends that is not in the table. -/
theorem main_nearest {x : W} (fx : finite x) (new : x ∉ hardWords) (lo : 0x31800000 ≤ x.toNat % 2^31)
    (pos : x.toNat < 2^31 → x.toNat < 0x41a00000) (negs : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40a00000) :
    Nearest (G (real x)) (next x) := by
  by_cases t : 2^31 ≤ x.toNat ∧ 129*2^23 + (edge - 2^23) ≤ x.toNat % 2^31
  · exact tail_nearest fx t.1 t.2 (negs t.1)
  have code : codeOf (decide (2^31 ≤ x.toNat)) (x.toNat%2^31/2^23) (2^23 + x.toNat%2^23) = x.toNat := by
    have := x.isLt
    unfold codeOf
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true]; omega
    · rw [decide_eq_false s, Bool.cond_false]; omega
  obtain ⟨u, -, hs, hb, l1, l2, ok, clear, k⟩ := run_of (s := decide (2^31 ≤ x.toNat)) (b := x.toNat%2^31/2^23)
    (m := 2^23 + x.toNat%2^23) (by omega) (by
      by_cases s : 2^31 ≤ x.toNat
      · have := negs s; rw [decide_eq_true s, Bool.cond_true]; omega
      · have := pos (by omega); rw [decide_eq_false s, Bool.cond_false]; omega) (by omega) (by
      unfold last
      by_cases s : 2^31 ≤ x.toNat
      · have := negs s
        rw [decide_eq_true s, Bool.cond_true]
        by_cases b : x.toNat%2^31/2^23 = 129
        · rw [Nat.beq_eq.mpr b, Bool.cond_true]; unfold edge at *; omega
        · rw [show Nat.beq (x.toNat%2^31/2^23) 129 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact b, Bool.cond_false]
          omega
      · have := pos (by omega)
        rw [decide_eq_false s, Bool.cond_false]
        by_cases b : x.toNat%2^31/2^23 = 131
        · rw [Nat.beq_eq.mpr b, Bool.cond_true]; omega
        · rw [show Nat.beq (x.toNat%2^31/2^23) 131 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact b, Bool.cond_false]
          omega)
  by_cases c : 2^23 + x.toNat%2^23 ∈ u.skip
  · have k := k.resolve_left (fun h => h c)
    rw [code] at k
    unfold AsIf.Gumbel.pointOk at k
    rw [Bool.or_eq_true] at k
    rcases k with k | k
    · have r := runOk_sound k
      rw [show BitVec.ofNat 32 x.toNat = x by simp] at r
      exact rate_nearest r (by omega) pos negs
    · exact absurd (known_hard k) new
  · exact run_nearest fx (by omega) ok hs hb l1 l2 clear c

theorem table_nearest {l : List W} (hl : l ∈ ASIF_HARD_GUMBEL_CDF) (pos : (at1 l 0#32).toNat < 2^31 → (at1 l 0#32).toNat < 0x41a00000)
    (negs : 2^31 ≤ (at1 l 0#32).toNat → (at1 l 0#32).toNat % 2^31 < 0x40a00000) :
    Nearest (G (real (at1 l 0#32))) (at1 l 1#32) := by
  have ok := List.all_eq_true.mp table_ok l hl
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨ins, lo⟩, -⟩ := ok
  rw [insideF_eq] at ins
  exact rate_nearest ins (by omega) pos negs

end AsIfReal.Gumbel

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- **Every finite input.** The result is the correctly rounded `exp(-exp(-x))`. -/
theorem gumbel_cdff_correct {x : BitVec 32} (fx : finite x) :
    Nearest (exp (-exp (-real x))) (as_if_gumbel_cdff_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  change Nearest (Gumbel.G (real x)) _
  have below {j : ℕ} (h : j ≤ x.toNat % 2^31) := (Hypot1.abs_between h le_rfl).1
  have sgn := val_code x
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x31800000 with s | s
  · rw [AsIf.Gumbel.eq_tiny s]
    refine Gumbel.tiny_nearest ?_
    refine (Hypot1.abs_between (x := x) (i := 0) (j := 0x31800000) (by omega) s.le).2.trans ?_
    rw [show value F.n 0x31800000 = 2^121 by decide +kernel]; norm_num
  by_cases p : x.toNat < 2^31 ∧ 0x41a00000 ≤ x.toNat
  · rw [AsIf.Gumbel.eq_large p.1 p.2 (by omega)]
    refine Gumbel.large_nearest ?_
    have b := below (j := 0x41a00000) (by omega)
    rw [show value F.n 0x41a00000 = 20*2^149 by decide +kernel] at b
    have r0 : 0 ≤ real x := by
      unfold real
      have : (0:ℝ) ≤ ((val x : ℤ) : ℝ) := by exact_mod_cast sgn.2.1 p.1
      positivity
    rw [abs_of_nonneg r0] at b
    refine le_trans (le_of_eq ?_) b
    push_cast; field_simp; norm_num
  by_cases q : 2^31 ≤ x.toNat ∧ 0x40a00000 ≤ x.toNat % 2^31
  · rw [AsIf.Gumbel.eq_small q.1 q.2 f]
    refine Gumbel.small_nearest ?_
    have b := below (j := 0x40a00000) q.2
    rw [show value F.n 0x40a00000 = 5*2^149 by decide +kernel] at b
    have r0 : real x ≤ 0 := by
      unfold real
      have : ((val x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sgn.2.2 q.1
      exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    rw [abs_of_nonpos r0] at b
    have : (5:ℝ) ≤ -real x := by
      refine le_trans (le_of_eq ?_) b
      push_cast; field_simp; norm_num
    linarith
  have pos : x.toNat < 2^31 → x.toNat < 0x41a00000 := by omega
  have negs : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40a00000 := by omega
  rcases AsIf.Gumbel.eq_next s f pos negs with ⟨l, hl, rfl, h⟩ | ⟨new, h⟩
  · rw [h]; exact Gumbel.table_nearest hl pos negs
  · rw [h]; exact Gumbel.main_nearest fx new s pos negs

/-- **The other inputs.** The limits at the infinities are 1 and 0, and a NaN gives the default NaN. -/
theorem gumbel_cdff_special {x : BitVec 32} (h : 0x7f800000 ≤ x.toNat % 2^31) :
    as_if_gumbel_cdff_cr x = if x.toNat = 0x7f800000 then 0x3f800000#32 else
      if x.toNat = 0xff800000 then 0#32 else 0x7fc00000#32 := by
  have lt := x.isLt
  by_cases e : x.toNat % 2^31 = 0x7f800000
  · rw [AsIf.Gumbel.eq_infinity e, AsIf.Gumbel.neg_eq]
    rcases Nat.lt_or_ge x.toNat (2^31) with s | s
    · rw [ite_eq_left (by omega), decide_eq_false (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), decide_eq_true s]; rfl
  · have h : 0x7f800000 < x.toNat % 2^31 := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), AsIf.Gumbel.eq_nan h]
    have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    change EFT.Lane.add x x = _
    unfold EFT.Lane.add
    rw [nan]
    rfl

end AsIfReal
