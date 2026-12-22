import AsIfReal.LogTools
import AsIfReal.Pi
import AsIf.MathCore.LogNormPdfMain

/-!
**The C function `as_if_log_norm_pdf_f_cr` rounds `log (e^(-x^2/2)/√(2π))` correctly for every binary32 input.**
-/

namespace AsIfReal.LogNormPdf
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.LogNormPdf Real
open AsIf.Atan (mag mag_toNat)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The constant -/

/-- `64*π/202 - 1` with the rational approximation of `π`. -/
def zq : ℚ := 64*piQ/202 - 1

/-- The series of `log (1+z)` at `zq`. -/
def seriesQ : ℚ := zq - zq^2/2 + zq^3/3 - zq^4/4 + zq^5/5 - zq^6/6 + zq^7/7 - zq^8/8 + zq^9/9 - zq^10/10 + zq^11/11

/-- `log π` in units of `2^-100`. -/
def logPi : ℤ := 1451117526896184657115818149554

theorem zq_small : -(77/2^13) ≤ zq ∧ zq ≤ 77/2^13 := by decide +kernel

theorem logPi_sum : ((logPi - 1 : ℤ) : ℚ)/2^100 ≤ ((2*Log.ln2 - 300318783083798174264984092294 : ℤ) : ℚ)/2^100 + seriesQ ∧
    ((2*Log.ln2 - 300318783083798174264984092294 : ℤ) : ℚ)/2^100 + seriesQ ≤ ((logPi + 1 : ℤ) : ℚ)/2^100 := by
  decide +kernel

theorem log_pi_near : |log π - (logPi : ℝ)/2^100| ≤ 1/2^80*(61/100) := by
  have t := Log.table_near (j := 17) (by norm_num)
  rw [show AsIf.Log2.reciprocals.getD 17 0 = 202 by decide,
    show Log.lnTable.getD 17 0 = 300318783083798174264984092294 by decide] at t
  have zb : |(zq:ℝ)| ≤ 77/2^13 := by
    have a := (Rat.cast_le (K := ℝ)).mpr zq_small.1
    have b := (Rat.cast_le (K := ℝ)).mpr zq_small.2
    push_cast at a b
    exact abs_le.mpr ⟨a, b⟩
  have s := Log.log_series zb
  have e : (zq:ℝ) - zq^2/2 + zq^3/3 - zq^4/4 + zq^5/5 - zq^6/6 + zq^7/7 - zq^8/8 + zq^9/9 - zq^10/10 + zq^11/11 =
      ((seriesQ : ℚ) : ℝ) := by unfold seriesQ; push_cast; rfl
  rw [e] at s
  have p : |log (64*π/202) - log (1 + zq)| ≤ 1/2^99 := by
    have pi3 := Real.pi_gt_three
    have z1 := (abs_le.mp zb).1
    refine (Log.log_close (B := 1/2) (d := 1/2^100) (by norm_num) (by linarith) (by norm_num at z1 ⊢; linarith) ?_).trans
      (by norm_num)
    have q := abs_le.mp pi_near
    have ez : 1 + (zq:ℝ) = 64*piQ/202 := by unfold zq; push_cast; ring
    rw [ez, abs_le]
    constructor <;> linarith [q.1, q.2]
  have split : log π = 2*log 2 + log ((202:ℕ)/256) + log (64*π/202) := by
    have h : π = 2*2*(((202:ℕ):ℝ)/256)*(64*π/202) := by push_cast; ring
    have c := Real.pi_pos
    conv_lhs => rw [h]
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul (by norm_num) (by norm_num)]
    ring
  have q1 := (Rat.cast_le (K := ℝ)).mpr logPi_sum.1
  have q2 := (Rat.cast_le (K := ℝ)).mpr logPi_sum.2
  push_cast at q1 q2 t
  have l := abs_le.mp Log.ln2_near
  have t := abs_le.mp t
  have s := abs_le.mp s
  have p := abs_le.mp p
  rw [split, abs_le]
  push_cast
  generalize log (202/256) = a at *
  generalize log (64*π/202) = b at *
  generalize log (1 + (zq:ℝ)) = c at *
  generalize log 2 = d at *
  generalize ((seriesQ : ℚ) : ℝ) = f at *
  generalize (logPi : ℝ) = P at *
  generalize (Log.ln2 : ℝ) = L at *
  norm_num at q1 q2 t l s p ⊢
  constructor <;> linarith [t.1, t.2, l.1, l.2, s.1, s.2, p.1, p.2]

/-- The constant term, `log (√(2π))`. -/
noncomputable def K : ℝ := log √(2*π)

theorem K_near : |K*2^149 - (KI : ℕ)| ≤ 2^69 := by
  have e : K = (log 2 + log π)/2 := by
    unfold K
    rw [log_sqrt (by positivity), log_mul (by norm_num) Real.pi_ne_zero]
  have l := abs_le.mp Log.ln2_near
  have p := abs_le.mp log_pi_near
  have n : ((Log.ln2 : ℝ) + logPi)*2^48 = (KI : ℕ) + 2670559049943535 := by
    have : (Log.ln2 + logPi)*2^48 = ((KI : ℕ) : ℤ) + 2670559049943535 := by decide +kernel
    exact_mod_cast this
  rw [e, abs_le]
  generalize log 2 = a at *
  generalize log π = b at *
  generalize ((KI : ℕ) : ℝ) = k at *
  generalize (Log.ln2 : ℝ) = L at *
  generalize (logPi : ℝ) = P at *
  norm_num at l p n ⊢
  constructor <;> linarith [l.1, l.2, p.1, p.2]

/-! ### Rounding -/

/-- The rounded number and the exact result lie between the same midpoints. -/
theorem nearest_placed {y : W} {T S A H : ℕ} (h : Placed y T S A H) {v : ℝ} (near : |v*2^149 - T| ≤ 2^69) :
    Nearest v y := by
  have r := round_correct F (show 0 < 1 by decide) S
  rw [F_inf, ← h.code] at r
  refine ⟨r.1, fun i hi => ?_⟩
  have c : cut i*2^150 = mid i := by unfold cut; field_simp
  have near := abs_le.mp near
  have t1 : (A:ℝ) + 2^69 < T := by exact_mod_cast h.t1
  have t2 : (T:ℝ) + 2^69 < A + H := by exact_mod_cast h.t2
  have s1 := h.s1
  have s2 := h.s2
  have a := r.2 i hi
  unfold Above at a
  rw [← Nat.mul_add, show value F.n i + value F.n (i+1) = mid i from rfl, Nat.one_mul] at a
  rcases h.clear i with l | l
  · have l' : (mid i : ℝ) ≤ 2*A := by exact_mod_cast l
    refine iff_of_true (a.mpr (.inl (by omega))) (.inl ?_)
    refine lt_of_mul_lt_mul_right (a := (2:ℝ)^150) ?_ (by positivity)
    rw [c, show (2:ℝ)^150 = 2^149*2 by norm_num, ← mul_assoc]; linarith [near.1]
  · have l' : 2*((A:ℝ) + H) ≤ mid i := by exact_mod_cast l
    have lt : v < cut i := by
      refine lt_of_mul_lt_mul_right (a := (2:ℝ)^150) ?_ (by positivity)
      rw [c, show (2:ℝ)^150 = 2^149*2 by norm_num, ← mul_assoc]; linarith [near.2]
    refine iff_of_false (mt a.mp (by omega)) ?_
    rintro (n | n)
    · linarith
    · linarith [n.1]

/-- `Nearest` from the two midpoints around a word. -/
theorem nearest_of_cuts {v : ℝ} {y : W} (pos : 0 < y.toNat) (top : y.toNat ≤ 0x7f800000)
    (lo : cut (y.toNat-1) < v) (hi : v < cut y.toNat) : Nearest v y := by
  have mono {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
    have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
    unfold cut; gcongr
  refine ⟨top, fun i _ => ?_⟩
  constructor
  · intro lt; exact .inl ((mono (by omega)).trans_lt lo)
  · rintro (n | n) <;> by_contra c
    · linarith [mono (show y.toNat ≤ i by omega)]
    · linarith [mono (show y.toNat ≤ i by omega), n.1]

variable {x : W}

/-- The square of the input, from the word without its sign. -/
theorem square_real (x : W) : real x^2 = ((value F.n (x.toNat % 2^31) : ℕ) : ℝ)^2/2^298 := by
  have c := (val_code x).1
  have : (val x)^2 = ((value F.n (x.toNat % 2^31) : ℕ) : ℤ)^2 := by rw [← c, Int.natAbs_sq]
  have : ((val x : ℤ) : ℝ)^2 = ((value F.n (x.toNat % 2^31) : ℕ) : ℝ)^2 := by exact_mod_cast this
  unfold real
  rw [div_pow, this]; norm_num

theorem half_real (lo : 100*2^23 ≤ x.toNat % 2^31) :
    real x^2/2*2^149 = (half (x.toNat % 2^31/2^23) (2^23 + x.toNat % 2^31 % 2^23) : ℕ) := by
  rw [square_real, value_fields (by omega)]
  generalize 2^23 + x.toNat % 2^31 % 2^23 = m
  obtain ⟨k, hk⟩ : ∃ k, x.toNat % 2^31/2^23 = k + 76 := ⟨x.toNat % 2^31/2^23 - 76, by omega⟩
  unfold half
  rw [hk, show 2*(k+76) - 152 = k + k by omega, show k + 76 - 1 = k + 75 by omega]
  push_cast
  rw [pow_add 2 k 75, pow_add 2 k k]
  ring_nf

theorem xor_top {n : ℕ} (h : n < 2^31) : n ^^^ 2^31 = 2^31 + n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i 31 with c | rfl | c
  · rw [Nat.testBit_two_pow_add_gt c, decide_eq_false (by omega), Bool.xor_false]
  · rw [Nat.testBit_two_pow_add_eq, decide_eq_true rfl, Bool.xor_true]
  · have a : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) c
    rw [Nat.testBit_lt_two_pow (x := n) (by omega), Nat.testBit_lt_two_pow (x := 2^31+n) (by omega),
      decide_eq_false (by omega)]; rfl

/-- The result in terms of the word `w` for the absolute value. -/
theorem negative {v : ℝ} (v0 : 0 < v) {w : W} (h : Nearest v w) : Rounds (-v) (fneg w) := by
  have lt : w.toNat < 2^31 := lt_of_le_of_lt h.1 (by norm_num)
  refine .inr ⟨by linarith, (neg_zero_iff w).mpr (by rw [F_sign]; omega), ?_⟩
  rw [neg_neg]
  have : fneg w &&& 0x7fffffff#32 = w := by
    apply BitVec.eq_of_toNat_eq
    rw [mag_eq]
    have : (fneg w).toNat = 2^31 + w.toNat := by
      change (w ^^^ 0x80000000#32).toNat = _
      rw [BitVec.toNat_xor, show (0x80000000#32 : W).toNat = 2^31 by rfl, xor_top lt]
    omega
  rw [this]; exact h

theorem K_pos : 0 < K := by
  have k := (abs_le.mp K_near).1
  have : (2:ℝ)^70 ≤ (KI : ℕ) := by exact_mod_cast (show 2^70 ≤ KI by decide +kernel)
  by_contra n
  have : K*2^149 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (by positivity)
  norm_num at k this ⊢; linarith

theorem sum_near (lo : 100*2^23 ≤ x.toNat % 2^31) :
    |(real x^2/2 + K)*2^149 - ((half (x.toNat % 2^31/2^23) (2^23 + x.toNat % 2^31 % 2^23) + KI : ℕ) : ℝ)| ≤ 2^69 := by
  rw [add_mul, half_real lo, Nat.cast_add, add_sub_add_left_eq_sub]
  exact K_near

/-- Ordinary inputs. -/
theorem main_rounds (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x5fb60000) :
    Rounds (-(real x^2/2 + K)) (as_if_log_norm_pdf_f_cr x) := by
  rw [eq_outcome lo hi]
  obtain ⟨S, A, H, h⟩ := outcome_placed (a := mag x) (by rwa [mag_toNat]) (by rwa [mag_toNat])
  rw [mag_toNat] at h
  exact negative (by linarith [K_pos, sq_nonneg (real x)]) (nearest_placed h (sum_near (by omega)))

/-- Below `2^-13` the square is too small. -/
theorem tiny_rounds (h : x.toNat % 2^31 < 0x39000000) : Rounds (-(real x^2/2 + K)) (as_if_log_norm_pdf_f_cr x) := by
  rw [eq_tiny h, show (0xbf6b3f8e#32 : W) = fneg 0x3f6b3f8e#32 by decide +kernel]
  refine negative (by linarith [K_pos, sq_nonneg (real x)]) ?_
  have s : 0 ≤ real x^2/2*2^149 ∧ real x^2/2*2^149 ≤ 2^122 := by
    refine ⟨by positivity, ?_⟩
    have v : value F.n (x.toNat % 2^31) ≤ 2^136 := by
      have := value_le.mpr h.le
      rwa [show value F.n 0x39000000 = 2^136 by decide +kernel] at this
    have v : ((value F.n (x.toNat % 2^31) : ℕ) : ℝ) ≤ 2^136 := by exact_mod_cast v
    have v := pow_le_pow_left₀ (Nat.cast_nonneg _) v 2
    rw [square_real]
    norm_num at v ⊢; linarith
  have k := abs_le.mp K_near
  have g : (15417230*2-1)*2^125 + 2^71 < 2*KI ∧ 2*KI + 2^71 + 2^123 < (15417230*2+1)*2^125 := by decide +kernel
  have g1 : ((15417230*2-1)*2^125 + 2^71 : ℝ) < 2*(KI : ℕ) := by
    have : (((15417230*2-1)*2^125 + 2^71 : ℕ) : ℝ) < ((2*KI : ℕ) : ℝ) := by exact_mod_cast g.1
    norm_num at this ⊢; linarith
  have g2 : (2*(KI : ℕ) + 2^71 + 2^123 : ℝ) < (15417230*2+1)*2^125 := by exact_mod_cast g.2
  have scale {t : ℝ} (n : ℕ) (e : t = (n:ℝ)/2^150) : t*2^149 = n/2 := by rw [e]; ring
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_ <;>
    refine lt_of_mul_lt_mul_right (a := (2:ℝ)^149) ?_ (by positivity)
  · rw [scale (t := cut _) _ rfl, show mid ((0x3f6b3f8e#32 : W).toNat - 1) = (15417230*2-1)*2^125 by decide +kernel, add_mul]
    norm_num at g1 k s ⊢; linarith [k.1, s.1]
  · rw [scale (t := cut _) _ rfl, show mid (0x3f6b3f8e#32 : W).toNat = (15417230*2+1)*2^125 by decide +kernel, add_mul]
    norm_num at g2 k s ⊢; linarith [k.2, s.2]

/-- From `1.42*2^64` the result overflows. -/
theorem huge_rounds (lo : 0x5fb60000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    Rounds (-(real x^2/2 + K)) (as_if_log_norm_pdf_f_cr x) := by
  rw [eq_huge lo hi, show (0xff800000#32 : W) = fneg 0x7f800000#32 by decide +kernel]
  refine negative (by linarith [K_pos, sq_nonneg (real x)]) ⟨le_rfl, fun i hi => iff_of_true hi (.inl ?_)⟩
  have big : (2:ℝ)^128 ≤ real x^2/2 := by
    have v := value_le.mpr lo
    rw [show value F.n 0x5fb60000 = 182*2^206 by decide +kernel] at v
    have v : ((182*2^206 : ℕ) : ℝ) ≤ (value F.n (x.toNat % 2^31) : ℕ) := by exact_mod_cast v
    have v := pow_le_pow_left₀ (Nat.cast_nonneg _) v 2
    rw [square_real]
    norm_num at v ⊢; linarith
  have c : cut i ≤ 2^128 := by
    unfold cut
    have m := mid_mono (show i ≤ 0x7f7fffff by omega)
    rw [show mid 0x7f7fffff = (2^25-1)*2^253 by decide +kernel] at m
    have m : (mid i : ℝ) ≤ (((2^25-1)*2^253 : ℕ) : ℝ) := by exact_mod_cast m
    rw [div_le_iff₀ (by positivity)]
    norm_num at m ⊢; linarith
  linarith [K_pos]

end AsIfReal.LogNormPdf

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

/-- **`as_if_log_norm_pdf_f_cr` is correctly rounded** for every finite input: the logarithm of the density of the
normal distribution. The result is negative. -/
theorem log_norm_pdf_f_correct {x : BitVec 32} (fx : finite x) :
    Rounds (log (exp (-(real x^2/2))/√(2*π))) (as_if_log_norm_pdf_f_cr x) := by
  have e : log (exp (-(real x^2/2))/√(2*π)) = -(real x^2/2 + LogNormPdf.K) := by
    rw [log_div (exp_pos _).ne' (by positivity), log_exp]
    unfold LogNormPdf.K; ring
  rw [e]
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with a | a
  · exact LogNormPdf.tiny_rounds a
  · rcases Nat.lt_or_ge (x.toNat % 2^31) 0x5fb60000 with b | b
    · exact LogNormPdf.main_rounds a b
    · exact LogNormPdf.huge_rounds b fin

/-- **The other inputs.** The result for the infinities is minus infinity, and a NaN gives the default NaN. -/
theorem log_norm_pdf_f_special {x : BitVec 32} (h : 0x7f800000 ≤ x.toNat % 2^31) :
    as_if_log_norm_pdf_f_cr x = if x.toNat % 2^31 = 0x7f800000 then 0xff800000#32 else 0x7fc00000#32 := by
  split
  · rename_i e; exact AsIf.LogNormPdf.eq_infinity e
  · have h : 0x7f800000 < x.toNat % 2^31 := by omega
    rw [AsIf.LogNormPdf.eq_nan h]
    have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    change EFT.Lane.add x x = _
    unfold EFT.Lane.add
    rw [nan]
    rfl

end AsIfReal
