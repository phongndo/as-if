import AsIfReal.DigammaTurn
import AsIfReal.E1Log
import AsIf.MathCore.SinpiReduce

/-! The error of the C code for negative inputs. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {r s : DF} {x w : W} {p c A B : ℝ}

theorem turn_top {t : ℝ} (h0 : 1/2^26 ≤ t) (h1 : t ≤ 1/2) : turn t ≤ 10^10 := by
  obtain ⟨p0, p1⟩ := pi_bounds
  have tp : 0 < t := lt_of_lt_of_le (by positivity) h0
  have a : 0 < π*t := by positivity
  have b : π*t ≤ 15708/10000 := by
    calc π*t ≤ 31416/10000*(1/2) := by gcongr
      _ = _ := by norm_num
  have s : 1/2^26 ≤ Real.sin (π*t) := by
    refine le_trans ?_ (sin_low a)
    have q : (π*t)^2 ≤ (15708/10000)^2 := by gcongr
    have m : 1/2 ≤ 1 - (π*t)^2/6 := by norm_num at *; linarith
    have k : 31415/10000*t ≤ π*t := by gcongr
    calc 1/2^26 ≤ (31415/10000*t)*(1/2) := by linarith
      _ ≤ _ := by gcongr
  have sp : 0 < Real.sin (π*t) := lt_of_lt_of_le (by positivity) s
  have q : Real.cos (π*t)/Real.sin (π*t) ≤ 2^26 := by
    rw [div_le_iff₀ sp]; have := Real.cos_le_one (π*t); norm_num at *; linarith
  unfold turn
  calc _ ≤ π*2^26 := by gcongr
    _ ≤ 31416/10000*(2^26:ℝ) := by gcongr
    _ ≤ _ := by norm_num

/-- The sum of two pairs, whether they cancel or not. -/
theorem sum_near (h1 : Is r p A) (h2 : Is s c B) (a0 : A ≤ |p|/2^20) (b0 : B ≤ |c|/2^20) (top : |p| + |c| ≤ 2^50) :
    finite (asif_df_add r s).hi ∧ finite (asif_df_add r s).lo ∧
      |dv (asif_df_add r s) - (p + c)| ≤ A + B + 31/10/2^48*(|p| + |c|) := by
  have p0 := abs_nonneg p
  have c0 := abs_nonneg c
  have tri := abs_add_le p c
  by_cases keep : |p| + |c| ≤ 2^9 * |p + c|
  · have i := h1.add (E := A + B + 101/100/2^48*(2 * |p + c| + (|p| + |c|))) h2 a0 b0 keep (top.trans (by norm_num)) le_rfl
    refine ⟨i.1.hi, i.1.lo, i.2.trans ?_⟩
    norm_num [-abs_nonneg] at *; linarith
  · have keep := not_le.mp keep
    have H1 := h1.high a0
    have H2 := h2.high b0
    have T1 := abs_near H1
    have T2 := abs_near H2
    have S1 := h1.1.small
    have S2 := h2.1.small
    obtain ⟨f1, f2, e, -⟩ := AsIfReal.E1.add_any (L := (1 + 1/2^18)/2^24*(|p| + |c|)) h1.1.hi h1.1.lo h2.1.hi h2.1.lo
      (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
    refine ⟨f1, f2, ?_⟩
    have H : |real r.hi + real s.hi| ≤ 1/2^8*(|p| + |c|) := by
      have a1 := abs_add_le (real r.hi - p) (real s.hi - c)
      have a2 := abs_add_le (real r.hi - p + (real s.hi - c)) (p + c)
      rw [show real r.hi - p + (real s.hi - c) + (p + c) = real r.hi + real s.hi by ring] at a2
      norm_num [-abs_nonneg] at *; linarith
    have b1 := abs_add_le (dv (asif_df_add r s) - (dv r + dv s)) (dv r - p + (dv s - c))
    have b2 := abs_add_le (dv r - p) (dv s - c)
    rw [show dv (asif_df_add r s) - (dv r + dv s) + (dv r - p + (dv s - c)) = dv (asif_df_add r s) - (p + c) by ring] at b1
    have b3 := h1.2
    have b4 := h2.2
    norm_num [-abs_nonneg] at *; linarith

theorem loss_top (h : 0 ≤ c) : 0 ≤ loss c ∧ loss c ≤ 214*c := by
  refine ⟨le_trans (by positivity) (loss_mid h), ?_⟩
  unfold loss; split
  · have := min_le_left (114*c) 11; linarith
  · linarith

theorem fin_fneg (f : finite x) : finite (fneg x) := finite_neg f

/-- What the code uses below 0. `a` is the distance from 0. -/
structure Rest (x : W) (a : ℝ) : Prop where
  fin : finite (fsub x (rintf x))
  low : 1/2^26 ≤ |real (fsub x (rintf x))|
  high : |real (fsub x (rintf x))| ≤ 1/2
  same : turn (real (fsub x (rintf x))) = -turn a

theorem turn_int (r : ℝ) (n : ℤ) : turn (r + n) = turn r := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · push_cast; rw [add_comm]; exact turn_add r m
  · have := turn_add (r + ((-m : ℤ) : ℝ)) m
    push_cast at this ⊢
    rw [show (m:ℝ) + (r + -m) = r by ring] at this
    exact this.symm

theorem rest_word (f : finite x) (a0 : 1/2^26 ≤ -real x) (a1 : -real x < 2^23) (ni : ∀ n : ℤ, -real x ≠ n) : Rest x (-real x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v1 : -val x < 2^172 := by
    have : -(val x : ℝ) < 2^172 := by
      unfold real at a1; rw [← neg_div, div_lt_iff₀ T] at a1; exact a1.trans_le (by norm_num)
    exact_mod_cast this
  have v0 : 2^123 ≤ -val x := by
    have : (2^123 : ℝ) ≤ -(val x : ℝ) := by
      unfold real at a0; rw [← neg_div, le_div_iff₀ T] at a0; exact le_trans (by norm_num) a0
    exact_mod_cast this
  obtain ⟨n, fn, en, -, b1, b2⟩ := AsIf.Sincos.rint_large f (by omega)
  have nz : val x - n*2^149 ≠ 0 := by
    intro z
    refine ni (-n) ?_
    have : val x = n*2^149 := by omega
    unfold real; rw [this, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc, div_self T.ne', mul_one, Int.cast_neg]
  have key : EFT.Fits F (val x - n*2^149) ∧ 2^123 ≤ (val x - n*2^149).natAbs := by
    by_cases c : 2^148 ≤ (val x).natAbs
    · obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain f (e := 125) (by omega) : 2^125 ∣ (val x).natAbs)
      have e : val x - n*2^149 = (k - n*2^24)*2^125 := by rw [hk]; push_cast; ring
      push_cast at hk
      refine ⟨fits_of (k - n*2^24).natAbs 125 (by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl) (by omega) (by norm_num), by omega⟩
    · obtain rfl : n = 0 := by omega
      rw [Int.zero_mul, Int.sub_zero]
      exact ⟨fits f, by omega⟩
  obtain ⟨fr, er⟩ := fsub_exact f fn (by rw [en]; exact key.1)
  rw [en] at er
  have rr : real (fsub x (rintf x)) = real x + ((-n : ℤ) : ℝ) := by unfold real; rw [er]; push_cast; field_simp; ring
  refine ⟨fr, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((le_nat (n := 2^123)).mpr (by rw [er]; exact key.2)); push_cast; norm_num
  · refine ((nat_le (n := 2^148)).mpr (by rw [er]; omega)).trans (le_of_eq ?_); push_cast; norm_num
  · rw [rr, turn_int, turn_neg, neg_neg]

theorem left_arg (f : finite x) (a0 : 0 < -real x) (a1 : -real x < 2^23) :
    Arg (1 + -real x) (asif_df_2sum 0x3f800000#32 (fneg x)) ∧ val (asif_df_2sum 0x3f800000#32 (fneg x)).hi < 2^48*2^149 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have r1 : real 0x3f800000#32 = 1 := by unfold real; rw [word_one.2]; push_cast; norm_num
  have P := two_pair word_one.1 (fin_fneg f) (by rw [r1, real_neg, abs_one, abs_of_pos a0]; norm_num at *; linarith)
  have v0 : 0 < val (fneg x) := by
    have : 0 < real (fneg x) := by rw [real_neg]; exact a0
    unfold real at this
    exact_mod_cast (div_pos_iff_of_pos_right T).mp this
  have v1 : val (fneg x) < 2^172 := by
    have : real (fneg x) < 2^23 := by rw [real_neg]; exact a1
    unfold real at this; rw [div_lt_iff₀ T] at this
    have : (val (fneg x) : ℝ) < 2^172 := this.trans_le (by norm_num)
    exact_mod_cast this
  obtain ⟨o, d⟩ := ok_of_pair P
  have l := low_nat o
  have s := P.sum
  rw [word_one.2] at s
  refine ⟨⟨o, ?_, fun g => ?_⟩, by omega⟩
  · rw [d, word_one.2, ← real_neg]; unfold real; rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, add_div, div_self T.ne']
  · have m1 : 2^(64+23) ≤ (val (fneg x)).natAbs := by omega
    have m2 : 2^(64+23) ≤ (val (asif_df_2sum 0x3f800000#32 (fneg x)).hi).natAbs := by omega
    obtain ⟨k1, h1⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain (fin_fneg f) m1 : 2^64 ∣ (val (fneg x)).natAbs)
    obtain ⟨k2, h2⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain o.hi m2 :
      2^64 ∣ (val (asif_df_2sum 0x3f800000#32 (fneg x)).hi).natAbs)
    push_cast at h1 h2
    exact ⟨2^85 + k1 - k2, by omega⟩

theorem digamma_size {a : ℝ} (a0 : 0 < a) (a1 : a < 2^23) : |digamma (1 + a)| ≤ 17 := by
  have m := digamma_mono (x := 1) (y := 1 + a) (by norm_num) (by linarith)
  have u := (digamma_bounds (x := 1 + a) (by linarith)).2
  have v := log_le_log (by linarith) (show 1 + a ≤ 2^24 by norm_num at *; linarith)
  rw [log_pow] at v
  have w := Real.log_two_lt_d9
  have := two_values.1
  push_cast at v
  rw [abs_le]; constructor <;> linarith

/-- **The error below 0.** -/
theorem left_near (f : finite x) (a0 : 1/2^26 ≤ -real x) (a1 : -real x < 2^23) (ni : ∀ n : ℤ, -real x ≠ n) :
    finite (AsIf.Digamma.left x).hi ∧ finite (AsIf.Digamma.left x).lo ∧
    |dv (AsIf.Digamma.left x) - digamma (real x)| ≤
      (loss |turn (-real x)| + 31/10 * |turn (-real x)| + 291/10 * |digamma (1 + -real x)|)/2^48 ∧
    (-real x ≤ 1/2^8 → |dv (AsIf.Digamma.left x) - digamma (real x)| ≤ (1291/10 * |turn (-real x)| + 291/10 * |digamma (1 + -real x)|)/2^48) := by
  have ap : 0 < -real x := lt_of_lt_of_le (by positivity) a0
  obtain ⟨arg, up⟩ := left_arg f ap a1
  have R := rest_word f a0 a1 ni
  have far : 1/2^27 ≤ |1 + -real x - root| := by
    have := far_add (fin_fneg f)
    rwa [real_neg] at this
  have i1 := ge1_near arg (by linarith) up far
  obtain ⟨i2, i3⟩ := turn_word R.fin R.low R.high
  have top : |turn (-real x)| ≤ 10^10 := by
    have h : |turn (real (fsub x (rintf x)))| ≤ 10^10 := by
      rw [show |turn (real (fsub x (rintf x)))| = |turn (|real (fsub x (rintf x))|)| by
        rcases abs_choice (real (fsub x (rintf x))) with e | e <;> rw [e]
        rw [turn_neg, abs_neg]]
      rw [abs_of_nonneg (turn_nonneg (lt_of_lt_of_le (by positivity) R.low) R.high)]
      exact turn_top R.low R.high
    rwa [R.same, abs_neg] at h
  have dz := digamma_size ap a1
  have st : digamma (real x) = digamma (1 + -real x) + turn (-real x) := by
    have := digamma_left ni; rwa [neg_neg] at this
  unfold AsIf.Digamma.left
  dsimp only
  rw [st]
  have small (h : -real x ≤ 1/2^8) : |real (fsub x (rintf x))| ≤ 1/2^8 := by
    have T : (0:ℝ) < 2^149 := by positivity
    obtain ⟨n, fn, en, -, b1, b2⟩ := AsIf.Sincos.rint_large f (by
      have : |real x| ≤ ((2^173 : ℕ) : ℝ)/2^149 := by rw [abs_of_neg (by linarith)]; push_cast; norm_num at *; linarith
      exact nat_le.mp this)
    have : (val x).natAbs ≤ 2^141 := nat_le.mp (by rw [abs_of_neg (by linarith)]; push_cast; norm_num at *; linarith)
    obtain rfl : n = 0 := by omega
    have : val (rintf x) = 0 := by rw [en]; rfl
    have e := (fsub_exact f fn (by rw [this, Int.sub_zero]; exact fits f)).2
    rw [this, Int.sub_zero] at e
    unfold real; rw [e]; change |real x| ≤ _; rw [abs_of_neg (by linarith)]; exact h
  rw [R.same] at i2 i3
  generalize asif_digamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x)) = U at *
  generalize AsIf.Digamma.cotOf (fsub x (rintf x)) = V at *
  generalize digamma (1 + -real x) = p at *
  generalize turn (-real x) = c at *
  rw [abs_neg] at i2 i3
  have c0 := abs_nonneg c
  obtain ⟨l0, l1⟩ := loss_top c0
  have i2 := i2.neg
  rw [neg_neg] at i2
  have k1 : 26/2^48 * |p| ≤ |p|/2^20 := by have := abs_nonneg p; norm_num [-abs_nonneg] at *; linarith
  obtain ⟨f1, f2, e⟩ := sum_near i1 i2 k1 (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  refine ⟨f1, f2, e.trans (le_of_eq (by ring)), fun h => ?_⟩
  have i4 := (i3 (small h)).2.neg
  rw [neg_neg] at i4
  obtain ⟨-, -, e⟩ := sum_near i1 i4 k1 (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  exact e.trans (le_of_eq (by ring))

end AsIfReal.Digamma
