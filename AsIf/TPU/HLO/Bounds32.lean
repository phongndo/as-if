import AsIf.MathCore.AlgTools
import AsIf.MathCore.Compare
import AsIf.MathCore.LgammaMain
import AsIf.TPU.HLO.Clip

/-!
The loops in the gamma functions of `AsIf.MathCore`, whose number of steps is the integer part of
the argument. The text runs each a constant number of steps, and a lane that is done keeps its
state. The theorems say that this number is enough: for every input of `as_if_tgammaf_cr`, and for
every pair in `asif_lgamma_pos_df`, also for one with a NaN.
-/

namespace AsIf.TPU.HLO
open AsIf.MathCore Grid EFT EFT.Lane
open Alg (fadd_finite fadd_rn fsub_rn no_overflow_small)

clipped Steps.asif_tgamma_pos_df := asif_tgamma_pos_df [2, 41]
clipped Steps.asif_lgamma_pos_df := asif_lgamma_pos_df [8]
clipped tgammafSteps := as_if_tgammaf_cr [] with asif_tgamma_pos_df := Steps.asif_tgamma_pos_df

namespace GammaSteps

/-- `(int)floorf(a)` for a value from 0 and below `N+1`. -/
theorem floor_at {a : W} {N : Nat} (fa : finite a) (lo : 0 ≤ val a) (hi : val a < (N+1) * 2^149)
    (hN : N < 2^20) : ∃ n, n ≤ N ∧ toInt (floorf a) = BitVec.ofNat 32 n := by
  refine ⟨(val a / 2^149).toNat, by omega, ?_⟩
  rw [(Lgamma.floor_word fa (by omega)).2.2, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]

/-- A rounded number is not above a bound that is a binary32 number. -/
theorem rn_le {x s b : Int} (h : RN F x s) (fit : Fits F b) (le : x ≤ b) : s ≤ b := by
  have := h.best fit
  omega

/-- The value of a word whose sign bit is clear. -/
theorem val_plus {a : W} (h : a.toNat < 0x7f800000) : finite a ∧ val a = value F.n a.toNat := by
  refine ⟨?_, ?_⟩
  · show a.toNat % 2^31 < 0x7f800000
    omega
  · rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The value of a word whose sign bit is set. -/
theorem val_minus {a : W} (h : 2^31 ≤ a.toNat) (h' : a.toNat < 2^31 + 0x7f800000) :
    finite a ∧ val a = -(value F.n (a.toNat - 2^31) : Int) := by
  refine ⟨?_, ?_⟩
  · show a.toNat % 2^31 < 0x7f800000
    omega
  · rw [val_signed, ite_eq_left h, show a.toNat % 2^31 = a.toNat - 2^31 by omega]

theorem magnitude (x : W) : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31

theorem negative (x : W) : (x >>> 31 != 0) = decide (2^31 ≤ x.toNat) := by
  have : (x >>> 31).toNat = x.toNat / 2^31 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, this, decide_eq_true_eq]
  show ¬x.toNat / 2^31 = 0 ↔ _
  omega

theorem tgamma_counts : ∀ n < 44, steps 0#32 (-(BitVec.ofNat 32 n - 2#32)) ≤ 2 ∧
    stepsTo 1#32 (BitVec.ofNat 32 n - 2#32) ≤ 41 := by decide +kernel

theorem lgamma_counts : ∀ n < 9, stepsTo 1#32 (BitVec.ofNat 32 n) ≤ 8 := by decide +kernel

/-- Both loops of `asif_tgamma_pos_df`, for an integer part up to 43. -/
theorem tgamma_pos {y : DF} {n : Nat} (hn : n ≤ 43) (h : toInt (floorf y.hi) = BitVec.ofNat 32 n) :
    asif_tgamma_pos_df y = Steps.asif_tgamma_pos_df y := by
  obtain ⟨c1, c2⟩ := tgamma_counts n (by omega)
  unfold asif_tgamma_pos_df Steps.asif_tgamma_pos_df
  dsimp only
  rw [h, loop_steps c1 (by decide), loop_stepsTo c2 (by decide)]

theorem cond_both {α : Sort u} {c : Bool} {a a' b b' : α} (h : c = true → a = a')
    (h' : c = false → b = b') : cond c a b = cond c a' b' := by
  cases c with
  | true => exact h rfl
  | false => exact h' rfl

/-- `x` from 1/2 to 36. -/
theorem plus {x : W} (h : x.toNat < 0x42100000) :
    asif_tgamma_pos_df ⟨x, 0x00000000#32⟩ = Steps.asif_tgamma_pos_df ⟨x, 0x00000000#32⟩ := by
  obtain ⟨f, v⟩ := val_plus (a := x) (by omega)
  have top : value F.n x.toNat ≤ value F.n 0x42100000 := value_le.mpr (by omega)
  rw [show value F.n 0x42100000 = 36 * 2^149 by decide +kernel] at top
  obtain ⟨n, hn, e⟩ := floor_at (N := 43) f (by omega) (by omega) (by decide)
  exact tgamma_pos hn e

/-- `1-x` for `x` above -42. -/
theorem minus {x : W} (h : 2^31 ≤ x.toNat) (h' : x.toNat < 2^31 + 0x42280000) :
    asif_tgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x)) =
      Steps.asif_tgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x)) := by
  obtain ⟨f, v⟩ := val_minus h (by omega)
  have top : value F.n (x.toNat - 2^31) ≤ value F.n 0x42280000 := value_le.mpr (by omega)
  rw [show value F.n 0x42280000 = 42 * 2^149 by decide +kernel] at top
  have one : finite 0x3f800000#32 ∧ val 0x3f800000#32 = 2^149 :=
    ⟨by unfold finite; decide +kernel, by decide +kernel⟩
  have g : finite (fneg x) := finite_neg f
  have w : val (fneg x) = -val x := neg_val x
  have fin := fadd_finite one.1 g (by omega)
  have r := fadd_rn one.1 g fin
  have low := r.pos (by omega)
  have high := rn_le r (b := 43 * 2^149) (fits_of 43 149 (by decide) (by decide) (by decide))
    (by omega)
  obtain ⟨n, hn, e⟩ := floor_at (N := 43) fin low (by omega) (by decide)
  exact tgamma_pos hn e

/-- The table in front of a function. -/
theorem passes {c : Bool} {t : Option W} {a b : W} (h : a = b) :
    cond c (match t with | some r => r | none => a) a =
      cond c (match t with | some r => r | none => b) b := by rw [h]

theorem fsub_nan {a : W} (b : W) (h : 0x7f800000 < a.toNat % 2^31) : fsub a b = 0x7fc00000#32 := by
  have : Fused.read F a.toNat = .nan := ite_eq_left h
  unfold fsub sub add
  rw [this]
  rfl

theorem greater {a b : W} (ha : finite a) (hb : finite b) (h : fle a b = false) : val b < val a :=
  Int.not_le.mp fun le => by
    rw [(fle_iff ha hb).mpr le] at h
    cases h

/-- What the test `x <= -42` says about the word of a number below zero. -/
theorem above {x : W} (h : 2^31 ≤ x.toNat)
    (h1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false)
    (h8 : fle x (fneg 0x42280000#32) = false) : x.toNat < 2^31 + 0x42280000 := by
  rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, magnitude] at h1
  have h1 : ¬0x7f800000 ≤ x.toNat % 2^31 := h1
  have := x.isLt
  obtain ⟨f, v⟩ := val_minus h (by omega)
  have g : finite (fneg 0x42280000#32) := by unfold finite; decide +kernel
  have w : val (fneg 0x42280000#32) = -(value F.n 0x42280000 : Int) := by decide +kernel
  have := greater f g h8
  rw [v, w] at this
  have := mt (value_le (i := 0x42280000) (j := x.toNat - 2^31)).mpr (by omega)
  omega

/-- The integer part in the last branch of `asif_lgamma_pos_df`. -/
theorem part {a : W} (h1 : fle 0x41200000#32 a = false) (h2 : flt a 0x3f000000#32 = false)
    (h4 : fle a 0x40200000#32 = false) :
    ∃ n, n ≤ 8 ∧ toInt (floorf (fsub a 0x3fc00000#32)) = BitVec.ofNat 32 n := by
  rcases Nat.lt_trichotomy (a.toNat % 2^31) 0x7f800000 with f | inf | nan
  · have f : finite a := f
    have ten : finite 0x41200000#32 ∧ val 0x41200000#32 = 20 * 2^148 :=
      ⟨by unfold finite; decide +kernel, by decide +kernel⟩
    have low : finite 0x40200000#32 ∧ val 0x40200000#32 = 5 * 2^148 :=
      ⟨by unfold finite; decide +kernel, by decide +kernel⟩
    have mid : finite 0x3fc00000#32 ∧ val 0x3fc00000#32 = 3 * 2^148 :=
      ⟨by unfold finite; decide +kernel, by decide +kernel⟩
    have b1 := greater ten.1 f h1
    have b4 := greater f low.1 h4
    rw [ten.2] at b1
    rw [low.2] at b4
    have fin : finite (fsub a 0x3fc00000#32) :=
      (sub_result f mid.1).iff.mpr (no_overflow_small (by omega))
    have r := fsub_rn f mid.1 fin
    have least := r.pos (by omega)
    have most := rn_le r (b := 17 * 2^148) (fits_of 17 148 (by decide) (by decide) (by decide))
      (by omega)
    exact floor_at (N := 8) fin least (by omega) (by decide)
  · have := a.isLt
    rcases (show a.toNat = 0x7f800000 ∨ a.toNat = 0xff800000 by omega) with e | e
    · rw [show a = 0x7f800000#32 from BitVec.eq_of_toNat_eq e] at h1
      exact absurd h1 (by decide +kernel)
    · rw [show a = 0xff800000#32 from BitVec.eq_of_toNat_eq e] at h2
      exact absurd h2 (by decide +kernel)
  · rw [fsub_nan _ nan]
    exact ⟨0, by decide, by decide +kernel⟩

end GammaSteps

open GammaSteps

theorem tgammaf_steps (x : W) : as_if_tgammaf_cr x = tgammafSteps x := by
  refine cond_else fun h1 => cond_else fun h2 => cond_both (fun hs => cond_else fun h3 => ?_)
    fun hs => cond_else fun h4 => cond_else fun h5 =>
      cond_both (fun h6 => cond_else fun h7 => cond_else fun h8 => ?_) fun h6 => ?_
  all_goals
    refine passes (cond_else fun k1 => cond_else fun k2 => ?_)
    have sign := hs
    rw [negative] at sign
  · have small : x.toNat < 0x42100000 := by
      rw [Bool.or_eq_false_iff, BitVec.ule_eq_decide, decide_eq_false_iff_not] at h3
      have : ¬0x420c2910 ≤ x.toNat := h3.1
      omega
    dsimp only
    rw [plus small, hs, Bool.cond_true, Bool.cond_true]
  · have neg : 2^31 ≤ x.toNat := by simpa using sign
    dsimp only
    rw [minus neg (above neg h1 h8), hs, Bool.cond_false, Bool.cond_false]
  · have neg : 2^31 ≤ x.toNat := by simpa using sign
    rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, magnitude] at h6
    have : ¬0x3f800000 ≤ x.toNat % 2^31 := h6
    have := x.isLt
    dsimp only
    rw [minus neg (by omega), hs, Bool.cond_false, Bool.cond_false]

/-- In the last branch `y.hi` is a number from 5/2 to 10 or a NaN. For a NaN the C code would
convert a NaN to `int`; here that is 0, and the loop does no step. -/
theorem lgamma_pos_df_steps (y : DF) : asif_lgamma_pos_df y = Steps.asif_lgamma_pos_df y := by
  refine cond_else fun h1 => cond_else fun h2 => cond_else fun h3 => cond_else fun h4 => ?_
  obtain ⟨n, hn, e⟩ := part h1 h2 h4
  dsimp only
  rw [e, loop_stepsTo (lgamma_counts n (by omega)) (by decide)]

end AsIf.TPU.HLO
