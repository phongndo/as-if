import AsIfReal.Log2p1Main
import AsIfReal.Log2p1Small

/-!
**The C function `as_if_log2p1f_cr` rounds `log2 (1 + x)` correctly for every binary32 input `x > -1`.**

Below `2^-51` in size the result comes from `x/log 2` (`Log2p1Tiny`), up to 1/8 from a polynomial that the
kernel sweeps over every input (`Log2p1Small`), and beyond from `log2` of the exact pair `1 + x`, with walks
over the midpoints of the results (`Log2p1Main`). The table of hard cases is checked entry by entry.
-/

open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

namespace AsIfReal.Log2p1

/-- An entry of the table near 0 that lies between the midpoints next to the sweep polynomial. -/
theorem table_small {x y : W} (lo : 0x26000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3e000000)
    (h : AsIf.Log2p1.smallSide (AsIf.Log2p1.smallParts x).1 (AsIf.Log2p1.smallParts x).2.1
      (AsIf.Log2p1.smallParts x).2.2 y = true) :
    Rounds (logb 2 (1 + real x)) y := by
  have r := (Erff.code_real (a := x &&& 0x7fffffff#32) (g := 150 - x.toNat % 2^31/2^23)
    (m := 2^23 + x.toNat % 2^23) (by omega) (by omega) (by omega) (by omega) (by rw [mag_eq]; omega)).1
  rw [mag_value] at r
  simp only [AsIf.Log2p1.smallSide, AsIf.Log2p1.smallParts, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have g : 150 - x.toNat % 2^31/2^23 = (127 - x.toNat % 2^31/2^23) + 23 := by omega
  rw [g] at h2 r
  have sgn := sign_real (w := x) (by omega)
  refine side_rounds (by omega) (by omega) (by omega) ?_ h1 h2
  cases hs : decide (2^31 ≤ x.toNat)
  · have : x.toNat < 2^31 := by simpa using hs
    rw [Bool.cond_false, ← r, abs_of_pos (sgn.2 this)]
  · have : 2^31 ≤ x.toNat := by simpa using hs
    rw [Bool.cond_true, ← r, abs_of_neg (sgn.1 this), neg_neg]

end AsIfReal.Log2p1

namespace AsIfReal

/-- **`as_if_log2p1f_cr` is correctly rounded.** For every finite input `x > -1`, normal or subnormal, the result is
`x` itself when `x` is a zero of either sign, and otherwise the binary32 number nearest to the real number
`log (1 + x)/log 2`, ties to even, with its sign. -/
theorem log2p1f_correct {x : BitVec 32} (fx : finite x) (dom : -1 < real x) :
    (real x = 0 ∧ as_if_log2p1f_cr x = x) ∨ Rounds (log (1 + real x)/log 2) (as_if_log2p1f_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  obtain ⟨c1, c2, c3⟩ := val_code x
  by_cases z : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, AsIf.Log2p1.of_zero z⟩
    rw [z, show value AsIf.EFT.Lane.F.n 0 = 0 by decide +kernel] at c1
    have : val x = 0 := by omega
    unfold real
    rw [this, Int.cast_zero, zero_div]
  right
  change Rounds (logb 2 (1 + real x)) _
  have h2 : x.toNat < 0xbf800000 := by
    by_contra c
    have m1 : value AsIf.EFT.Lane.F.n 0x3f800000 ≤ value AsIf.EFT.Lane.F.n (x.toNat % 2^31) :=
      value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x3f800000 = 2^149 by decide +kernel] at m1
    have v := c3 (by omega)
    have a : val x ≤ -2^149 := by omega
    have a : (val x : ℝ) ≤ -2^149 := by exact_mod_cast a
    have : real x ≤ -1 := by unfold real; rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  by_cases hard : x ∈ AsIf.Log2p1.hardWords
  · have e := List.all_eq_true.mp AsIf.Log2p1.entries_ok x hard
    unfold AsIf.Log2p1.entryOk at e
    cases hm : AsIf.Log2p1.inMainB x
    · rw [hm, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq] at e
      exact Log2p1.table_small e.1.1 e.1.2 e.2
    · rw [hm, Bool.cond_true] at e
      exact AsIfReal.Log.rounds_of_side (AsIf.LogTools.side_of_check e)
        (Log2p1.target_near (AsIf.Log2p1.inMainB_iff.mp hm))
  · rw [AsIf.Log2p1.ordinary z f h2 hard]
    by_cases t : x.toNat % 2^31 < 0x26000000
    · rw [AsIf.Log2p1.outcome_tiny t]
      exact Log2p1.tiny_rounds (by omega) t
    by_cases s : x.toNat % 2^31 ≤ 0x3e000000
    · rw [AsIf.Log2p1.outcome_small (by omega) s]
      exact Log2p1.small_rounds (by omega) s hard
    · rw [AsIf.Log2p1.outcome_main (by omega)]
      exact Log2p1.main_rounds (by unfold AsIf.Log2p1.inMain; omega) hard

/-- The remaining inputs. `+inf` gives `+inf`, `-1` gives `-inf`, inputs below `-1` and `-inf` give the NaN
`0x7fc00000`, and a NaN gives a NaN. -/
theorem log2p1f_special :
    as_if_log2p1f_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_log2p1f_cr 0xbf800000#32 = 0xff800000#32 ∧
    (∀ x : BitVec 32, 0xbf800000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_log2p1f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 →
      0x7f800000 < (as_if_log2p1f_cr x).toNat % 2^31 := by
  refine ⟨AsIf.Log2p1.of_infinity, AsIf.Log2p1.of_minus_one, fun x h1 h2 => AsIf.Log2p1.of_below h1 (by omega),
    fun x h => ?_⟩
  rw [AsIf.Log2p1.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read AsIf.EFT.Lane.F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
