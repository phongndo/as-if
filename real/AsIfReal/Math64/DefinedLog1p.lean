import AsIf.Math64.DefinedHyperSide
import AsIf.Math64.DefinedLogDd
import AsIf.Math64.DefinedLogRound
import AsIf.Math64.Defined.Log1p
import AsIfReal.Math64.Log1p

/-!
C defines every operation that `log1p` of `kernels/math64` executes, for every argument. The only
fact about real numbers is that a number from `2^800` on has a positive word.
-/

namespace AsIf.Math64
open Defined Float64 AsIfReal.Math64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

namespace DefinedLog1p

theorem log1p_dd_defined {x : W64} (fx : finite x) : asif_m64_log1p_dd_defined x = true := by
  unfold asif_m64_log1p_dd_defined
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [cond_iff]
  refine ⟨fun h => ?_, fun _ => log_dd_defined _⟩
  obtain ⟨f8, e8⟩ := Log1p.c800
  have h := (dle_iff f8 fx).mp h
  rw [e8] at h
  obtain ⟨p0, p1⟩ := LogRound.positive fx (lt_of_lt_of_le (by positivity) h)
  obtain ⟨d, s⟩ := normalize_of_positive p0 p1
  rw [d, ln_defined s, Bool.true_and]

theorem log1p_guess_defined {x : W64} (fx : finite x) :
    asif_m64_log1p_guess_defined x = true := by
  unfold asif_m64_log1p_guess_defined
  rw [log1p_dd_defined fx, Bool.true_and]
  dsimp only
  generalize dlt _ 0x3fd0000000000000#64 = b
  cases b <;> exact dd_near_defined _ (by decide) (by decide)

/-- The exact step is defined for all words. -/
theorem log1p_near_defined (fuel : ℕ) (minus : W) (u c : W64) :
    asif_m64_log1p_near_defined fuel minus u c = true := by
  have e := exponent u
  have lt := u.isLt
  have s : (!(BitVec.ssubOverflow (BitVec.setWidth 32 (u >>> 52)) 0x43e#32)) = true := by
    rw [sub_iff, toInt_small (a := BitVec.setWidth 32 (u >>> 52)) (by omega), e,
      show (0x43e#32).toInt = 1086 from rfl]
    omega
  unfold asif_m64_log1p_near_defined
  simp only [mid_defined, s, hyper_above_defined, Bool.true_and]

end DefinedLog1p

/-- **`as_if_log1p_cr` executes no undefined operation**, for every word. -/
theorem as_if_log1p_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_log1p_cr_defined fuel x = true := by
  unfold as_if_log1p_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have fx : finite x := by
    unfold finite
    have := mt Log1p.range_test.mpr (by rw [h]; decide)
    change x.toNat % 2^63 < 0x7ff0000000000000
    omega
  simp only [DefinedLog1p.log1p_guess_defined fx, DefinedLog1p.log1p_near_defined, Bool.true_and,
    cond_iff, implies_true, and_self]

end AsIf.Math64
