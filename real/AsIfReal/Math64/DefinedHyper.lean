import AsIf.Math64.DefinedHyperSide
import AsIf.Math64.Defined.Cosh
import AsIf.Math64.Defined.Expm1
import AsIf.Math64.Defined.Sinh
import AsIf.Math64.Defined.Tanh
import AsIfReal.Math64.DefinedExp
import AsIfReal.Math64.HyperParts
import AsIfReal.Math64.Tanh

/-!
C defines every operation that `expm1`, `sinh`, `cosh` and `tanh` of `kernels/math64` execute, for
every argument, and every operation of `expm1_core.h` and `hyper_near.h` under their bounds. The
only fact about real numbers is that the multiple of `log 2 / 128` fits in an `int32_t`.
-/

namespace AsIfReal.Math64.DefinedHyper
open AsIf AsIf.Math64 AsIf.Math64.Defined AsIf.Float64
open AsIfReal.Math64.Defined HyperNear HyperParts

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

theorem exp_parts_defined (fx : finite x) (h : |real64 x| ≤ 2^14) :
    asif_m64_exp_parts_defined x = true := by
  obtain ⟨⟨fc, vc⟩, -⟩ := factors
  unfold asif_m64_exp_parts_defined
  simp only [fits_rint_mul fx fc h vc, exp_core_defined _ _ (exp_index _), Bool.true_and]

/-- The exponent is small for all words. -/
theorem exp_parts_k (x : W64) :
    -2^24 ≤ (asif_m64_exp_parts x).k.toInt ∧ (asif_m64_exp_parts x).k.toInt < 2^24 :=
  exp_shift _

theorem room (x : W64) : (!(BitVec.saddOverflow (asif_m64_exp_parts x).k 1023#32)) = true := by
  have k := exp_parts_k x
  have o : (1023#32).toInt = 1023 := rfl
  exact add_iff.mpr (by omega)

theorem exp_dd_defined (fx : finite x) (h : |real64 x| ≤ 2^14) :
    asif_m64_exp_dd_defined x = true := by
  unfold asif_m64_exp_dd_defined
  simp only [exp_parts_defined fx h, room, Bool.true_and]

theorem expm1_core_defined (fx : finite x) (h : |real64 x| ≤ 2^14) :
    asif_m64_expm1_core_defined x = true := by
  unfold asif_m64_expm1_core_defined
  rw [cond_iff]
  exact ⟨fun _ => rfl, fun _ => by simp only [exp_parts_defined fx h, room, Bool.true_and]⟩

theorem exp_far_defined (fx : finite x) (h : |real64 x| ≤ 2^14) {d : W} (d0 : 0 ≤ d.toInt)
    (d1 : d.toInt ≤ 1) : asif_m64_exp_far_defined x d = true := by
  have k := exp_parts_k x
  have r : -2^31 ≤ (asif_m64_exp_parts x).k.toInt - d.toInt ∧
      (asif_m64_exp_parts x).k.toInt - d.toInt < 2^31 := by omega
  have e := toInt_sub r
  unfold asif_m64_exp_far_defined
  simp only [exp_parts_defined fx h, sub_iff.mpr r, Bool.true_and]
  rw [cond_iff]
  exact ⟨fun _ => rfl, fun _ => dd_code_defined _ (by omega) (by omega) (by decide) (by decide)⟩

/-- The exact step is defined for all words. -/
theorem hyper_near_defined (fuel : ℕ) (kind : W) (u c : W64) :
    asif_m64_hyper_near_defined fuel kind u c = true := by
  have e := exponent u
  have lt := u.isLt
  have s : (!(BitVec.ssubOverflow 0x433#32 (BitVec.setWidth 32 (u >>> 52)))) = true := by
    rw [sub_iff, toInt_small (a := BitVec.setWidth 32 (u >>> 52)) (by omega), e,
      show (0x433#32).toInt = 1075 from rfl]
    omega
  unfold asif_m64_hyper_near_defined
  simp only [mid_defined, s, hyper_above_defined, Bool.true_and]

/-- What `sinh` and `cosh` compute with. -/
theorem below_top (h : BitVec.ult 0x408633ce8fb9f87d#64 (dabs x) = false) :
    finite (dabs x) ∧ |real64 (dabs x)| ≤ 2^14 := by
  have small := SineSign.dabs_small x
  have le : (dabs x).toNat ≤ (0x408633ce8fb9f87d#64).toNat :=
    Nat.le_of_not_lt fun c => by
      rw [BitVec.ult, decide_eq_true c] at h
      cases h
  have c : (0x408633ce8fb9f87d#64).toNat = 0x408633ce8fb9f87d := rfl
  have r := real_le (by decide) le
  rw [threshold.1] at r
  refine ⟨?_, ?_⟩
  · unfold finite
    change (dabs x).toNat % 2^63 < 0x7ff0000000000000
    omega
  · rw [abs_of_nonneg ((real64_code _).2.1 small)]
    exact r.trans (by norm_num)

/-- What `tanh` computes with. -/
theorem below_20 (h : dlt (dabs x) 0x4034000000000000#64 = true) :
    finite (dadd (dabs x) (dabs x)) ∧ |real64 (dadd (dabs x) (dabs x))| ≤ 2^14 := by
  have small := SineSign.dabs_small x
  obtain ⟨fc, ec⟩ := Tanh.c20
  have fa : finite (dabs x) := by
    rcases word_cases (dabs x) with f | e | e | n
    · exact f
    · rw [e] at h
      exact absurd (h.symm.trans (compare_inf fc).2.2.2.1) (by decide)
    · rw [e] at small
      exact absurd small (by decide)
    · exact absurd (h.symm.trans (compare_nan (.inl n)).1) (by decide)
  have lt := (dlt_iff fa fc).mp h
  have pos := (real64_code (dabs x)).2.1 small
  rw [ec] at lt
  obtain ⟨f, e⟩ := double fa (by rw [abs_of_nonneg pos]; linarith)
  refine ⟨f, ?_⟩
  rw [e, abs_of_nonneg (by linarith)]
  norm_num
  linarith

/-- What `expm1` computes with. -/
theorem between (h1 : dle (dneg 0x4043800000000000#64) x = true)
    (h2 : dle x 0x40862e42fefa39ef#64 = true) : finite x ∧ |real64 x| ≤ 2^14 := by
  have f1 : finite (dneg 0x4043800000000000#64) := by unfold finite; decide
  have c1 : real64 (dneg 0x4043800000000000#64) = -39 := by
    rw [real64_dneg, ExpCore.const (m := 39) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
    norm_num
  obtain ⟨-, ⟨f2, c2⟩, -⟩ := bounds
  have fx : finite x := by
    rcases word_cases x with f | rfl | rfl | n
    · exact f
    · exact absurd (h2.symm.trans (compare_inf f2).2.2.2.2.1) (by decide)
    · exact absurd (h1.symm.trans (compare_inf f1).2.2.2.2.2.2.2.2.2) (by decide)
    · exact absurd (h2.symm.trans (compare_nan (.inl n)).2.1) (by decide)
  have lo := (dle_iff f1 fx).mp h1
  have hi := (dle_iff fx f2).mp h2
  rw [c1] at lo
  exact ⟨fx, abs_le.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩⟩

end AsIfReal.Math64.DefinedHyper

namespace AsIf.Math64
open Defined Float64 AsIfReal.Math64 AsIfReal.Math64.Defined AsIfReal.Math64.DefinedHyper

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **`as_if_expm1_cr` executes no undefined operation**, for every word. -/
theorem as_if_expm1_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_expm1_cr_defined fuel x = true := by
  unfold as_if_expm1_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  rw [Bool.not_eq_false', Bool.and_eq_true] at h
  obtain ⟨fx, s⟩ := between h.1 h.2
  have g : asif_m64_expm1_guess_defined x = true := by
    unfold asif_m64_expm1_guess_defined
    rw [cond_iff]
    refine ⟨fun _ => exp_far_defined fx s (by decide) (by decide), fun _ => ?_⟩
    simp only [expm1_core_defined fx s, dd_near_defined _ (bits := 65#32) (by decide) (by decide),
      Bool.true_and]
  simp only [g, hyper_near_defined, Bool.true_and, cond_iff, implies_true, and_self]

/-- **`as_if_sinh_cr` executes no undefined operation**, for every word. -/
theorem as_if_sinh_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_sinh_cr_defined fuel x = true := by
  unfold as_if_sinh_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  obtain ⟨fa, s⟩ := below_top h
  unfold asif_m64_sinh_dd_defined
  change (cond _ (asif_m64_expm1_core_defined (dabs x) && _) (asif_m64_exp_far_defined (dabs x) _)
    && _) = true
  simp only [expm1_core_defined fa s, dd_near_defined _ (bits := 65#32) (by decide) (by decide),
    exp_far_defined fa s (d := 1#32) (by decide) (by decide), hyper_near_defined, Bool.true_and,
    cond_iff, Bool.and_eq_true, implies_true, and_self]

/-- **`as_if_cosh_cr` executes no undefined operation**, for every word. -/
theorem as_if_cosh_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_cosh_cr_defined fuel x = true := by
  unfold as_if_cosh_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  obtain ⟨fa, s⟩ := below_top h
  unfold asif_m64_cosh_dd_defined
  change (cond _ (asif_m64_exp_dd_defined (dabs x) && _) (asif_m64_exp_far_defined (dabs x) _)
    && _) = true
  simp only [exp_dd_defined fa s, dd_near_defined _ (bits := 69#32) (by decide) (by decide),
    exp_far_defined fa s (d := 1#32) (by decide) (by decide), hyper_near_defined, Bool.true_and,
    cond_iff, Bool.and_eq_true, implies_true, and_self]

/-- **`as_if_tanh_cr` executes no undefined operation**, for every word. -/
theorem as_if_tanh_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_tanh_cr_defined fuel x = true := by
  unfold as_if_tanh_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  rw [Bool.not_eq_false'] at h
  obtain ⟨fa, s⟩ := below_20 h
  unfold asif_m64_tanh_dd_defined
  change (asif_m64_expm1_core_defined (dadd (dabs x) (dabs x)) && _ && _) = true
  simp only [expm1_core_defined fa s, dd_near_defined _ (bits := 65#32) (by decide) (by decide),
    hyper_near_defined, Bool.true_and, cond_iff, implies_true, and_self]

end AsIf.Math64
