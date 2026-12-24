import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.Hypotf

/-!
**The PTX text of `as_if_hypotf_cr` computes the Lean definition**, for all words.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Hypotf

open MathCore Grid EFT EFT.Lane in
/-- `setp.eq.f32` after `abs.f32`, against infinity. -/
theorem infinite (x : W) : feq (x &&& 0x7fffffff#32) 0x7f800000#32 =
    (x &&& 0x7fffffff#32 == 0x7f800000#32) := by
  have m := Math64.Hypotf.and_mask x
  generalize x &&& 0x7fffffff#32 = a at m ⊢
  have la : a.toNat < 2^31 := by rw [m]; exact Nat.mod_lt _ (by decide)
  have wi : Ordered.word F (0x7f800000#32).toNat = Ordered.zero F + 0x7f800000 := by decide +kernel
  have F_sign : F.sign = 2^31 := by decide
  have F_inf : F.inf = 0x7f800000 := by decide
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj]
  unfold feq Ordered.ordEq
  rw [decide_eq_true_eq, wi]
  by_cases h : a.toNat ≤ 0x7f800000
  · have wa := Ordered.word_of_nonnan F (d := a.toNat) (by rw [F_sign]; omega)
      (by rw [F_sign, F_inf]; omega)
    rw [F_sign, decide_eq_false (by omega), Nat.mod_eq_of_lt la] at wa
    have wa : Ordered.word F a.toNat = Ordered.zero F + a.toNat := wa
    rw [wa, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
    omega
  · have wa : Ordered.word F a.toNat = 0 := Ordered.word_nan (by
      rw [F_sign, F_inf, Nat.mod_eq_of_lt la]; omega)
    rw [wa, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
    omega

end Hypotf

/-! The code reads the exponent of the root before it tests for a NaN. The register is any word that
a GPU can have there. -/
ptx_lift as_if_hypotf_cr loose [(9, 172)]

open Math64.Hypotf in
theorem hypotf {W : World} : Fulfils W Lib.as_if_hypotf_cr Specs.as_if_hypotf_cr := by
  ptx_start as_if_hypotf_cr [] [x, y]
  have lt := word_lt (as_if_hypotf_cr (lo x) (lo y))
  intro a b u same
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain rfl := same_number same ((Math64.Hypot.exponent_test u).trans n)
    have source := number (x := lo x) (y := lo y) n
    refine ⟨fun z => ?_, fun z => ?_⟩
    · intro low d
      refine ⟨fun p => ?_, fun p => ⟨fun q => ?_, fun q => ?_⟩⟩
      · exact ⟨by rw [source, or_one z]; exact (congrArg d2f (step_up z p)).symm, lt⟩
      · exact ⟨(source.trans (congrArg d2f (step_down z p q))).symm, lt⟩
      · exact ⟨(source.trans (congrArg d2f (step_stay z p q))).symm, lt⟩
    · exact ⟨(source.trans (congrArg d2f (step_none z))).symm, lt⟩
  · have source := special (x := lo x) (y := lo y)
      (same_special same ((Math64.Hypot.exponent_test u).trans n))
    rw [Hypotf.infinite, Hypotf.infinite]
    refine ⟨fun p => ?_, fun p => ?_⟩
    · exact ⟨by rw [source, p, Bool.cond_true], lt⟩
    · exact ⟨by rw [source, p, Bool.cond_false], lt⟩

end AsIf.GPU.PTX64.Machine64
