import AsIf.X86.Calls64
import AsIf.Machine.Math64.Hypotf

/-!
**The bytes of `as_if_hypotf_cr` in the image for x86-64 Linux compute the Lean definition**,
for all words.
-/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Hypotf

/-- The code reads the exponent of the root before it tests for a NaN. The register `rax` is any
word that a machine can have there. -/
abbrev cfg (c : Call) : Cfg := { X64.cfg [] c with
  loose := fun o => cond (Nat.beq o (Image64.as_if_hypotf_cr.offset + 0x1d)) (some 0) none }

end Hypotf

lift_program HypotfCr Hypotf.cfg Calls64.as_if_hypotf_cr 200

open Math64.Hypotf in
/-- **The machine code of `as_if_hypotf_cr` is right**, for all words. The arguments and the result
are the low halves of vector registers. -/
theorem hypotf_cr {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.hypotf_cr Calls64.as_if_hypotf_cr) := by
  refine implements (C := Hypotf.cfg Calls64.as_if_hypotf_cr) HypotfCr.prog_eq HypotfCr.checks
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls (l := []) nofun) ?_
  machine_goal [x, y]
  intro a b r u same
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have e := same_number same n
    have source := number (x := lo x) (y := lo y) (by
      rw [e, Math64.Hypot.exponent_test] at n; exact n)
    rw [e]
    rw [low_bits]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · intro low d
      rw [jump_x86, jump_x86]
      refine ⟨fun p => ⟨fun q => ?_, fun q => ?_⟩, fun p => ?_⟩
      · exact ⟨(source.trans (congrArg d2f (step_stay z (Math64.Hypot.below_false p)
          (Math64.Hypot.below_false q)))).symm, BitVec.isLt _⟩
      · exact ⟨(source.trans (congrArg d2f (step_down z (Math64.Hypot.below_false p)
          (Math64.Hypot.below_true q)))).symm, BitVec.isLt _⟩
      · exact ⟨(source.trans (congrArg d2f (step_up z (Math64.Hypot.below_true p)))).symm,
          BitVec.isLt _⟩
    · exact ⟨(source.trans (congrArg d2f (step_none z))).symm, BitVec.isLt _⟩
  · have source := special (x := lo x) (y := lo y) (same_special same n)
    rw [infinite_x86, infinite_x86]
    refine ⟨fun p => ?_, fun p => ⟨fun q => ?_, fun q => ?_⟩⟩
    · exact ⟨by rw [source, p, Bool.cond_true], BitVec.isLt _⟩
    · exact ⟨by rw [source, p, q, Bool.cond_false, Bool.cond_true], BitVec.isLt _⟩
    · exact ⟨by rw [source, p, q, Bool.cond_false, Bool.cond_false], BitVec.isLt _⟩

end AsIf.X86.Machine64
