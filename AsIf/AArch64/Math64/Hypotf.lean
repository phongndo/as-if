import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Hypotf

/-!
**The bytes of `as_if_hypotf_cr` in the image for AArch64 macOS compute the Lean definition**,
for all words.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Hypotf

/-- The code reads the exponent of the root before it tests for a NaN. The register `x8` is any word
that a machine can have there. The code also selects between infinity and a sum that can be a NaN:
with `float` the vector registers pass it on. -/
abbrev cfg (c : Call) : Cfg := { A64.cfg [] c with
  loose := fun o => cond (Nat.beq o (Image64.as_if_hypotf_cr.offset + 0x1c)) (some 8) none
  float := fun r => Nat.ble 32 r }

end Hypotf

lift_program HypotfCr Hypotf.cfg Calls64.as_if_hypotf_cr 200

open Math64.Hypotf in
/-- **The machine code of `as_if_hypotf_cr` is right**, for all words. The arguments and the result
are the low halves of vector registers. -/
theorem hypotf_cr {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.hypotf_cr Calls64.as_if_hypotf_cr) := by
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
    refine ⟨fun z => ?_, fun z => ?_⟩
    · intro d low
      rw [greater_arm]
      refine ⟨fun p => ?_, fun p => ⟨fun q => ?_, fun q => ?_⟩⟩
      · exact ⟨by rw [source, or_one z]; exact (congrArg d2f (step_up z p)).symm, BitVec.isLt _⟩
      · exact ⟨(source.trans (congrArg d2f (step_down z p q))).symm, BitVec.isLt _⟩
      · exact ⟨(source.trans (congrArg d2f (step_stay z p q))).symm, BitVec.isLt _⟩
    · exact ⟨(source.trans (congrArg d2f (step_none z))).symm, BitVec.isLt _⟩
  · have source := special (x := lo x) (y := lo y) (same_special same n)
    rw [infinite_arm, infinite_arm]
    refine ⟨fun p => ?_, fun p => ?_⟩
    · exact ⟨by rw [source, p, Bool.cond_true], BitVec.isLt _⟩
    · exact ⟨by rw [source, p, Bool.cond_false], BitVec.isLt _⟩

end AsIf.AArch64.Machine64
