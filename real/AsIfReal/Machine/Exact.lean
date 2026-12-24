import AsIf.AArch64.Math64.Exact
import AsIf.AArch64.Math64.Fma
import AsIf.AArch64.Math64.Fmod
import AsIf.AArch64.Math64.Fmodf
import AsIf.X86.Math64.Exact
import AsIf.X86.Math64.Fma
import AsIf.X86.Math64.Fmod
import AsIf.X86.Math64.Fmodf
import AsIfReal.Machine.General
import AsIfReal.Machine.Spec2

/-!
**`fma`, `fmaf`, `fmod` and `fmodf` from the bytes**, for all triples and pairs of words, on both
machines. The binary32 words are the low halves of the registers.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIfReal AsIfReal.Math64

theorem fma_x86 {E : Env} {Ab : State → Prop} :
    Answers X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_fma_cr 16 .d
      fun l w => ∃ x y z, l = [x, y, z] ∧ Spec.Fma x y z w :=
  answers3' Spec.fma_holds rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
    X86.Machine64.fma_cr rfl rfl

theorem fmaf_x86 {E : Env} {Ab : State → Prop} :
    Answers X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_fmaf_cr 16 .s
      fun l w => ∃ x y z, l = [x, y, z] ∧ Spec.Fmaf (lo x) (lo y) (lo z) (lo w) :=
  answers33 Spec.fmaf_holds rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
    X86.Machine64.fmaf_cr rfl rfl

theorem fmod_x86 {E : Env} {Ab : State → Prop} :
    Answers X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_fmod_cr 16 .d
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Fmod x y w :=
  answers2' Spec.fmod_holds X86.Machine64.fmod_cr rfl rfl

theorem fmodf_x86 {E : Env} {Ab : State → Prop} :
    Answers X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_fmodf_cr 16 .s
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Fmodf (lo x) (lo y) (lo w) :=
  answers32 Spec.fmodf_holds rfl (fun _ _ => trivial) (fun _ _ => rfl)
    X86.Machine64.fmodf_cr rfl rfl

theorem fma_arm64 {E : Env} {Ab : State → Prop} :
    Answers A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_fma_cr 32 .d
      fun l w => ∃ x y z, l = [x, y, z] ∧ Spec.Fma x y z w :=
  answers3' Spec.fma_holds rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
    AArch64.Machine64.fma_cr rfl rfl

theorem fmaf_arm64 {E : Env} {Ab : State → Prop} :
    Answers A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_fmaf_cr 32 .s
      fun l w => ∃ x y z, l = [x, y, z] ∧ Spec.Fmaf (lo x) (lo y) (lo z) (lo w) :=
  answers33 Spec.fmaf_holds rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
    AArch64.Machine64.fmaf_cr rfl rfl

theorem fmod_arm64 {E : Env} {Ab : State → Prop} :
    Answers A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_fmod_cr 32 .d
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Fmod x y w :=
  answers2' Spec.fmod_holds AArch64.Machine64.fmod_cr rfl rfl

theorem fmodf_arm64 {E : Env} {Ab : State → Prop} :
    Answers A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_fmodf_cr 32 .s
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Fmodf (lo x) (lo y) (lo w) :=
  answers32 Spec.fmodf_holds rfl (fun _ _ => trivial) (fun _ _ => rfl)
    AArch64.Machine64.fmodf_cr rfl rfl

end AsIfReal.Machine
