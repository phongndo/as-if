import AsIf.X86.Math64.HypotPublic
import AsIf.AArch64.Math64.HypotPublic
import AsIf.X86.Math64.Hypotf
import AsIf.AArch64.Math64.Hypotf
import AsIfReal.Machine.General
import AsIfReal.Machine.Spec2

/-!
**`hypot` and `hypotf` from the bytes.** For all pairs of words the two compiled functions come back
with the rounded square root of `x² + y²`: from every state in which the image is loaded and the
function is called. The x86-64 code of `hypot` reads 16 bytes of its table with an instruction that
faults on a misaligned address, so that theorem asks for a base divisible by 16. A loader maps the
image at a page.
-/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIfReal AsIfReal.Math64

/-- The x86-64 image, mapped at an address divisible by 16. -/
theorem hypot_x86 {E : Env} {Ab : State → Prop} (al : E.base.toNat % 16 = 0) :
    Answers X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_hypot_cr 16 .d
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Hypot x y w :=
  answers2' Spec.hypot_holds (X86.Machine64.hypot_cr al) rfl rfl

/-- The AArch64 image. -/
theorem hypot_arm64 {E : Env} {Ab : State → Prop} :
    Answers A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_hypot_cr 32 .d
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Hypot x y w :=
  answers2' Spec.hypot_holds AArch64.Machine64.hypot_cr rfl rfl

/-- The x86-64 image. -/
theorem hypotf_x86 {E : Env} {Ab : State → Prop} :
    Answers X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_hypotf_cr 16 .s
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Hypotf (lo x) (lo y) (lo w) :=
  answers32 Spec.hypotf_holds rfl (fun _ _ => trivial) (fun _ _ => rfl)
    X86.Machine64.hypotf_cr rfl rfl

/-- The AArch64 image. -/
theorem hypotf_arm64 {E : Env} {Ab : State → Prop} :
    Answers A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_hypotf_cr 32 .s
      fun l w => ∃ x y, l = [x, y] ∧ Spec.Hypotf (lo x) (lo y) (lo w) :=
  answers32 Spec.hypotf_holds rfl (fun _ _ => trivial) (fun _ _ => rfl)
    AArch64.Machine64.hypotf_cr rfl rfl

end AsIfReal.Machine
