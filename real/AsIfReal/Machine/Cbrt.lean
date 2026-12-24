import AsIf.AArch64.Math64.CbrtPublic
import AsIf.X86.Math64.CbrtPublic
import AsIfReal.Machine.Basic

/-! The cube root in the images for x86-64 Linux and Apple silicon, for every binary64 word. -/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIfReal.Math64

/-- `y` is `x` for a zero, and else the word nearest to the real cube root, ties to even. -/
def CubeRoot (x y : W64) : Prop :=
  if Total.mag x = 0 then y = x else ∃ c : ℝ, c^3 = real64 x ∧ Rounds64 c y

/-- **From the bytes of the ELF image to the real cube root**, on x86-64. -/
theorem cbrt_x86 {E : Env} {Ab : State → Prop} :
    Rounded X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_cbrt_cr 16 16
      Total.inf Total.minf CubeRoot :=
  rounded' Total.cbrt_total X86.Machine64.cbrt rfl rfl

/-- **From the bytes of the Mach-O image to the real cube root**, on AArch64. -/
theorem cbrt_arm64 {E : Env} {Ab : State → Prop} :
    Rounded A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_cbrt_cr 32 32
      Total.inf Total.minf CubeRoot :=
  rounded' Total.cbrt_total AArch64.Machine64.cbrt rfl rfl

end AsIfReal.Machine
