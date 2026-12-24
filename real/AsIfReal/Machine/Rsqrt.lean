import AsIf.AArch64.Math64.Rsqrt
import AsIf.X86.Math64.Rsqrt
import AsIfReal.Machine.Basic

/-! The reciprocal square root in the images for x86-64 Linux and Apple silicon, for every binary64
word. -/

namespace AsIfReal.Machine

open AsIf AsIf.Math64 AsIf.Machine AsIfReal.Math64

/-- An infinity for a zero, with its sign, a NaN for other negative numbers, and else the word
nearest to `1/√x`, ties to even. -/
def ReciprocalRoot (x y : W64) : Prop :=
  if x = 0#64 then y = Total.inf else if x = 0x8000000000000000#64 then y = Total.minf
  else if 2^63 ≤ x.toNat then y = Total.nan else 0 < real64 x ∧ Nearest64 (1/√(real64 x)) y

theorem rsqrt_x86 {E : Env} {Ab : State → Prop} :
    Rounded X64.abi [X64.text, X64.rodata] E Ab X86.Calls64.as_if_rsqrt_cr 16 16
      0#64 Total.nan ReciprocalRoot :=
  rounded' Total.rsqrt_total X86.Machine64.rsqrt_cr rfl rfl

theorem rsqrt_arm64 {E : Env} {Ab : State → Prop} :
    Rounded A64.abi [A64.text, A64.rodata] E Ab AArch64.Calls64.as_if_rsqrt_cr 32 32
      0#64 Total.nan ReciprocalRoot :=
  rounded' Total.rsqrt_total AArch64.Machine64.rsqrt_cr rfl rfl

end AsIfReal.Machine
