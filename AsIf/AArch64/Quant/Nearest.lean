import AsIf.AArch64.Quant.Image
import AsIf.Machine.Quant.Nearest

/-!
The bytes of `as_if_nearest_int` in the AArch64 image round a binary32 number to the nearest integer.
-/

namespace AsIf.AArch64.Quant

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Quant AsIf.Math64

namespace Nearest

set_option maxRecDepth 100000

def contract : HCallee := Quant.Nearest.callee
  (A64.call ImageQuant.as_if_nearest_int.offset [(32, .s)] [(0, .half, 32)])

abbrev prog : Cfg := cfg contract.call []

machine_literal first := prog.prog contract.call.args 50

theorem first_wp (X : HCtx) (h : Heap) (a ret : W64) (regs : Defs) (s : Small (lo a)) :
    first.wpH X (MeetsH prog [] X.base contract.call (contract.post [a] h) fun _ _ _ => False) h
      (Defs.start regs ret contract.call.args [a]) := by
  unfold first
  repeat wp_step
  unfold Prog.wpH
  refine ⟨?_, ?_⟩
  · show isNaN32 (lo _) = false
    wp_vals
    rw [sadd_shift, Sym.lo_up]
    exact sum_number s
  repeat wp_step
  unfold Prog.wpH
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
  all_goals wp_vals
  · exact zext_small _
  · rw [sadd_shift]
    exact result s (by decide)

end Nearest

/-- **The machine code of `as_if_nearest_int` for AArch64 is right**: for a binary32 number up to
4194303 of either sign it returns the nearest integer, and the even one of two. -/
theorem nearest_int (E : Env) : Fn E Nearest.contract := by
  refine fn_line Nearest.first.eq (by decide +kernel) ?_
  intro X K args regs ret _ hl s
  match args, hl with
  | [a], _ => exact Nearest.first_wp X K a ret regs s

end AsIf.AArch64.Quant
