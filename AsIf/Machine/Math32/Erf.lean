import AsIf.MathCore.Source
import AsIf.Machine.Math32.Cases

/-!
Rules for the error function in binary32. The continued fraction of `asif_eval_erfcx_pos_df` has a
loop from 8 down to 3 that converts its counter to a float, on AArch64 as an unsigned number. On a
path the counter is a literal, so these operations have literals as operands and the kernel computes
them.
-/

namespace AsIf.Machine.Math32.Erf

open AsIf.MathCore

open Lean Meta Simproc Cases in
/-- An operation on constants. The kernel computes the result. -/
def closed (f : W → W → W) (e : Expr) : SimpM Simp.Step := do
  let args := e.getAppArgs
  let some a := args[0]?.bind lit? | return .continue
  let some b := (args[1]?.map lit?).getD (some 0) | return .continue
  let r := toExpr (f (BitVec.ofNat 32 a) (BitVec.ofNat 32 b))
  return .done { expr := r, proof? := ← mkDecideProof (← mkEq e r) }

simproc_decl closedInt (ofInt (BitVec.ofNat _ _)) := closed fun a _ => ofInt a
simproc_decl closedUInt (ofUInt (BitVec.ofNat _ _)) := closed fun a _ => ofUInt a
simproc_decl closedAdd (fadd (BitVec.ofNat _ _) (BitVec.ofNat _ _)) := closed fadd
simproc_decl closedSub (fsub (BitVec.ofNat _ _) (BitVec.ofNat _ _)) := closed fsub

end AsIf.Machine.Math32.Erf
