import Lean
import CheckBFOne
import CheckBFOneRow
import CheckBFPack
import CheckBFPackRow

open Lean

-- The original generators emitted only examples. Lean checked them during
-- elaboration, then discarded them, so all four modules replayed zero proofs.
private def exactCertificates (env : Environment) (modName : Name)
    (expected : List Name) (decls : Array ConstantInfo) : Bool := Id.run do
  let some idx := env.getModuleIdx? modName | return false
  return !expected.isEmpty && expected.length == decls.size &&
    (expected.all fun n => decls.any fun c => c.name == n) &&
    decls.all fun decl =>
      match decl with
      | .thmInfo thm => expected.contains thm.name && env.getModuleIdxFor? thm.name == some idx
      | _ => false

run_cmd do
  let env ← getEnv
  -- Keep this inventory independent of the generators and their input loops.
  let modules := [
    (`CheckBFOne, [`CheckBFOne.direct_lane, `CheckBFOne.bad_gap, `CheckBFOne.bad_bias,
      `CheckBFOne.bad_nonzero, `CheckBFOne.bad_sign]),
    (`CheckBFOneRow, [`CheckBFOneRow.direct_lane, `CheckBFOneRow.optimized_lane]),
    (`CheckBFPack, [`CheckBFPack.direct_pair, `CheckBFPack.direct_lane, `CheckBFPack.bad_gap,
      `CheckBFPack.bad_mask, `CheckBFPack.bad_carry, `CheckBFPack.bad_bias]),
    (`CheckBFPackRow, [`CheckBFPackRow.direct_pair, `CheckBFPackRow.direct_lane,
      `CheckBFPackRow.optimized_pair, `CheckBFPackRow.optimized_lane])]
  let mut total := 0
  for (modName, certs) in modules do
    -- The pinned elaborator emits one helper for each mutation decided
    -- in the kernel. Check its kind, owner and dependencies as well.
    let helpers := certs.filterMap fun n =>
      if n.toString.contains ".bad_" then some (n.str "_proof_1_1") else none
    let names := certs ++ helpers
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    let decls := env.header.moduleData[idx.toNat]!.constants
    unless exactCertificates env modName names decls do
      throwError "expected theorems {names} in {modName}, found {decls.map (·.name)}"
    -- Exercise the old empty-module failure, a missing declaration, a renamed
    -- certificate and the right names attributed to the wrong module.
    if exactCertificates env modName names #[] ||
        exactCertificates env modName names decls.pop ||
        exactCertificates env modName (`Other :: names.drop 1) decls ||
        exactCertificates env `AsIf.Optimizations.BFOne.Vector names decls then
      throwError "certificate audit accepted an invalid inventory for {modName}"
    for decl in decls do
      for ax in ← collectAxioms decl.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{decl.name} depends on {ax}"
    total := total + certs.length
    IO.println s!"{modName}: audited {certs.length} certificates and {helpers.length} helpers"
  unless total == 17 do throwError "expected 17 BF16 certificates, got {total}"
