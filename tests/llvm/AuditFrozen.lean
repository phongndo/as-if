import Lean
import CheckFrozen

/-!
An independent inventory of expected scalar comparisons. A replay of an
empty module would succeed, as would a suite of anonymous examples. Require
the intended conclusion of each refinement and audit its helpers too.
-/

open Lean

private def casesExpected : List Name := Id.run do
  let mut names := []
  for ty in ["f32","f64"] do
    for p in ["olt","ogt","ole","oge","ult","uge"] do
      names := (`CheckFrozen).str s!"root_{ty}_{p}" :: names
    let diff := if ty == "f32" then ["3f00000","3f80000"]
      else ["3fe000000000000","3ff000000000000"]
    let residual := if ty == "f32" then ["3e99999a","40000000"]
      else ["3fd3333333333333","4000000000000000"]
    for p in ["ogt","oge","ult","ule"] do
      let low := if p == "oge" || p == "ult" then "1" else "0"
      for c in diff do
        names := (`CheckFrozen).str s!"difference_{ty}_{c}{low}_{p}" :: names
      for family in ["mixed","residual"] do
        for c in residual do
          names := (`CheckFrozen).str s!"{family}_{ty}_{c}_{p}" :: names
  for top in ["3fe00000","3ff00000"] do
    for low in ["00000000","00000001","10000000","1fffffff"] do
      names := (`CheckFrozen).str s!"difference_f32_{top}{low}_ogt" :: names
  return names

private def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | e => e

private def inventory (env : Environment) (decls : Array ConstantInfo) : Bool := Id.run do
  let some idx := env.getModuleIdx? `CheckFrozen | return false
  let bad := ["root","difference","mixed","residual"].map fun family =>
    (`CheckFrozen).str s!"bad_{family}"
  let split := casesExpected.filterMap fun
    | .str _ label =>
      if label.startsWith "residual_" || label.startsWith "mixed_" then
        some ((`CheckFrozen).str ("split_" ++ label))
      else none
    | _ => none
  let expected := casesExpected ++ split ++ bad
  if expected.eraseDups.length != 104 then return false
  if !expected.all (fun n => decls.any (·.name == n)) then return false
  for d in decls do
    let .thmInfo t := d | return false
    if env.getModuleIdxFor? t.name != some idx then return false
    if casesExpected.contains t.name then
      if !(conclusion t.type).isAppOf `AsIf.Observation.Frozen.Correct then return false
    else if split.contains t.name then
      if !(conclusion t.type).isAppOf `AsIf.Observation.Frozen.Split then return false
    else if bad.contains t.name then
      if !t.type.isAppOf `Eq then return false
    else if !expected.any (fun n => t.name.toString.startsWith (n.toString ++ "._proof_")) then
      return false
  return true

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `CheckFrozen | throwError "missing CheckFrozen"
  let decls := env.header.moduleData[idx.toNat]!.constants
  unless inventory env decls do
    throwError "unexpected scalar comparison proofs {decls.map (·.name)}"
  if inventory env #[] || inventory env (decls.filter (·.name != `CheckFrozen.root_f32_ole)) then
    throwError "audit accepted missing comparisons"
  for d in decls do
    for ax in ← collectAxioms d.name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{d.name} uses {ax}"
  IO.println "CheckFrozen audited 68 original and 32 split refinements and 4 split evaluations"
