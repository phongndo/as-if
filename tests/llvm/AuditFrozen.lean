import Lean
import CheckFrozen

/-!
Independently state the scalar source, including the types and order of
all NaN hypotheses. Forget only the reflected target when comparing this
signature. Otherwise replacing z by x in x/(y-z) passes the diagonal
equation and silently restricts the set of source choices.

For a changed target, derive the intended edit from the *original* Lean
expression. No evaluation on concrete inputs until the split has been
checked with all three words free.
-/

open Lean Meta AsIf

private def rootSource (f : AsIf.Format) (w p : Nat)
    (nan : BitVec w) (_ : f.inf < nan.toNat % f.sign) (x y _ : BitVec w) :=
  Relation.test p (RootCompare.source f x.toNat y.toNat)

private def differenceSource (f : AsIf.Format) (w p c : Nat)
    (a b d : Nat) (_ : f.inf < a % f.sign) (_ : f.inf < b % f.sign)
    (_ : f.inf < d % f.sign) (x y z : BitVec w) :=
  Division.reference f p false
    (Division.divide f b x.toNat (NMS.IoU.sub f a y.toNat z.toNat)) c

private def extendedSource (c a b d : Nat)
    (_ : 0x7f800000 < a % 0x80000000) (_ : 0x7f800000 < b % 0x80000000)
    (_ : 0x7f800000 < d % 0x80000000) (_ : b < 2^32) (e : Nat)
    (_ : 0x7ff0000000000000 < e % 0x8000000000000000) (x y z : BitVec 32) :=
  Division.reference .binary64 2 false
    (Odd.widen Division.single.toExtension e
      (Division.divide .binary32 b x.toNat (NMS.IoU.sub .binary32 a y.toNat z.toNat))) c

private def mixedSource (f : AsIf.Format) (w p c : Nat)
    (a : Nat) (_ : f.inf < a % f.sign) (b : Nat) (_ : f.inf < b % f.sign)
    (d : Nat) (_ : f.inf < d % f.sign) (x y _ : BitVec w) :=
  Division.reference f p false (Division.divide f a x.toNat y.toNat) c

private def residualSource (f : AsIf.Format) (w p c : Nat)
    (a : Nat) (_ : f.inf < a % f.sign) (b d : Nat)
    (_ : f.inf < b % f.sign) (_ : f.inf < d % f.sign)
    (e : Nat) (_ : f.inf < e % f.sign) (x y _ : BitVec w) :=
  Division.reference f p false (Division.divide f a x.toNat y.toNat) c

private def hex (n : Nat) := String.ofList (Nat.toDigits 16 n)

private def fixtures : List (String × Expr) := Id.run do
  let mut cases := []
  for w in [32, 64] do
    let f := mkConst (if w == 32 then ``AsIf.Format.binary32 else ``AsIf.Format.binary64)
    let spec := fun n p => mkApp3 (mkConst n) f (mkNatLit w) (mkNatLit p)
    for (pred, p) in [("olt",4),("ogt",2),("ole",5),("oge",3),("ult",12),("uge",11)] do
      cases := (s!"root_f{w}_{pred}", spec ``rootSource p) :: cases
    let diff := if w == 32 then [0x3f000000,0x3f800000] else [0x3fe0000000000000,0x3ff0000000000000]
    let div := if w == 32 then [0x3e99999a,0x40000000] else [0x3fd3333333333333,0x4000000000000000]
    for (pred, p) in [("ogt",2),("oge",3),("ult",12),("ule",13)] do
      for base in diff do
        let c := base + if p == 3 || p == 12 then 1 else 0
        cases := (s!"difference_f{w}_{hex c}_{pred}", mkApp (spec ``differenceSource p) (mkNatLit c)) :: cases
      for (family, source) in [("mixed", ``mixedSource), ("residual", ``residualSource)] do
        for c in div do
          cases := (s!"{family}_f{w}_{hex c}_{pred}", mkApp (spec source p) (mkNatLit c)) :: cases
  for top in [0x3fe0000000000000,0x3ff0000000000000] do
    for low in [0,1,0x10000000,0x1fffffff] do
      let c := top + low
      cases := (s!"difference_f32_{hex c}_ogt", mkApp (mkConst ``extendedSource) (mkNatLit c)) :: cases
  return cases

private def splitCases := fixtures.filter fun (n, _) =>
  n.startsWith "mixed_" || n.startsWith "residual_"

private def witnesses := [
  ("root", "root_f32_ole", ``Observation.Frozen.root_never, [0xff800000, 0xbf800000, 0]),
  ("difference", "difference_f32_3f000000_ogt", ``Observation.Frozen.difference_never,
    [0, 0xbf800000, 0x3f800000]),
  ("residual", "residual_f32_3e99999a_ogt", ``Observation.Frozen.residual_never,
    [0x3f800000, 0x7f800000, 0xbf800000]),
  ("mixed", "mixed_f32_3e99999a_ogt", ``Observation.Frozen.residual_never,
    [0x3f800000, 0x7f800000, 0xbf800000])]

private def cert (label : String) := (`CheckFrozen).str label

private def sourcePart (relation : Name) : Expr → Option Expr
  | .forallE n ty body bi => return .lam n ty (← sourcePart relation body) bi
  | e => if e.isAppOfArity relation 3 then some e.appArg! else none

private def checkSource (name relation : Name) (expected : Expr) : MetaM Unit := do
  let ty := (← getConstInfo name).type
  let some src := sourcePart relation ty | throwError "wrong relation in {name}"
  unless ← isDefEq src expected do throwError "wrong source or hypotheses in {name}"

-- After inlining local lets, change exactly the designated use of the word.
private def checkEdit (label : String) (orig edited : Expr) : MetaM Unit :=
  lambdaTelescope edited fun args body => do
    let #[x,y,z] := args | throwError "expected three operands in {label}"
    let old ← zetaReduce (mkApp2 orig x y).headBeta
    let actual ← zetaReduce body
    let site (e : Expr) :=
      if label.startsWith "root" then e.isAppOfArity ``RootFMA.valid 2
      else if label.startsWith "difference" then
        e.isAppOfArity ``Division.compare 4 && e.appArg!.containsFVar y.fvarId!
      else
        e.isApp && e.isAppOf ``HAnd.hAnd && e.appArg!.isAppOfArity ``BitVec.ofNat 2 &&
          [some 0x7fffffff, some 0x7fffffffffffffff].contains e.appArg!.appArg!.nat?
    let operand := if label.startsWith "root" then x else y
    let wanted := old.replace fun e =>
      if site e then some (e.replaceFVar operand z) else none
    unless wanted.containsFVar z.fvarId! && (← withReducible (isDefEq actual wanted)) do
      throwError "wrong split operand in {label}"

private def checkSplit (label : String) : MetaM Unit := do
  let orig := (← getConstInfo (cert label)).type
  let split := (← getConstInfo (cert ("split_" ++ label))).type
  forallTelescope orig fun args first => do
    let second ← instantiateForall split args
    checkEdit label first.appFn!.appArg! second.appFn!.appArg!

-- Supply the same quiet NaN for each operation in these four evaluations.
private def specialize : Expr → Option Expr
  | .forallE _ ty body _ => do
    let e ← specialize body
    if ty.isConstOf ``Nat then return e.instantiate1 (mkNatLit 0x7fc00000)
    if ty.isAppOf ``BitVec then return e.instantiate1 (toExpr (0x7fc00000#32))
    -- Only unused proofs of the NaN bounds remain.
    guard (!e.hasLooseBVar 0)
    return e.lowerLooseBVars 1 1
  | e => if e.isAppOfArity ``Observation.Frozen.Correct 3 then some e.appFn!.appArg! else none

private def checkWitness (label : String) (ty : Expr) (never : Name) (words : List Nat) :
    MetaM Unit := do
  let .letE _ _ run body _ := ty | throwError "missing changed expression for {label}"
  unless body.isAppOfArity ``And 2 && !body.appArg!.hasLooseBVars &&
      (← isDefEq body.appArg! (← getConstInfo never).type) do
    throwError "wrong source exclusion for {label}"
  let eq := body.appFn!.appArg!
  unless eq.isAppOfArity ``Eq 3 && eq.appArg!.isConstOf ``Bool.true do
    throwError "expected an evaluation to true for {label}"
  let lhs := eq.appFn!.appArg!
  unless lhs.getAppFn == mkBVar 0 && lhs.getAppNumArgs == 3 do
    throwError "evaluation omitted changed expression for {label}"
  for arg in lhs.getAppArgs, w in words do
    unless !arg.hasLooseBVars && (← isDefEq arg (toExpr (BitVec.ofNat 32 w))) do
      throwError "wrong witness for {label}"
  let some target := specialize (← getConstInfo (cert label)).type
    | throwError "wrong original target for {label}"
  checkEdit label target run

private def inventory (env : Environment) (decls : Array ConstantInfo) : Bool := Id.run do
  let some idx := env.getModuleIdx? `CheckFrozen | return false
  let expected := fixtures.map (fun (n, _) => cert n) ++
    splitCases.map (fun (n, _) => cert ("split_" ++ n)) ++
    witnesses.map (fun (family, _) => cert ("bad_" ++ family))
  if fixtures.length != 68 || splitCases.length != 32 || expected.eraseDups.length != 104 then
    return false
  if !expected.all (fun n => decls.any (·.name == n)) then return false
  for d in decls do
    let .thmInfo t := d | return false
    if env.getModuleIdxFor? t.name != some idx then return false
    if !expected.contains t.name &&
        !expected.any (fun n => t.name.toString.startsWith (n.toString ++ "._proof_")) then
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
  Elab.Command.liftTermElabM do
    for (label, src) in fixtures do
      checkSource (cert label) ``Observation.Frozen.Correct src
    for (label, src) in splitCases do
      checkSource (cert ("split_" ++ label)) ``Observation.Frozen.Split src
      checkSplit label
    for (family, label, never, words) in witnesses do
      let ty := (← getConstInfo (cert ("bad_" ++ family))).type
      checkWitness label ty never words
  for d in decls do
    for ax in ← collectAxioms d.name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{d.name} uses {ax}"
  IO.println "CheckFrozen audited 68 original and 32 split refinements and 4 split evaluations"
