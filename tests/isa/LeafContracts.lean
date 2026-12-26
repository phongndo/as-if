import Lean.Elab.Command
import Lean.Meta.Transform
import Lean.Meta.AppBuilder

/-!
Transport each execution statement to the bytes read from its ELF symbol.
Some execution theorems take the code as an argument. Others execute a list
of decoded instructions. For those the output includes successful decoding
and the original statement about *that very list*.
-/

namespace LeafContracts

theorem onCode {C : Type} {model actual : C} (P : C → Prop)
    (same : model = actual) (run : P model) : P actual := same ▸ run

theorem onInstructions {C I : Type} {model actual : C} {ops : I}
    (decode : C → Option I) (P : I → Prop)
    (same : model = actual) (decoded : decode model = some ops) (run : P ops) :
    ∃ program, decode actual = some program ∧ P program :=
  ⟨ops, (congrArg decode same.symm).trans decoded, run⟩

open Lean Meta

private def statement (name owner : Name) : MetaM Expr := do
  let .thmInfo info ← getConstInfo name | throwError "expected theorem {name}"
  let env ← getEnv
  let some idx := env.getModuleIdxFor? name | throwError "missing theorem {name}"
  unless env.header.moduleNames[idx.toNat]! == owner && info.levelParams.isEmpty do
    throwError "expected {name} in {owner}"
  return info.type

-- Remove the public binders. A theorem that *assumes* execution and
-- extracts a result cannot stand in for a proof of execution.
private def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | e => e

private def evaluates (e : Expr) (family : Name) (program : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity (family.str "eval") 2 && t.appArg! == program).isSome

private def runOn (goal code : Expr) : MetaM Bool := do
  match goal.getAppFnArgs with
  | (`AsIf.X86.PairKernel.Executes, #[_, b, _, _, _]) => return b == code
  | (`Exists, #[_, pred]) =>
    lambdaTelescope pred fun args target => do
      let #[out] := args | return false
      let (`And, #[run, result]) := target.getAppFnArgs | return false
      unless result.containsFVar out.fvarId! do return false
      match run.getAppFnArgs with
      | (`AsIf.X86.ISA.Run, #[_, b, pc, _, t])
      | (`AsIf.X86.Dot.Run, #[_, _, b, pc, _, t])
      | (`AsIf.AArch64.ISA.Run, #[b, pc, _, t]) =>
        return b == code && pc.nat? == some 0 && t == out
      | (`AsIf.X86.Packed.Run, #[_, b, _, t]) => return b == code && t == out
      | (`Eq, #[_, lhs, rhs]) =>
        unless rhs.isAppOfArity `Option.some 2 && rhs.appArg! == out do return false
        match lhs.getAppFnArgs with
        | (`AsIf.X86.Scalar.run, #[b, _]) => return b == code
        | (`AsIf.AArch64.ISA.decodeBytes, #[b])
        | (`AsIf.RISCV.ISA.decodeBytes, #[b]) =>
          return b == code && evaluates result lhs.getAppFn.constName!.getPrefix out
        | _ => return false
      | _ => return false
  | _ => return false

-- Abstract a constant, preserving all hypotheses of the original statement.
private def predicate (ty subject : Expr) : MetaM Expr := do
  withLocalDeclD `program (← inferType subject) fun v => do
    let body := ty.replace fun e => if e == subject then some v else none
    mkLambdaFVars #[v] body

def transport (object owner execution : Name) (bridge : Option Name) :
    MetaM Expr := do
  let proof := mkConst object
  let some (_, code, _) := (← inferType proof).eq? | throwError "expected byte equality"
  let ty ← statement execution owner
  let goal := conclusion (← zetaReduce ty)
  let run := mkConst execution
  let some key := bridge | do
    unless ← runOn goal code do
      throwError "{execution} does not establish execution of {code}"
    return ← mkAppM ``onCode #[← predicate ty code, proof, run]
  let some (_, lhs, rhs) := (← statement key owner).eq?
    | throwError "expected decoding theorem {key}"
  unless (lhs.isAppOfArity `AsIf.RISCV.ISA.decodeBytes 1 ||
      lhs.isAppOfArity `AsIf.AArch64.ISA.decodeBytes 1) && lhs.appArg! == code &&
      rhs.isAppOfArity `Option.some 2 && rhs.appArg!.isConst do
    throwError "{key} does not decode {code}"
  let ops := rhs.appArg!
  unless evaluates goal lhs.getAppFn.constName!.getPrefix ops do
    throwError "{execution} does not evaluate the instruction list in {key}"
  mkAppM ``onInstructions #[lhs.appFn!, ← predicate ty ops, proof, mkConst key, run]

def link (symbol owner execution : Name) (bridge : Option Name) : Elab.Command.CommandElabM Unit :=
  Elab.Command.liftTermElabM do
    let name := (`Extracted).str symbol.toString
    let object := Name.mkSimple ("object_" ++ symbol.toString)
    let value ← instantiateMVars (← transport object owner execution bridge)
    let type ← instantiateMVars (← inferType value)
    addDecl (.thmDecl {name, type, value, levelParams := []})
    IO.println s!"{name} uses {execution}"

end LeafContracts
