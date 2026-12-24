import Lean
import AsIf.TPU.HLO.Shapes

/-! `clipped g := f [32]` defines `g`, which is `f` with a constant number of steps for each loop whose
number of steps depends on the arguments. The loops take their numbers in the order of the text of `f`.
A step that `f` does not take keeps the state, as in the StableHLO text. The right sides are the ones of
`loop_word`, `loop_steps` and `loop_stepsTo`. With `[a := b]` in front the function `b` is in the place
of `a`. Nothing here is trusted: `f x = g x` needs a proof. -/

namespace AsIf.TPU.HLO
open Lean Meta Elab Command

theorem cond_else {α : Sort u} {c : Bool} {x a b : α} (h : c = false → a = b) :
    cond c x a = cond c x b := by
  cases c with
  | true => rfl
  | false => exact h rfl

namespace Clip

/-- The test of the step `k` of a loop with `n` steps, for a term without `k`. -/
def guard? (n k : Expr) : Option Expr :=
  let word (w : Expr) : Expr := mkApp2 (mkConst ``BitVec.ofNat) w k
  let bits := mkNatLit 32
  let W := mkApp (mkConst ``BitVec) bits
  let sum (a : Expr) : Expr := mkApp6 (.const ``HAdd.hAdd [.zero, .zero, .zero]) W W W
    (mkApp2 (.const ``instHAdd [.zero]) W (mkApp (mkConst ``BitVec.instAdd) bits)) a (word bits)
  match n.getAppFnArgs with
  | (``MathCore.steps, #[a, b]) => some (mkApp3 (mkConst ``BitVec.slt) bits (sum a) b)
  | (``MathCore.stepsTo, #[a, b]) => some (mkApp3 (mkConst ``BitVec.sle) bits (sum a) b)
  | (``BitVec.toNat, #[w, b]) => some (mkApp3 (mkConst ``BitVec.ult) w (word w) b)
  | _ => none

partial def clip (e : Expr) : StateT (List Nat) MetaM Expr := do
  match e with
  | .app .. =>
    let (f, a) := (e.getAppFn, e.getAppArgs)
    if f.isConstOf ``MathCore.loop && a.size = 4 && (a[2]!.hasLooseBVars || a[2]!.hasFVar) then
      if let some g := guard? (a[2]!.liftLooseBVars 0 2) (.bvar 1) then
        let N :: rest ← get | throwError "a loop without a number of steps"
        set rest
        let s ← clip a[3]!
        let F ← clip a[1]!
        let σ := a[0]!
        let step := (mkApp2 (F.liftLooseBVars 0 2) (.bvar 1) (.bvar 0)).headBeta
        let body := mkApp4 (.const ``cond [.one]) (σ.liftLooseBVars 0 2) g step (.bvar 0)
        let G := .lam `k (mkConst ``Nat) (.lam `s σ body .default) .default
        return mkApp4 f σ G (mkNatLit N) s
    return mkAppN (← clip f) (← a.mapM clip)
  | .lam n t b i => return .lam n t (← clip b) i
  | .letE n t v b d => return .letE n t (← clip v) (← clip b) d
  | .mdata m b => return .mdata m (← clip b)
  | .proj n i b => return .proj n i (← clip b)
  | e => return e

end Clip

syntax (name := clipped) "clipped " ident " := " ident " [" num,* "]" (" with " ident " := " ident)? : command

elab_rules : command
  | `(clipped $g := $f [$ns,*] $[with $a := $b]?) => liftTermElabM do
    let f ← realizeGlobalConstNoOverload f
    let some (.defnInfo i) := (← getEnv).find? f | throwError "no definition {f}"
    let (v, rest) ← (Clip.clip i.value).run (ns.getElems.toList.map (·.getNat))
    unless rest.isEmpty do throwError "{rest.length} numbers too many"
    let v ← match a, b with
      | some a, some b => do
        let a ← realizeGlobalConstNoOverload a
        let b ← realizeGlobalConstNoOverload b
        pure <| v.replace fun e => if e.isConstOf a then some (mkConst b) else none
      | _, _ => pure v
    check v
    let n := (← getCurrNamespace) ++ g.getId
    addDecl <| .defnDecl { i with name := n, value := v }

end AsIf.TPU.HLO
