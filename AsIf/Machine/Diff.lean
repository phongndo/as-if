import Lean

/-!
`machine_diff` shows where the two sides of an equation differ: it goes down in both terms as long as
the heads agree. It is for the time of writing a proof, and it proves nothing: it always fails.
-/

namespace AsIf.Machine

open Lean Meta Elab Tactic

/-- The smallest different parts of two terms, at most `n` of them. Shared parts are seen once. -/
partial def parts (n : Nat) (a b : Expr) : StateRefT (Array (Expr × Expr)) MetaM Unit := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b || (← get).size ≥ n || (← get).contains (a, b) then return
  let fa := a.getAppFn
  let fb := b.getAppFn
  if fa == fb && a.getAppNumArgs == b.getAppNumArgs && !a.isLit then
    let args := (a.getAppArgs.zip b.getAppArgs).filter fun (x, y) => x != y
    -- operands in another order
    if args.size == 2 && args[0]!.1 == args[1]!.2 && args[0]!.2 == args[1]!.1 then
      modify (·.push (a, b))
    else
      for (x, y) in args do
        unless ← isType x do parts n x y
  else modify (·.push (a, b))

/-- A term with the parts below `depth` left out. -/
partial def cut (depth : Nat) (e : Expr) : MetaM MessageData := do
  return .ofFormat (← withOptions (fun o => pp.maxSteps.set (pp.deepTerms.threshold.set
    (pp.deepTerms.set o false) depth) 300) (ppExpr e))

elab "machine_diff" : tactic => withMainContext do
  let e ← instantiateMVars (← getMainTarget)
  let some (_, a, b) := e.eq? | throwError "machine_diff: the goal is not an equation"
  let ((), l) ← (parts 6 a b).run #[]
  let mut m := m!"{l.size} different parts"
  for (x, y) in l do m := m ++ m!"\n  {← cut 4 x}\n= {← cut 4 y}"
  throwError m

end AsIf.Machine
