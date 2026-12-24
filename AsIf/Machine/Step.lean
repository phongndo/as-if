import AsIf.Machine.Lift
import AsIf.Machine.Segment

/-!
A small stepper for the goals of `Segment.lean`.

`machine_literal p := e` adds the value `p` of the program `e` and the theorem `p.eq : e = p`. The
tactic `wp_step` gives a definition of a program a name, `wp_branch` makes a goal for each side of a
condition, and `wp_ends` reads the values at an end. `wp_prune` drops the definitions that nothing
uses, and `wp_inline` puts the others in their places.

This file only builds terms, which the kernel checks.
-/

namespace AsIf.Machine.Sym

open Lean Meta Elab Command Term in
/-- `machine_literal p := e` evaluates the program `e`. The kernel checks `p.eq : e = p`. -/
elab "machine_literal " id:ident " := " t:term : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  let type := Lean.mkConst ``Prog
  let e ← elabTermEnsuringType t type
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let value := literal (← evalAs Prog type e)
  addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addRfl (name ++ `eq) e (Lean.mkConst name)

section
variable {X : Ctx} {Q : Exit → Defs → Prop} {ρ : Defs}

theorem Prog.bind_all {i : Nat} {nd : Node} {k : Prog}
    (h : ∀ v, v = nd.eval X ρ → k.wp X Q (ρ.set i v)) : (Prog.bind i nd k).wp X Q ρ := h _ rfl

theorem Prog.test_all {c : Val} {y n : Prog}
    (hy : (c.eval X.base ρ == 0#64) = false → y.wp X Q ρ)
    (hn : (c.eval X.base ρ == 0#64) = true → n.wp X Q ρ) : (Prog.test c y n).wp X Q ρ := by
  unfold Prog.wp
  cases e : c.eval X.base ρ == 0#64
  · exact hy e
  · exact hn e

end

namespace Step
open Lean Meta Elab Tactic

/-- A numeral, with or without `OfNat`. -/
def number? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | .lit (.natVal n) => some n
      | _ => none
    else none

dsimproc_decl beqNumbers (Nat.beq _ _) := fun e => do
  let some a := number? e.appFn!.appArg! | return .continue
  let some b := number? e.appArg! | return .continue
  return .done (toExpr (a == b))

/-- A word as the elaborator writes it. -/
dsimproc_decl plainWord (BitVec.ofNat _ _) := fun e => do
  let .lit (.natVal n) := e.appArg! | return .continue
  return .done (mkApp e.appFn! (toExpr n))

/-- Read the definitions. -/
syntax "wp_defs" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| wp_defs $[$l]?) => `(tactic| simp only [Node.eval, Val.eval, Defs.set, Defs.loop,
      Defs.start, Nat.reduceAdd, beqNumbers, plainWord, Bool.cond_true, Bool.cond_false] $[$l]?)

/-- One definition. -/
macro "wp_step" : tactic =>
  `(tactic| (with_reducible refine Prog.bind_all fun v h => ?_; wp_defs at h))

/-- Both sides of a condition. -/
macro "wp_branch" : tactic =>
  `(tactic| (with_reducible refine Prog.test_all (fun h => ?_) (fun h => ?_)) <;> wp_defs at h)

/-- The values at an end. -/
macro "wp_ends" : tactic => `(tactic| (
  simp only [Head.vals, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
    List.nil_append, slotAt, Cfg.slot, look, valOf, beqNumbers, Bool.cond_true, Bool.cond_false,
    Exit.at]
  wp_defs))

/-- The hypotheses `h : v = e` for a word `v`, with the latest first. -/
def equations (g : MVarId) : MetaM (List (FVarId × FVarId × Expr)) := g.withContext do
  (← getLCtx).decls.toList.reverse.filterMapM fun d => do
    let some d := d | return none
    if d.isImplementationDetail then return none
    let some (t, .fvar v, e) := (← instantiateMVars d.type).eq? | return none
    unless t.isAppOf ``BitVec || t.isConstOf ``Math64.W64 do return none
    return some (d.fvarId, v, e)

/-- Drop the definitions that nothing uses. -/
elab "wp_prune" : tactic => do
  let mut g ← getMainGoal
  for (h, v, _) in ← equations g do
    let used ← g.withContext do
      if (← instantiateMVars (← g.getType)).containsFVar v then return true
      (← getLCtx).anyM fun x => do
        if x.fvarId == h || x.fvarId == v then return false
        return (← instantiateMVars x.type).containsFVar v
    unless used do g ← (← g.clear h).clear v
  replaceMainGoal [g]

/-- Put the definitions in their places. -/
elab "wp_inline" : tactic => do
  let mut g ← getMainGoal
  let mut more := true
  while more do
    more := false
    for (h, v, e) in ← equations g do
      if e.containsFVar v then continue
      g := (← substCore g h (symm := false) (clearH := true) <|>
        substCore g h (symm := true) (clearH := true)).2
      more := true
      break
  replaceMainGoal [g]

end Step

end AsIf.Machine.Sym
