import AsIf.Machine.Math32.Cases

/-!
A proof about the code of a function in parts, one theorem for each set of inputs. `word_goal`
leaves one goal with all paths of the program, and one theorem for all of them can take minutes.
`word_left` gives that goal a name, as a predicate on the arguments. Then each part is a theorem of
its own, and `two` and `last` put them together.
-/

namespace AsIf.Machine.Math32.Parts

open AsIf.MathCore

theorem split {x : W} {T : Span} (S : Span) (h : Span.Is x T) :
    Span.Is x S ∨ Span.Is x (Span.minus T S) := by
  unfold Span.Is at *
  rw [Span.mem_minus, h]
  cases Span.mem x.toNat S
  · exact .inr rfl
  · exact .inl rfl

/-- The inputs in `S`, and the others. -/
theorem two {G : Prop} {x : W} {T : Span} (S : Span) (h : Span.Is x T) (a : Span.Is x S → G)
    (b : Span.Is x (Span.minus T S) → G) : G := (split S h).elim a b

/-- All inputs that are left are in `S`. -/
theorem last {G : Prop} {x : W} {T S : Span} (h : Span.Is x T) (e : Span.minus T S = [])
    (a : Span.Is x S → G) : G := two S h a fun g => (e ▸ g).absurd.elim

open Lean Meta Elab Command Term Tactic Lean.Parser.Term in
/-- `word_left N (h : A) .. : T := by tactics` runs the tactics on the goal `T`. It defines `N` as
the one goal that they leave, a predicate on the words in it, and proves `N.all`: `T` follows from
`N` for all words. -/
elab "word_left " id:ident ppSpace bs:bracketedBinder* " : " ty:term " := " "by" ppSpace
    tacs:tacticSeq : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  elabBinders bs fun hs => do
    let ty ← elabType ty
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let [left] ← Tactic.run g.mvarId! (evalTactic tacs) | throwError "word_left: one goal expected"
    let xs ← left.withContext do
      let t ← instantiateMVars (← left.getType)
      let used := (collectFVars {} t).fvarSet
      let mut xs := #[]
      for d in ← getLCtx do
        if used.contains d.fvarId then xs := xs.push d.toExpr
        -- a condition of the contract would be lost
        else if d.type.isAppOf ``Span.Is then throwError "word_left: the goal has a condition"
      for x in xs do
        unless ← isDefEq (← inferType x) (mkConst ``W) do
          throwError "word_left: {x} is no word of 32 bits"
      let value ← mkLambdaFVars xs t
      addDecl <| .defnDecl {
        name, value, levelParams := [], type := ← inferType value
        hints := .abbrev, safety := .safe }
      return xs
    let all ← left.withContext <| mkForallFVars xs (mkAppN (mkConst name) xs)
    withLocalDeclD `all all fun a => do
      -- `a` is free in the proof until the next line binds it
      left.assign (mkAppN a xs)
      let value ← instantiateMVars (← mkLambdaFVars (hs.push a) (← instantiateMVars g))
      let type ← instantiateMVars (← mkForallFVars (hs.push a) ty)
      addDecl <| .thmDecl { name := name ++ `all, value, type, levelParams := [] }

end AsIf.Machine.Math32.Parts
