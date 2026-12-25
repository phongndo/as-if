import AsIf.Machine.Math32.Loop

/-!
Functions with cuts that use a float as a word after the last cut, for example to change its sign.
If a called function has returned a NaN, nobody knows which one. So the result and the definition
can be two NaNs that are not equal as words, and that is enough. `word_last` leaves the goals at the
ends as `Alike a b`, as `word_goal` does for a program without cuts. `A64.fn32_of_loops_loose` is
`A64.fn32_loose` for a function with cuts.
-/

namespace AsIf.Machine

open Sym AsIf.Math64

/-- `A64.fn32_of_loops` for a program in which the registers `loose off` hold any word that is the
same float. -/
theorem A64.fn32_of_loops_loose {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee}
    {fuel : Nat} {H : Heads} {p : Prog} {S : List Piece} {loose : Nat → List Nat}
    (L : Lifted { cfg32 l c.call H.cut with loose } fuel c.call H p S)
    (calls : ∀ d ∈ l, Fn32 E Ab d) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      p.wp X (Meets { cfg32 l c.call H.cut with loose } H X.base c.call c.f args (I args))
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn →
      X.pre = l.need → args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      ∀ vs, vs.length = s.head.size → I args s.off vs →
      s.prog.wp X (Meets { cfg32 l c.call H.cut with loose } H X.base c.call c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S)
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  Implements.of_halves lp lf <|
    implements_loops L I μ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls calls) start step

namespace Sym.Goal
open Lean Meta Elab Tactic

/-- `goalMeets` for the program from a head on, if it comes to no head again, with `Alike` for the
results. -/
def goalLast (g : MVarId) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Prog.wp 4 do throwError "the goal is not `Prog.wp ..`{indentExpr t}"
  let #[X, Q, p, ρ] := t.getAppArgs | unreachable!
  unless Q.isAppOfArity ``Meets 7 && ρ.isAppOfArity ``Defs.loop 3 do
    throwError "the program does not start at a head{indentExpr t}"
  let #[C, H, B, c, f, args, I] := Q.getAppArgs | unreachable!
  let ρ0 := ρ.appFn!.appFn!.appArg!
  unless ρ0.isAppOfArity ``Defs.start 4 do
    throwError "the definitions are not `Defs.start ..`{indentExpr ρ0}"
  let #[regs, ret, tagsE, argsE] := ρ0.getAppArgs | unreachable!
  let tags ← listOf (pairOf natOf tagOf) tagsE
  let argList ← listOf pure argsE
  let vars ← listOf pure ρ.appArg!
  let res ← listOf (pairOf natOf (pairOf tagOf natOf)) (← mkAppM ``Call.res #[c])
  let ends (e : Expr) (_ : Val) : MetaM (List Val) := res.mapM fun (r, _, _) => do
    valOf (← whnf (← mkAppM ``Exit.at #[e, mkRawNatLit r]))
  let (tree, _) ← count ends (← treeOf p)
  let (chain, eChain) ← startChain regs ret tags argList
  let (chain, eChain) ← loopChain ρ0 chain eChain 128 vars
  let v : Env := {
    vals := (vars.zipIdx 128).foldl (fun m (x, i) => m.insert i x) (startVals ret tags argList)
    regs
    ρ := chain
    X
    base := ← whnfCore B
    Q }
  let s ← getSimps
  let atEnd : Ender := fun v e pc => do
    let .node r := pc | throwError "the program comes to a head, or it ends at {repr pc}"
    let o ← results32 s v f args e 0 res
    let hp ← mkExpectedTypeHint (← mkEqRefl (toExpr pc))
      (← mkEq (mkApp (mkConst ``Exit.pc) e) (toExpr pc))
    let pf := mkAppN (mkConst ``Meets.back)
      #[C, H, v.base, c, f, args, I, e, v.ρ, mkRawNatLit r, hp]
    return ⟨o.goal, fun g => return mkApp pf (← o.pf g)⟩
  let o ← build s atEnd v tree
  let step ← withLocalDeclD `h o.goal fun h => do
    mkLambdaFVars #[h] (mkAppN (mkConst ``Prog.wp_at) #[X, Q, ρ, p, chain, eChain, ← o.pf h])
  let step ← mkAuxTheorem (← mkArrow o.goal t) step
  let new ← mkFreshExprSyntheticOpaqueMVar o.goal (← g.getTag)
  g.assign (mkApp step new)
  return new.mvarId!

/-- `machine_goal [a, b] [x, y]` for a program that comes to no head again. The goals at the ends
are `Alike a b`. -/
elab "word_last" " [" ids:ident,* "]" " [" vs:ident,* "]" : tactic => do
  evalTactic (← `(tactic| refine goal_at ?_))
  let (hs, g) ← (← getMainGoal).introN 7
  replaceMainGoal [g]
  nameList ids.getElems
  let (h, g) ← (← getMainGoal).intro `hp
  let (_, g) ← openPre g h
  replaceMainGoal [g]
  nameList vs.getElems
  let (h, g) ← (← getMainGoal).intro `inv
  let (_, g) ← openPre g h
  replaceMainGoal [← tidy (← goalLast g) hs]

end Sym.Goal

end AsIf.Machine
