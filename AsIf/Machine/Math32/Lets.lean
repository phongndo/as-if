import AsIf.Machine.Math32.Cases

/-!
The kernel can take a minute for a proof that it checks in milliseconds when equal terms are not
shared. To compare two terms it goes through both of them, and it remembers a pair only if both
sides have more than one parent. Lean shares equal terms, also `f s` in `f s a` and in `f s b`. Then
`s` has only one parent, the kernel compares it once for `a` and once for `b`, and so on for the
terms in `s`: the time doubles with each level.

`with_lets tac` proves the goal by `tac`, and then it gives a name to each term that the proof has
in more than one place, with `let`. The kernel compares the names.

It also repairs a second case. `word_cases` proves `C.holds x = b` by `rfl`, where `b` is the test
`C` of the word `x`. If `x` is a call, the kernel can unfold the function in `x` before `holds`, and
then it computes for minutes. `with_lets` proves this for every word `y` and applies it to `x`.
-/

namespace AsIf.Machine.Math32.Lets

open Lean Meta Elab Tactic

/-- How often each term occurs, and the terms in an order with the inner ones first. -/
structure Uses where
  count : Std.HashMap Expr Nat := {}
  order : Array Expr := #[]

/-- Count the terms in `e` with a free variable. A partial application is no term of its own. -/
partial def uses (e : Expr) : StateRefT Uses MetaM Unit := do
  match e with
  | .mdata _ b => uses b
  | .proj _ _ b => one b
  | .lam _ d b _ => one d; one b
  | .forallE _ d b _ => one d; one b
  | .letE _ t v b _ => one t; one v; one b
  | .app .. =>
    unless e.getAppFn.isConst do one e.getAppFn
    for a in e.getAppArgs do one a
  | _ => return ()
where
  one (e : Expr) : StateRefT Uses MetaM Unit := do
    if !e.hasFVar || e.isFVar then return ()
    let n := (← get).count.getD e 0
    modify fun s => { s with count := s.count.insert e (n+1) }
    unless n == 0 do return ()
    uses e
    modify fun s => { s with order := s.order.push e }

/-- The type of `e`, if `e` can have a name: it is no proof, no function and no type. -/
def nameable (e : Expr) : MetaM (Option Expr) := do
  if !e.isApp || e.hasLooseBVars then return none
  if (← isProofQuick e) matches .true then return none
  let t ← inferType e
  if t.isForall || t.isSort && !t.isProp then return none
  if ← isProp t then return none
  return some t

/-- `e` with the names in place of the terms. -/
def put (names : Std.HashMap Expr Expr) (e : Expr) : Expr :=
  e.replace fun t =>
    if !t.hasFVar then some t
    else if t.hasLooseBVars then none
    else names[t]?

/-- If `e` proves `C.holds x = b` by `rfl`: the same proof for a variable, applied to `x`. -/
def anyWord? (e : Expr) : Option Expr := do
  let (``id, #[t, p]) := e.getAppFnArgs | none
  let (``Eq, #[_, l, _]) := t.getAppFnArgs | none
  let (``Span.Cond.holds, #[x, _]) := l.getAppFnArgs | none
  guard (p.isAppOf ``Eq.refl && x.isApp && (x.hasFVar || x.hasLooseBVars))
  let y : FVarId := ⟨`y⟩
  let q := e.replace fun t => if t == x then some (.fvar y) else none
  guard (!q.hasLooseBVars && !q.hasAnyFVar (· != y))
  some (.app (.lam `y (mkConst ``MathCore.W) (q.abstract #[.fvar y]) .default) x)

mutual

/-- The proof `e` with names for its terms, and in the same way below each binder. -/
partial def scope (e : Expr) : MetaM Expr := do
  let e := ShareCommon.shareCommon' e
  let (_, s) ← (uses e).run {}
  let mut lctx ← getLCtx
  let mut names : Std.HashMap Expr Expr := {}
  let mut xs := #[]
  for v in s.order do
    unless 1 < s.count.getD v 0 do continue
    let some t ← nameable v | continue
    let x ← mkFreshFVarId
    lctx := lctx.mkLetDecl x ((`v).appendIndexAfter xs.size) t (put names v)
    names := names.insert v (.fvar x)
    xs := xs.push (.fvar x)
  withLCtx lctx (← getLocalInstances) do
    mkLetFVars xs (← (below (put names e)).run' {})

/-- `scope` below the binders of the proof `e`. -/
partial def below (e : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .mdata d b => return .mdata d (← below b)
    | .lam .. => lambdaTelescope e fun xs b => do mkLambdaFVars xs (← scope b)
    | .app .. =>
      let mut args := e.getAppArgs
      for i in [0 : args.size] do
        let a := args[i]!
        if a.isLambda || a.isApp then if ← isProof a then args := args.set! i (← below a)
      let f := e.getAppFn
      pure (mkAppN (← if f.isLambda then below f else pure f) args)
    | _ => pure e
  modify (·.insert e r)
  return r

end

/-- See the head of the file. If `tac` leaves goals, the proof stays as it is. -/
elab "with_lets " tac:tacticSeq : tactic => withMainContext do
  let g ← getMainGoal
  let y ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  let left ← Tactic.run y.mvarId! (evalTactic tac)
  let e ← instantiateMVars y
  g.assign (← if left.isEmpty && !e.hasExprMVar then scope (e.replace anyWord?) else pure y)
  replaceMainGoal left

end AsIf.Machine.Math32.Lets
