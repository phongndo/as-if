import AsIf.Machine.Math32.Cases

/-!
Two simprocs that let the kernel compute.

`entryOfList` evaluates an entry of a list of constants that is written out in a definition of
Source.lean, as in `asif_tgamma_25_df`. `Cases.entry32` does this for a table with a name.

`hardCases` is for a function that searches its hard cases in a table. An argument with one value is
such a case. The kernel finds it in the table and does not come to the evaluation behind it. For an
argument with an interval that has none of the cases, the search gives nothing (`search_misses`).
-/

namespace AsIf.Machine.Cases

open AsIf.MathCore

/-- No key of the first `n` rows of `T` is in `S`. -/
def misses (S : Span) (T : List (List W)) : Nat → Bool
  | 0 => true
  | k+1 => misses S T k && !Span.mem (at1 (at2 T (BitVec.ofNat 32 k)) 0#32).toNat S

theorem search_misses {S : Span} {T : List (List W)} {x : W} (h : Span.Is x S) (v : Nat → W) :
    ∀ n, misses S T n = true → search (fun k =>
      cond (x == at1 (at2 T (BitVec.ofNat 32 k)) 0#32) (some (v k)) none) n = none
  | 0, _ => rfl
  | n+1, e => by
    obtain ⟨e1, e2⟩ := (Bool.and_eq_true ..).mp e
    have c : (x == at1 (at2 T (BitVec.ofNat 32 n)) 0#32) = false := by
      refine beq_false_of_ne fun q => ?_
      have m : Span.mem x.toNat S = true := h
      rw [q] at m
      rw [m] at e2
      exact nomatch e2
    rw [search, search_misses h v n e1]
    show cond _ _ _ = none
    rw [c]; rfl

open Lean Meta Elab Tactic Simproc

/-- The word `e`, if the kernel reduces it to a number. -/
def computed? (e : Expr) : MetaM (Option Expr) := do
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx)
    (← mkAppM ``BitVec.toNat #[e]))
  let some v := v.rawNatLit? | return none
  return some (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit v))

/-- `at1 t i` for a list `t` and an index `i` without variables. -/
simproc_decl entryOfList (at1 _ _) := fun e => do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  let some r ← computed? e | return .continue
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

/-- `f x` or `f x r` for a function `f` that searches `x` in a table. -/
def hardCases (e : Expr) : SimpM Simp.Step := do
  let .const name _ := e.getAppFn | return .continue
  let some x := e.getAppArgs[0]? | return .continue
  let rest := e.getAppArgs.extract 1 e.getAppNumArgs
  let a ← Simp.simp x
  let y := mkAppN (.app e.getAppFn a.expr) rest
  let mut same ← mkCongrArg e.getAppFn (← a.getProof)
  for r in rest do same ← mkCongrFun same r
  if (lit? a.expr).isSome then
    let some r ← computed? y | return .continue
    let h ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq y r)
    return .done { expr := r, proof? := ← mkEqTrans same h }
  let some (h, S, _) ← assumed? a.expr | return .continue
  let info ← getConstInfoDefn name
  let body ← zetaReduce (info.value.beta (#[a.expr] ++ rest))
  let some s := body.find? fun t => t.isAppOfArity ``MathCore.search 3 | return .continue
  let #[_, g, n] := s.getAppArgs | return .continue
  let .lam k d b i := g | return .continue
  let (``cond, #[_, c, row, _]) := b.getAppFnArgs | return .continue
  let some (.app (.app (.const ``at2 _) T) _) := c.find? (·.isAppOfArity ``at2 2)
    | return .continue
  let check := mkApp3 (mkConst ``misses) S T n
  let yes ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) check)
  unless yes.isConstOf ``Bool.true do return .continue
  let yes ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq check yes)
  let p ← mkAppM ``search_misses #[h, .lam k d row.appArg! i, n, yes]
  let some (_, _, no) := (← inferType p).eq? | return .continue
  let p ← mkExpectedTypeHint p (← mkEq s no)
  let C := .lam `r (← inferType s) (← kabstract body s) .default
  let new := C.beta #[no]
  let p ← mkExpectedTypeHint (← mkCongrArg C p) (← mkEq y new)
  return .visit { expr := new, proof? := ← mkEqTrans same p }

end AsIf.Machine.Cases
