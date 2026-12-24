import Lean
import AsIf.Math64.Source.Table

/-!
More steps do not change a result: if `f n x` is `some y`, then `f m x` is `some y` for each `m ≥ n`.
Here `f` is a function of `AsIf.Math64` with a number of steps as its first argument. The StableHLO
texts have such a function for one small number, and with this a flag that is true says that the
value is the result of `f` for every larger number of steps.

`fuel_grows f` walks through the definition of `f` and proves `f.grows`, and before it the same for the
functions that `f` calls. The kernel checks these proofs.
-/

namespace AsIf.TPU.HLO

/-- `b` is `a` or knows more. -/
def Grows {α : Type} (a b : Option α) : Prop := ∀ r, a = some r → b = some r

namespace Grows

theorem refl {α : Type} (a : Option α) : Grows a a := fun _ h => h

theorem cond {α : Type} (c : Bool) {a b a' b' : Option α} (h : Grows a a') (h' : Grows b b') :
    Grows (cond c a b) (cond c a' b') := by cases c <;> assumption

/-- `match a with | none => none | some x => ...` -/
theorem bind {α β : Type} {a a' : Option α} {F G : Option α → Option β} (h : Grows a a')
    (hn : F none = none) (hs : ∀ x, Grows (F (some x)) (G (some x))) : Grows (F a) (G a') := by
  cases a with
  | none => rw [hn]; intro _ h; cases h
  | some x => rw [h x rfl]; exact hs x

theorem option {α β : Type} (a : Option α) {F G : Option α → Option β} (hn : Grows (F none) (G none))
    (hs : ∀ x, Grows (F (some x)) (G (some x))) : Grows (F a) (G a) := by
  cases a with
  | none => exact hn
  | some x => exact hs x

theorem search {σ ρ : Type} (body : σ → Option (Option ρ)) (next : σ → σ) {n m : Nat} (le : n ≤ m)
    (s : σ) : Grows (Math64.searchM body next n s) (Math64.searchM body next m s) :=
  fun _ h => Math64.searchM_mono h le

open Lean Meta Elab Command

/-- The two numbers of steps and a proof of `n ≤ m`. -/
structure Ctx where
  n : Expr
  m : Expr
  le : Expr

mutual

/-- A proof of `Grows e e'`, where `e'` is `e` with `m` in the place of `n`. -/
partial def prove (c : Ctx) (e : Expr) : MetaM Expr := do
  let other (e : Expr) : Expr := e.replaceFVar c.n c.m
  unless e.containsFVar c.n.fvarId! do return ← mkAppM ``Grows.refl #[e]
  match e with
  | .letE _ _ v b _ => return ← prove c (b.instantiate1 v)
  | .mdata _ e => return ← prove c e
  | _ => pure ()
  if e.isHeadBetaTarget then return ← prove c e.headBeta
  if let (``_root_.cond, #[_, b, x, y]) := e.getAppFnArgs then
    return ← mkAppM ``Grows.cond #[b, ← prove c x, ← prove c y]
  if let (``Math64.searchM, #[_, _, B, N, _, s]) := e.getAppFnArgs then
    return ← mkAppM ``Grows.search #[B, N, c.le, s]
  if let some m ← matchMatcherApp? e then
    let #[d] := m.discrs | throwError "a match on more than one value"
    let T ← inferType d
    let F ← withLocalDeclD `d T fun x => do
      mkLambdaFVars #[x] (mkAppN (.const m.matcherName m.matcherLevels.toList)
        (m.params ++ #[m.motive, x] ++ m.alts ++ m.remaining))
    let at' (x : Expr) : MetaM Expr := do
      let .reduced e ← reduceMatcher? (mkApp F x).headBeta | throwError "a match that is stuck"
      prove c e
    let T' ← whnfR T
    if T'.isAppOf ``Option then
      let α := T'.appArg!
      let hs ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (← at' (← mkAppM ``some #[x]))
      let β := (← whnfR (← inferType e)).appArg!
      if d.containsFVar c.n.fvarId! then
        let z ← mkEqRefl (mkApp (.const ``none [.zero]) β)
        return mkAppN (mkConst ``Grows.bind) #[α, β, d, other d, F, other F, ← prove c d, z, hs]
      let hn ← at' (mkApp (.const ``none [.zero]) α)
      return mkAppN (mkConst ``Grows.option) #[α, β, d, F, other F, hn, hs]
    let .const s us := T'.getAppFn | throwError "a match on {T}"
    let some i := getStructureInfo? (← getEnv) s | throwError "a match on {T}"
    let mk := mkAppN (.const (getStructureCtor (← getEnv) s).name us) T'.getAppArgs
    return ← at' (mkAppN mk ((Array.range i.fieldNames.size).map fun k => .proj s k d))
  let .const f _ := e.getAppFn | throwError "no function: {e}"
  let a := e.getAppArgs
  unless a[0]? == some c.n do throwError "the number of steps of {f}"
  grows f
  return mkAppN (mkConst (`AsIf.TPU.HLO.Fuel ++ f.replacePrefix `AsIf.Math64 .anonymous))
    (#[c.n, c.m, c.le] ++ a.extract 1 a.size)

/-- `Fuel.f` -/
partial def grows (f : Name) : MetaM Unit := do
  let name := `AsIf.TPU.HLO.Fuel ++ f.replacePrefix `AsIf.Math64 .anonymous
  if (← getEnv).contains name then return
  let some i := (← getEnv).find? f | throwError "no definition {f}"
  withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `m (mkConst ``Nat) fun m => do
    withLocalDeclD `le (← mkAppM ``LE.le #[n, m]) fun le => do
      let .forallE _ _ t _ := i.type | throwError "no number of steps: {f}"
      forallTelescope t fun xs _ => do
        let p ← prove ⟨n, m, le⟩ (i.value!.beta (#[n] ++ xs))
        let e (k : Expr) : Expr := mkAppN (mkConst f) (#[k] ++ xs)
        let vars := #[n, m, le] ++ xs
        let type ← mkForallFVars vars (← mkAppM ``Grows #[e n, e m])
        let value ← mkLambdaFVars vars p
        addDecl <| .thmDecl { name, levelParams := [], type, value }

end

end Grows

/-- `fuel_grows f g`: the theorems `Fuel.f` and `Fuel.g`. -/
elab "fuel_grows " fs:ident* : command => Lean.Elab.Command.liftTermElabM do
  for f in fs do Grows.grows (← Lean.realizeGlobalConstNoOverload f)

open AsIf.Math64 in
fuel_grows as_if_exp_cr as_if_exp2_cr as_if_exp10_cr as_if_expm1_cr as_if_log_cr as_if_log2_cr
  as_if_log10_cr as_if_log1p_cr as_if_sin_cr as_if_cos_cr as_if_tan_cr as_if_sinpi_cr as_if_cospi_cr
  as_if_tanpi_cr as_if_asin_cr as_if_acos_cr as_if_atan_cr as_if_asinpi_cr as_if_acospi_cr
  as_if_atanpi_cr as_if_sinh_cr as_if_cosh_cr as_if_tanh_cr as_if_asinh_cr as_if_acosh_cr
  as_if_atanh_cr as_if_atan2_cr as_if_pow_cr as_if_powf_cr as_if_atan2f_cr

end AsIf.TPU.HLO
