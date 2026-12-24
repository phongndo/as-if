import AsIf.Machine.Math32.Bound

/-!
One interval for a computed float is often too wide: for `x` from 2 to `2^16` it does not show
that `x*x - 1` is positive after the rounding errors are added. `Cases.numberIn e` proves
`isNaN32 e = false`, and `Cases.spanIn e T` that `e` is in the set `T`. Both cut the set of a word
in `e` into halves until `bound` succeeds, and put the proofs together.
-/

namespace AsIf.Machine

open AsIf.MathCore Sym

theorem Range32.Abs.Has.number {a b : Int} {w : W} (h : (Range32.Abs.num a b).Has w) :
    isNaN32 w = false := h.1

theorem Span.Is.cut {x : W} {a b : Nat} {l : Span} {G : Prop} (m : Nat) (h : Span.Is x ((a, b)::l))
    (left : Span.Is x [(a, m)] → G) (right : Span.Is x ((m+1, b)::l) → G) : G := by
  unfold Span.Is Span.mem at h left right
  rw [Bool.or_eq_true, Span.within_iff] at h
  rw [Bool.or_eq_true, Span.within_iff] at left right
  by_cases k : x.toNat ≤ m
  · rcases h with h | h
    · exact left (.inl ⟨h.1, k⟩)
    · exact right (.inr h)
  · rcases h with h | h
    · exact right (.inl ⟨Nat.not_le.mp k, h.2⟩)
    · exact right (.inr h)

theorem Span.Is.part {x : W} {p : Nat × Nat} {l : Span} {G : Prop} (h : Span.Is x (p::l))
    (left : Span.Is x [p] → G) (right : Span.Is x l → G) : G := by
  unfold Span.Is Span.mem at h left
  rw [Bool.or_eq_true] at h left
  exact h.elim (fun h => left (.inl h)) right

theorem Span.Is.sub {e : W} {S T : Span} (h : Span.Is e S) (c : Span.minus S T = []) :
    Span.Is e T := by
  have m : Span.mem e.toNat (Span.minus S T) = Bool.false := by rw [c]; rfl
  unfold Span.Is at *
  rw [Span.mem_minus, h, Bool.true_and] at m
  cases g : Span.mem e.toNat T with
  | «true» => rfl
  | «false» => rw [g] at m; cases m

namespace Cases
open Lean Meta Simproc

/-- The number in `(a, b]` with the most zeros at its end. -/
def roundest (a b : Nat) : Nat :=
  ((List.range 32).reverse.findSome? fun k =>
    let c := b / 2^k * 2^k
    if a < c then some c else none).getD b

/-- A proof of `goal`, found by `leaf` for parts of the set `S` of `x`, where `h` is a proof of
`Is x S`. `tries` is how often `leaf` may still be called. -/
partial def inParts (goal : Expr) (leaf : MetaM (Option Expr)) (tries : IO.Ref Nat) (x h : Expr)
    (S : Span) : MetaM (Option Expr) := do
  let n ← tries.get
  if n = 0 then return none
  tries.set (n-1)
  if let some p ← leaf then return some p
  let under (T : Span) : MetaM (Option Expr) :=
    withLocalDeclD `range (isOf x T) fun r => do
      let some p ← inParts goal leaf tries x r T | return none
      return some (← mkLambdaFVars #[r] p)
  let h ← mkExpectedTypeHint h (isOf x S)
  match S with
  | [] => return none
  | [(a, b)] =>
    if a ≥ b then return none
    let c := roundest a b
    let some left ← under [(a, c-1)] | return none
    let some right ← under [(c, b)] | return none
    return some (mkAppN (mkConst ``Span.Is.cut)
      #[x, mkNatLit a, mkNatLit b, toExpr ([] : Span), goal, mkNatLit (c-1), h, left, right])
  | (a, b)::l =>
    let some left ← under [(a, b)] | return none
    let some right ← under l | return none
    return some (mkAppN (mkConst ``Span.Is.part)
      #[x, toExpr (a, b), toExpr l, goal, h, left, right])

/-- A proof of `goal`, which is about `e`, with the set of one word in `e` cut into parts. -/
def byParts (goal e : Expr) (leaf : MetaM (Option Expr)) : MetaM (Option Expr) := do
  if e.hasLooseBVars || e.isFVar then return none
  let inside := plain e
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let (``Span.Is, #[x, S]) := (← instantiateMVars d.type).getAppFnArgs | continue
    let x' := plain x
    unless x' != inside && x'.occurs inside do continue
    if let some r ← inParts goal leaf (← IO.mkRef 200) x d.toExpr (← setOf S) then return some r
  return none

/-- Whether `numberIn` may cut a set into parts. -/
initialize partsOn : IO.Ref Bool ← IO.mkRef true

/-- Run `m` without proofs in parts, which can be long. -/
def withoutParts (m : MetaM α) : MetaM α := do
  let old ← partsOn.get
  partsOn.set false
  try m finally partsOn.set old

/-- A proof of `isNaN32 e = false`. -/
def numberIn (e : Expr) : MetaM (Option Expr) := do
  unless ← partsOn.get do return none
  let goal ← mkEq (mkApp (mkConst ``isNaN32) e) (mkConst ``Bool.false)
  byParts goal e do
    let some (h, .num ..) ← find (bound e) | return none
    return some (← mkAppM ``Range32.Abs.Has.number #[h])

/-- A proof of `Is e T`. -/
def spanIn (e : Expr) (T : Span) : MetaM (Option Expr) :=
  byParts (isOf e T) e do
    let (h, S, s) ← known e
    unless (Span.minus s T).isEmpty do return none
    let no : Span := []
    let c ← mkExpectedTypeHint (← mkEqRefl (toExpr no))
      (← mkEq (mkApp2 (mkConst ``Span.minus) S (toExpr T)) (toExpr no))
    return some (mkAppN (mkConst ``Span.Is.sub) #[e, S, toExpr T, h, c])

end Cases

end AsIf.Machine
