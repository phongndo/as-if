import AsIf.Machine.Step

/-!
A way to forget definitions in the middle of a long program.

Each definition makes the lookups behind it slower, for the tactics and for the kernel. `wp_cut`
keeps the definitions that the rest of the program reads, and puts them on top of definitions that
nothing is known about.
-/

namespace AsIf.Machine.Sym

/-- The definitions `ρ` with the values `l`. -/
def Defs.puts (ρ : Defs) : List (Nat × Math64.W64) → Defs
  | [] => ρ
  | (i, v)::l => (Defs.puts ρ l).set i v

/-- The values `l` are those of `ρ`. -/
def Defs.Has (ρ : Defs) : List (Nat × Math64.W64) → Prop
  | [] => True
  | (i, v)::l => ρ i = v ∧ Defs.Has ρ l

theorem Defs.puts_eq {ρ : Defs} : ∀ {l : List (Nat × Math64.W64)}, ρ.Has l → ρ.puts l = ρ
  | [], _ => rfl
  | (i, v)::l, h => by
    unfold Defs.puts
    rw [puts_eq h.2]
    funext j
    unfold Defs.set
    cases c : Nat.beq j i
    · rfl
    · rw [Nat.eq_of_beq_eq_true c]; exact h.1.symm

theorem Prog.forget {X : HCtx} {Q : Post} {K : Heap} {ρ : Defs} {k : Prog}
    (l : List (Nat × Math64.W64)) (e : ρ.Has l) (h : ∀ ρ' : Defs, k.wpH X Q K (ρ'.puts l)) :
    k.wpH X Q K ρ := by
  have := h ρ
  rwa [Defs.puts_eq e] at this

namespace Step
open Lean Meta Elab Tactic

/-- The numbers of the definitions that a program reads. -/
partial def reads (e : Expr) (seen : ExprSet) (out : List Nat) : ExprSet × List Nat :=
  if seen.contains e then (seen, out) else
  let seen := seen.insert e
  match e.getAppFnArgs with
  | (``Val.node, #[n]) | (``Val.plus, #[n, _]) | (``Val.mix, #[n, _]) =>
    match n.nat? <|> n.rawNatLit? with
    | some n => (seen, if out.contains n then out else n::out)
    | none => (seen, out)
  | _ => e.getAppArgs.foldl (fun (s, o) a => reads a s o) (seen, out)

/-- The definition `n`, if its value is written in `ρ`. -/
partial def lookup (ρ : Expr) (n : Nat) : Option Expr :=
  match ρ.getAppFnArgs with
  | (``Defs.set, #[ρ, i, v]) =>
    match i.nat? <|> i.rawNatLit? with
    | some i => if i == n then some v else lookup ρ n
    | none => none
  | (``Defs.loop, #[ρ, i, l]) =>
    match i.nat? <|> i.rawNatLit?, l.listLit? with
    | some i, some (_, l) => if i ≤ n then (if let some v := l[n - i]? then some v else lookup ρ n)
      else lookup ρ n
    | _, _ => none
  | (``Defs.start, #[_, _, tags, args]) =>
    match tags.listLit?, args.listLit? with
    | some (_, tags), some (_, args) => (tags.zip args).findSome? fun (t, a) =>
        match t.getAppFnArgs with
        | (``Prod.mk, #[_, _, r, _]) => if (r.nat? <|> r.rawNatLit?) == some n then some a else none
        | _ => none
    | _, _ => none
  | _ => none

/-- Forget the definitions that the rest of the program does not read. -/
elab "wp_cut" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let .app f ρ := t | throwError "no program"
    let k := f.getAppArgs[2]!
    let (_, ids) := reads k {} []
    let kept := (ids.mergeSort (· ≥ ·)).filterMap fun n => (lookup ρ n).map (n, ·)
    let word := mkConst ``Math64.W64
    let nat := mkConst ``Nat
    let pair := mkApp2 (mkConst ``Prod [0, 0]) nat word
    let item := fun (n, v) => mkApp4 (mkConst ``Prod.mk [0, 0]) nat word (mkRawNatLit n) v
    let l ← mkListLit pair (kept.map item)
    let (has, _) := kept.foldr (init := (mkConst ``True.intro, mkConst ``True))
      fun (n, v) (h, t) =>
        let a := mkApp3 (mkConst ``Eq [1]) word (.app ρ (mkRawNatLit n)) v
        (mkApp4 (mkConst ``And.intro) a t (mkApp2 (mkConst ``Eq.refl [1]) word v) h, mkAnd a t)
    let body := fun r => kept.foldr (init := r) fun (n, v) r =>
      mkApp3 (mkConst ``Defs.set) r (mkRawNatLit n) v
    let goal := Expr.forallE `ρ (mkConst ``Defs) (.app f (body (.bvar 0))) .default
    let m ← mkFreshExprSyntheticOpaqueMVar goal
    let args := f.getAppArgs
    g.assign (mkAppN (mkConst ``Prog.forget) #[args[0]!, args[1]!, args[3]!, ρ, k, l, has, m])
    let (_, g) ← m.mvarId!.intro `ρ
    replaceMainGoal [g]

end Step

end AsIf.Machine.Sym
