import AsIf.Machine.Link
import AsIf.X86.Image32
import AsIf.AArch64.Image32

/-!
The images of the binary32 library, and the end of a proof about one of its functions. `X64.Fn32 E
Ab c` and `A64.Fn32 E Ab c` say that the function at `c.call.id` of the image has the contract `c`.

The arguments of a contract are words of 64 bits, and a binary32 number is in the low half of one.
`X64.fn32_of` and `A64.fn32_of` reduce the theorem to arguments with a zero upper half, so that
`word_goal [x]` can take `x : W`.
-/

namespace AsIf.Machine

open Sym AsIf.MathCore

/-- `a` without what the relation `t` ignores. -/
def Sym.Tag.low : Tag → W64 → W64
  | .half, a | .s, a => up (lo a)
  | _, a => a

def lows : List (Nat × Tag) → List W64 → List W64
  | (_, t)::ts, a::as => t.low a :: lows ts as
  | _, l => l

/-- The arguments have a zero upper half where the relation ignores it. -/
def Halves (ts : List (Nat × Tag)) (args : List W64) : Prop := lows ts args = args

theorem Sym.Tag.low_same {t : Tag} {x a : W64} (h : t.Same x a) : t.Same x (t.low a) := by
  have e : lo (up (lo a)) = lo a := lo_up _
  cases t with
  | word | d => exact h
  | half => exact (show lo x = lo a from h).trans e.symm
  | s =>
    change lo x = lo (up (lo a)) ∨ _ ∧ isNaN32 (lo (up (lo a))) = true
    rw [e]; exact h

theorem Args.lows {s : State} : ∀ {ts : List (Nat × Tag)} {l : List W64}, Args s ts l →
    Args s ts (lows ts l)
  | [], [], h => h
  | (_, _)::_, _::_, h => ⟨Tag.low_same h.1, Args.lows h.2⟩

theorem Sym.Tag.low_low (t : Tag) (a : W64) : t.low (t.low a) = t.low a := by
  cases t with
  | word | d => rfl
  | half | s => exact congrArg up (lo_up _)

theorem lows_lows : ∀ (ts : List (Nat × Tag)) (l : List W64), Halves ts (lows ts l)
  | [], [] | [], _::_ | _::_, [] => rfl
  | (_, t)::ts, a::as => by
    unfold Halves
    change t.low (t.low a) :: lows ts (lows ts as) = t.low a :: lows ts as
    rw [t.low_low a, show lows ts (lows ts as) = lows ts as from lows_lows ts as]

theorem Implements.of_halves {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {entry : Nat}
    {c : Call} {pre : List W64 → Prop} {f : Nat → List W64 → W64}
    (hp : ∀ l, pre l → pre (lows c.args l)) (hf : ∀ j l, f j (lows c.args l) = f j l)
    (h : Implements A P E Ab entry c (fun l => Halves c.args l ∧ pre l) f) :
    Implements A P E Ab entry c pre f := by
  intro s args pc r a p
  have := h s (lows c.args args) pc r a.lows ⟨lows_lows _ _, hp _ p⟩
  simpa only [hf] using this

/-! ### For `word_goal` -/

theorem halves_word {r n : Nat} {t : Tag} {ts : List (Nat × Tag)} {P : List W64 → Prop}
    (ht : (match t with | .half | .s => true | _ => false) = true)
    (h : ∀ x : W, ∀ l : List W64, l.length = n → Halves ts l → P (up x :: l)) :
    ∀ l : List W64, l.length = n+1 → Halves ((r, t)::ts) l → P l
  | [], e, _ => nomatch e
  | a::l, e, g => by
    have g : t.low a :: lows ts l = a :: l := g
    injection g with g1 g2
    have g1 : up (lo a) = a := by cases t <;> first | exact g1 | cases ht
    exact g1 ▸ h (lo a) l (Nat.succ.inj e) g2

theorem halves_wide {r n : Nat} {t : Tag} {ts : List (Nat × Tag)} {P : List W64 → Prop}
    (h : ∀ x : W64, ∀ l : List W64, l.length = n → Halves ts l → P (x :: l)) :
    ∀ l : List W64, l.length = n+1 → Halves ((r, t)::ts) l → P l
  | [], e, _ => nomatch e
  | a::l, e, g => by
    have g : t.low a :: lows ts l = a :: l := g
    injection g with g1 g2
    exact h a l (Nat.succ.inj e) g2

theorem halves_nil {P : List W64 → Prop} (h : P []) :
    ∀ l : List W64, l.length = 0 → Halves [] l → P l
  | [], _, _ => h
  | _::_, e, _ => nomatch e

theorem goal_of_halves {p : Prog} {rom : Chunk} {fn : Nat → Nat → List W64 → W64}
    {cpre : Nat → List W64 → Prop} {n : Nat} {ts : List (Nat × Tag)} {pre : List W64 → Prop}
    {c : Call} {f : Nat → List W64 → W64}
    (h : ∀ (base : W64) (mem : Mem) (rd wr : Nat → Bool) (ctl : W64) (regs : Defs) (ret : W64)
      (args : List W64), args.length = n → Halves ts args → pre args →
      p.wp ⟨base, mem, rd, wr, ctl, rom, fn, cpre⟩ (Good base c f args)
        (Defs.start regs ret c.args args)) :
    ∀ (X : Ctx) (args : List W64) (regs : Defs) (ret : W64), X.rom = rom → X.fn = fn →
      X.pre = cpre → args.length = n → Halves ts args ∧ pre args →
      p.wp X (Good X.base c f args) (Defs.start regs ret c.args args) := by
  rintro ⟨base, mem, rd, wr, ctl, _, _, _⟩ args regs ret rfl rfl rfl hl hp
  exact h base mem rd wr ctl regs ret args hl hp.1 hp.2

/-! ### The contract depends only on the low halves of the arguments -/

namespace Low
open Lean Meta

/-- `t.low a` for a tag `t` that is written out. -/
def element (a : Expr) : MetaM Expr := do
  let (``Tag.low, #[t, b]) := a.getAppFnArgs | return a
  match (← whnf t).constName? with
  | some ``Tag.half | some ``Tag.s => return mkApp (mkConst ``up) (mkApp (mkConst ``lo) b)
  | some _ => return b
  | none => throwError "not a tag{indentExpr t}"

/-- `f j l` or `p l` with the definition of the contract unfolded and the elements of `l` reduced. A
list whose length is not known stays. -/
def open' (e : Expr) : MetaM Expr := do
  let some l := e.getAppArgs.back? | return e
  let some l ← observing? (Goal.listOf element l) | return e
  Goal.applyUser e.appFn!.getAppFn (e.appFn!.getAppArgs.push (← mkListLit Goal.w64 l))

/-- One goal for each length of the list of arguments, up to `n`, and for a longer list. -/
partial def lengths (n : Nat) (g : MVarId) (l : FVarId) : MetaM (List MVarId) := do
  let mut out := []
  for s in ← g.cases l do
    if s.fields.size = 2 && n > 0 then out := out ++ (← lengths (n-1) s.mvarId s.fields[1]!.fvarId!)
    else out := out ++ [s.mvarId]
  return out

/-- One goal for each number of a result below `n`, and for the other numbers. -/
partial def numbers (n : Nat) (g : MVarId) (j : FVarId) : MetaM (List MVarId) := do
  if n = 0 then return [g]
  let mut out := []
  for s in ← g.cases j do
    if s.fields.size = 1 then out := out ++ (← numbers (n-1) s.mvarId s.fields[0]!.fvarId!)
    else out := out ++ [s.mvarId]
  return out

end Low

macro "low_args_end" : tactic => `(tactic|
  first
  | (simp only [lo_up]; done)
  | (simp only [lo_up]; exact id)
  | exact rfl
  | exact id)

open Lean Meta Elab Tactic in
/-- `∀ l, c.pre l → c.pre (lows ts l)` and `∀ j l, c.f j (lows ts l) = c.f j l` for a contract `c`
that uses its arguments only through `lo`. -/
elab "low_args" : tactic => withMainContext do
  if ← (do evalTactic (← `(tactic| exact fun _ h => h)); return true) <|> return false then return
  let (xs, g) ← (← getMainGoal).intros
  let n ← g.withContext do
    let some e := (← g.getType).find? (·.isAppOfArity ``lows 2) | throwError "no `lows ts l`"
    return (← Goal.listOf pure e.appFn!.appArg!).length
  let gs ← g.withContext do
    if (← inferType (.fvar xs[0]!)).isConstOf ``Nat then
      (← Low.numbers 7 g xs[0]!).flatMapM fun g => do
        let l ← g.withContext do return (← getLCtx).lastDecl.get!.fvarId
        Low.lengths n g l
    else do
      let (_, g) ← g.revert #[xs[1]!]
      Low.lengths n g xs[0]!
  let others := (← getGoals).tail
  let mut left := []
  for g in gs do
    let g ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      if let .forallE n a b i := t then
        return ← g.replaceTargetDefEq (.forallE n (← Low.open' a) (← Low.open' b) i)
      let some (_, a, b) := t.eq? | throwError "low_args{indentExpr t}"
      g.replaceTargetDefEq (← mkEq (← Low.open' a) (← Low.open' b))
    setGoals [g]
    evalTactic (← `(tactic| low_args_end))
    left := left ++ (← getGoals)
  setGoals (left ++ others)

namespace X64

def text32 : Chunk := ⟨X86.Image32.textOffset, X86.Image32.textSize, X86.Image32.text⟩
def rodata32 : Chunk := ⟨X86.Image32.rodataOffset, X86.Image32.rodataSize, X86.Image32.rodata⟩

/-- The function `c` of the binary32 library. The registers from 16 on are `ymm0` to `ymm15`. -/
abbrev cfg32 (calls : Callees) (c : Call) (cut : Nat → Option (List Nat) := fun _ => none) : Cfg :=
  { cfgOf text32 rodata32 calls c cut with float := fun r => Nat.ble 16 r && Nat.blt r 80 }

/-- The function at `c.call.id` of the binary32 image has the contract `c`. -/
def Fn32 (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  Implements abi [text32, rodata32] E Ab c.call.id c.call c.pre c.f

theorem fn32_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg32 l c.call).prog c.call.args fuel = p) (hc : (cfg32 l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn32 E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args))
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  Implements.of_halves lp lf <|
    implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls calls) h

/-- `fn32_of` for a program in which the registers `loose off` hold any word that is the same float.
-/
theorem fn32_loose {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    {loose : Nat → List Nat} (hp : { cfg32 l c.call with loose }.prog c.call.args fuel = p)
    (hc : { cfg32 l c.call with loose }.checks c.call p = true)
    (calls : ∀ d ∈ l, Fn32 E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args))
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  Implements.of_halves lp lf <|
    implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls calls) h

end X64

namespace A64

def text32 : Chunk :=
  ⟨AArch64.Image32.textOffset, AArch64.Image32.textSize, AArch64.Image32.text⟩
def rodata32 : Chunk :=
  ⟨AArch64.Image32.rodataOffset, AArch64.Image32.rodataSize, AArch64.Image32.rodata⟩

/-- The function `c` of the binary32 library. The registers from 32 on are `v0` to `v31`. -/
abbrev cfg32 (calls : Callees) (c : Call) (cut : Nat → Option (List Nat) := fun _ => none) : Cfg :=
  { cfgOf text32 rodata32 calls c cut with float := fun r => Nat.ble 32 r && Nat.blt r 96 }

@[inherit_doc X64.Fn32]
def Fn32 (E : Env) (Ab : State → Prop) (c : Callee) : Prop :=
  Implements abi [text32, rodata32] E Ab c.call.id c.call c.pre c.f

theorem fn32_of {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (cfg32 l c.call).prog c.call.args fuel = p) (hc : (cfg32 l c.call).checks c.call p = true)
    (calls : ∀ d ∈ l, Fn32 E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args))
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  Implements.of_halves lp lf <|
    implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls calls) h

/-- `fn32_of` for a program in which the registers `loose off` hold any word that is the same float.
-/
theorem fn32_loose {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    {loose : Nat → List Nat} (hp : { cfg32 l c.call with loose }.prog c.call.args fuel = p)
    (hc : { cfg32 l c.call with loose }.checks c.call p = true)
    (calls : ∀ d ∈ l, Fn32 E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args))
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  Implements.of_halves lp lf <|
    implements hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls calls) h

end A64

/-! ### The goal -/

/-- `a` and `b` are the same float: equal words, or both a NaN. -/
def Alike (a b : W) : Prop := a = b ∨ isNaN32 a = true ∧ isNaN32 b = true

theorem Alike.rfl' {a : W} : Alike a a = True := eq_true (.inl rfl)
theorem Alike.nan {a b : W} (h : isNaN32 a = true) (g : isNaN32 b = true) : Alike a b := .inr ⟨h, g⟩

theorem Sym.Tag.same_alike {x v : W64} (h : Alike (lo x) (lo v)) : Tag.s.Same x v := h

namespace Sym.Goal
open Lean Meta Elab Tactic

/-- Whether a float whose NaN is not known is used as a word. -/
partial def loose : Tree → Bool
  | .bind _ _ _ _ _ _ k | .need _ _ _ k => loose k
  | .test _ _ _ _ y n => loose y || loose n
  | .any _ n r _ _ _ k => n > 0 && (r matches some (.s, _)) || loose k
  | _ => false

/-- `results` with `Alike` for a result with the tag `.s`. -/
partial def results32 (s : Simps) (v : Env) (f args e : Expr) (j : Nat) :
    List (Nat × Tag × Nat) → MetaM Out
  | [] =>
    let pf := mkAppN (mkConst ``GoodFrom.nil) #[v.ρ, v.base, f, args, e, mkRawNatLit j]
    return ⟨mkConst ``True, fun _ => return pf⟩
  | (r, k, b)::l => do
    unless k matches .s do throwError "word_goal: only results with the tag .s"
    let at' ← mkAppM ``Exit.at #[e, mkRawNatLit r]
    let x ← v.val (← valOf (← whnf at'))
    let ex ← mkExpectedTypeHint (← mkEqRefl x)
      (← mkEq (mkApp3 (mkConst ``Val.now) v.base v.ρ at') x)
    let y ← applyUser f #[mkNatLit j, args]
    let ey ← mkExpectedTypeHint (← mkEqRefl y) (← mkEq (mkApp2 f (mkRawNatLit j) args) y)
    let r1 ← s.run (mkApp2 (mkConst ``Alike) (lo' x) (lo' y))
    let bound ← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[y],
      ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit b]]
    let r2 ← s.run bound
    let rest ← results32 s v f args e (j+1) l
    let g1 := r1.expr
    let g2 := r2.expr
    return ⟨mkAndT g1 (mkAndT g2 rest.goal), fun h => do
      let (h1, h23) := results.split g1 (mkAndT g2 rest.goal) h
      let (h2, h3) := results.split g2 rest.goal h23
      let same := mkApp3 (mkConst ``Tag.same_alike) x y (← back r1 h1)
      return mkAppN (mkConst ``GoodFrom.cons) #[v.ρ, v.base, x, y, f, args, e, mkRawNatLit j,
        mkRawNatLit r, mkRawNatLit b, toExpr k, toExpr l, ex, ey, same, ← back r2 h2, ← rest.pf h3]⟩

/-- `goalOf` for a program that uses a float as a word whose NaN is not known, or `goalOf`. -/
def goalOf32 (g : MVarId) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let #[X, Q, p, ρ] := t.getAppArgs | throwError "the goal is not `Prog.wp ..`{indentExpr t}"
  let tree ← treeOf p
  unless Q.isAppOfArity ``Good 4 && ρ.isAppOfArity ``Defs.start 4 do return ← goalOf g
  let #[B, c, f, args] := Q.getAppArgs | unreachable!
  let #[regs, ret, tagsE, argsE] := ρ.getAppArgs | unreachable!
  let tags ← listOf (pairOf natOf tagOf) tagsE
  let argList ← listOf pure argsE
  let res ← listOf (pairOf natOf (pairOf tagOf natOf)) (← mkAppM ``Call.res #[c])
  let ends (e : Expr) (_ : Val) : MetaM (List Val) := res.mapM fun (r, _, _) => do
    valOf (← whnf (← mkAppM ``Exit.at #[e, mkRawNatLit r]))
  let (tree, _) ← count ends tree
  unless loose tree && res.all (·.2.1 matches .s) do return ← goalOf g
  let (chain, eChain) ← startChain regs ret tags argList
  let v : Env := { vals := startVals ret tags argList, regs, ρ := chain, X, base := B, Q }
  let s ← getSimps
  let o ← build s (fun v e _ => results32 s v f args e 0 res) v tree
  let step ← withLocalDeclD `h o.goal fun h => do
    mkLambdaFVars #[h] (mkAppN (mkConst ``Prog.wp_at) #[X, Q, ρ, p, chain, eChain, ← o.pf h])
  let step ← mkAuxTheorem (← mkArrow o.goal t) step
  let new ← mkFreshExprSyntheticOpaqueMVar o.goal (← g.getTag)
  g.assign (mkApp step new)
  return new.mvarId!

end Sym.Goal

open Lean Meta Elab Tactic in
/-- `word_goal [a, b]` is `machine_goal [a, b]` for the premise of `X64.fn32_of` and `A64.fn32_of`.
The names of binary32 arguments and of words of 32 bits have the type `W`. If the program uses a
float as a word and does not know which NaN it is, then the goals at the ends are `Alike a b`. -/
elab "word_goal" " [" ids:ident,* "]" : tactic => do
  evalTactic (← `(tactic| refine goal_of_halves ?_))
  let (hs, g) ← (← getMainGoal).introN 7
  replaceMainGoal [g]
  for i in ids.getElems do
    evalTactic (← `(tactic| first | refine halves_word rfl ?_ | refine halves_wide ?_))
    evalTactic (← `(tactic| intro $i:ident))
  evalTactic (← `(tactic| refine halves_nil ?_))
  let (h, g) ← (← getMainGoal).intro `hp
  let (_, g) ← Goal.openPre g h
  let g ← withOptions (Lean.Option.set · Goal.machine.bytes true) (Goal.goalOf32 g)
  replaceMainGoal [← Goal.tidy g hs]

namespace Math32

/-- A function of one float. -/
def unary (f : W → W) (c : Call) : Callee where
  call := c
  f
    | 0, [x] => up (f (lo x))
    | _, _ => 0#64

end Math32

end AsIf.Machine
