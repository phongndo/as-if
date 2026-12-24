import AsIf.Machine.Goal
import AsIf.Machine.Link
import AsIf.Machine.Segment

/-!
Functions with loops, with the goals of `machine_goal`.

`loop_heads cfg call [0x3f9c] fuel` prints what is known at these offsets: the registers and stack
slots that change, and those with a fixed value. `lift_loops F cfg call heads fuel` runs the
executor from the start and from each head. It adds `F.prog`, `F.prog1`, `F.prog2` and so on, and
`F.lifted`, which the kernel checks. `X64.fn_of_loops` and `A64.fn_of_loops` turn an invariant and a
measure into the theorem about the function, and `fn₀_of_loops` into the one with `Fn₀`.
`loop_pieces` splits their last premise, and `machine_goal [a, b] [x, y]` shows one piece: `a` and
`b` are the arguments and `x` and `y` the values at the head.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

/-- A head of a loop and the program from there on. -/
structure Piece where
  off : Nat
  head : Head
  prog : Prog

def EachPiece (P : Piece → Prop) : List Piece → Prop
  | [] => True
  | s::l => P s ∧ EachPiece P l

theorem EachPiece.nil {P : Piece → Prop} : EachPiece P [] := trivial
theorem EachPiece.cons {P : Piece → Prop} {s : Piece} {l : List Piece} (h : P s)
    (t : EachPiece P l) : EachPiece P (s::l) := ⟨h, t⟩
theorem EachPiece.of_mem {P : Piece → Prop} {s : Piece} : ∀ {l : List Piece}, EachPiece P l →
    s ∈ l → P s
  | _::_, h, .head _ => h.1
  | _::_, h, .tail _ m => of_mem h.2 m

def progAt : List Piece → Nat → Prog
  | [], off => .fail off
  | s::l, off => cond (Nat.beq s.off off) s.prog (progAt l off)

/-- No offset stands twice in the list. -/
def once : List Nat → Bool
  | [] => true
  | a::l => l.all (fun b => !(Nat.beq a b)) && once l

theorem progAt_mem : ∀ {l : List Piece} {s : Piece}, once (l.map (·.off)) = true → s ∈ l →
    progAt l s.off = s.prog
  | t::l, _, _, .head _ => by
    unfold progAt; rw [Nat.beq_refl, Bool.cond_true]
  | t::l, s, h, .tail _ m => by
    simp only [List.map_cons, once, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    unfold progAt
    rw [h.1 _ (List.mem_map_of_mem m), Bool.cond_false, progAt_mem h.2 m]

/-- What the kernel checks for a function with the heads `H`: `p` is its program from the start, and
`S` has the programs from the heads. -/
structure Lifted (C : Cfg) (fuel : Nat) (c : Call) (H : Heads) (p : Prog) (S : List Piece) :
    Prop where
  start : C.prog c.args fuel = p
  fine : C.fine c = true
  goes : p.all (Exit.goes C H c) = true
  heads : S.map (fun s => (s.off, s.head)) = H
  once : once (S.map (·.off)) = true
  steps : EachPiece (fun s => run C fuel s.off (s.head.state C) = s.prog ∧
    s.prog.all (Exit.goes C H c) = true) S

/-- `implements_cut` with a program for each head. The measure is a number. -/
theorem implements_loops {C : Cfg} {E : Env} {fuel : Nat} {c : Call} {H : Heads} {p : Prog}
    {S : List Piece} (L : Lifted C fuel c H p S) {P : List Chunk} {Ab : State → Prop}
    {cpre : Nat → List W64 → Prop} {fn : Nat → Nat → List W64 → W64} {pre : List W64 → Prop}
    {f : Nat → List W64 → W64} (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat) (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (start : ∀ X args regs ret, X.rom = C.rom → X.fn = fn → X.pre = cpre →
      args.length = c.args.length → pre args →
      p.wp X (Meets C H X.base c f args (I args)) (Defs.start regs ret c.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = C.rom → X.fn = fn → X.pre = cpre →
      args.length = c.args.length → pre args → ∀ vs, vs.length = s.head.size → I args s.off vs →
      s.prog.wp X (Meets C H X.base c f args fun off us =>
        I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.args args).loop 128 vs)) S) :
    Implements C.abi P E Ab C.entry c pre f := by
  have find : ∀ d ∈ H, ∃ s ∈ S, d = (s.off, s.head) := fun d m => by
    rw [← L.heads] at m
    obtain ⟨s, ms, e⟩ := List.mem_map.1 m
    exact ⟨s, ms, e.symm⟩
  refine implements_cut (q := progAt S) Nat.lt_wfRel.wf I μ L.start L.fine L.goes ?_ code rom calls
    start ?_
  · intro d m
    obtain ⟨s, ms, rfl⟩ := find d m
    dsimp only
    rw [progAt_mem L.once ms]
    exact L.steps.of_mem ms
  · intro X args regs ret h1 h2 h3 h4 h5 d m vs hv hi
    obtain ⟨s, ms, rfl⟩ := find d m
    dsimp only at hv hi ⊢
    rw [progAt_mem L.once ms]
    exact step.of_mem ms X args regs ret h1 h2 h3 h4 h5 vs hv hi

/-! ## Lemmas for the goals -/

theorem goal_at {R : Ctx → List W64 → Defs → W64 → Prop} {rom : Chunk}
    {fn : Nat → Nat → List W64 → W64} {cpre : Nat → List W64 → Prop} {n : Nat}
    {pre : List W64 → Prop}
    (h : ∀ (base : W64) (mem : Mem) (rd wr : Nat → Bool) (ctl : W64) (regs : Defs) (ret : W64)
      (args : List W64), args.length = n → pre args →
      R ⟨base, mem, rd, wr, ctl, rom, fn, cpre⟩ args regs ret) :
    ∀ (X : Ctx) (args : List W64) (regs : Defs) (ret : W64), X.rom = rom → X.fn = fn →
      X.pre = cpre → args.length = n → pre args → R X args regs ret := by
  rintro ⟨base, mem, rd, wr, ctl, _, _, _⟩ args regs ret rfl rfl rfl hl hp
  exact h base mem rd wr ctl regs ret args hl hp

section
variable {ρ ρ' : Defs} {B : W64}

theorem Defs.loop_nil {i : Nat} (e : ρ = ρ') : ρ.loop i [] = ρ' := e

theorem Defs.loop_cons {i : Nat} {v : W64} {vs : List W64} (e : ρ.loop (i+1) vs = ρ') :
    ρ.loop i (v::vs) = ρ'.put i v := by
  cases e; exact Defs.put_eq _ _ _

theorem vals_nil : ([] : List Val).map (·.eval B ρ) = [] := rfl

theorem vals_cons {v : Val} {l : List Val} {x : W64} {xs : List W64} (e : v.now B ρ = x)
    (h : l.map (·.eval B ρ) = xs) : (v::l).map (·.eval B ρ) = x::xs := by
  rw [List.map_cons, Val.now_eq, e, h]

theorem Meets.at {C : Cfg} {H : Heads} {c : Call} {f : Nat → List W64 → W64} {args us : List W64}
    {I : Nat → List W64 → Prop} {e : Exit} {off : Nat} {h : Head} {l : List Val}
    (hp : e.pc = .image off) (hf : H.find off = some h) (hv : h.vals C e = l)
    (hu : l.map (·.eval B ρ) = us) (g : I off us) : Meets C H B c f args I e ρ :=
  Meets.head hp hf (by rw [hv, hu]; exact g)

end

namespace Goal
open Lean Meta Elab Tactic

/-- `Defs.loop ρ i vs` as a chain of `Defs.put` on `chain`, and the proof. -/
def loopChain (ρ chain eq : Expr) (i : Nat) : List Expr → MetaM (Expr × Expr)
  | [] => return (chain, mkAppN (mkConst ``Defs.loop_nil) #[ρ, chain, mkRawNatLit i, eq])
  | v::vs => do
    let (ρ', e) ← loopChain ρ chain eq (i+1) vs
    return (mkApp3 (mkConst ``Defs.put) ρ' (mkRawNatLit i) v,
      mkAppN (mkConst ``Defs.loop_cons) #[ρ, ρ', mkRawNatLit i, v, ← mkListLit w64 vs, e])

/-- The invariant at an end, with its definition and that of the measure unfolded once. -/
def openInv (t : Expr) : MetaM Expr := do
  let one (e : Expr) : MetaM Expr := applyUser e.getAppFn e.getAppArgs
  match t.getAppFnArgs with
  | (``And, #[a, b]) => match b.getAppFnArgs with
    | (``LT.lt, #[_, _, x, y]) => return mkAnd (← one a) (← mkAppM ``LT.lt #[← one x, ← one y])
    | _ => return mkAnd (← one a) (← one b)
  | _ => one t

/-- Replace a goal `p.wp X (Meets ..) ρ`. -/
def goalMeets (g : MVarId) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Prog.wp 4 do throwError "the goal is not `Prog.wp ..`{indentExpr t}"
  let #[X, Q, p, ρ] := t.getAppArgs | unreachable!
  unless Q.isAppOfArity ``Meets 7 do
    throwError "the postcondition is not `Meets ..`{indentExpr Q}"
  let #[C, H, B, c, f, args, I] := Q.getAppArgs | unreachable!
  let loop := ρ.isAppOfArity ``Defs.loop 3
  let ρ0 := if loop then ρ.appFn!.appFn!.appArg! else ρ
  unless ρ0.isAppOfArity ``Defs.start 4 do
    throwError "the definitions are not `Defs.start ..`{indentExpr ρ0}"
  let #[regs, ret, tagsE, argsE] := ρ0.getAppArgs | unreachable!
  let tags ← listOf (pairOf natOf tagOf) tagsE
  let argList ← listOf pure argsE
  let vars ← if loop then listOf pure ρ.appArg! else pure []
  let res ← listOf (pairOf natOf (pairOf tagOf natOf)) (← mkAppM ``Call.res #[c])
  let headAt (off : Nat) : MetaM Expr := do
    let (n, a) ← con (mkApp2 (mkConst ``Heads.find) H (mkRawNatLit off))
    unless n == ``Option.some do throwError "no head at {off}"
    return a[1]!
  let valsAt (e : Expr) (off : Nat) : MetaM (List Val) := do
    listOf (fun v => do valOf (← whnf v)) (mkApp3 (mkConst ``Head.vals) C (← headAt off) e)
  let ends (e : Expr) (pc : Val) : MetaM (List Val) := match pc with
    | .image off => valsAt e off
    | _ => res.mapM fun (r, _, _) => do valOf (← whnf (← mkAppM ``Exit.at #[e, mkRawNatLit r]))
  let (tree, _) ← count ends (← treeOf p)
  let (chain, eChain) ← startChain regs ret tags argList
  let (chain, eChain) ← if loop then loopChain ρ0 chain eChain 128 vars else pure (chain, eChain)
  let base ← whnfCore B
  let v : Env := {
    vals := (vars.zipIdx 128).foldl (fun m (x, i) => m.insert i x) (startVals ret tags argList)
    regs
    ρ := chain
    X
    base
    Q }
  let s ← getSimps
  let atEnd : Ender := fun v e pc => do
    match pc with
    | .image off =>
      let offE := mkRawNatLit off
      let h ← headAt off
      let l ← valsAt e off
      let xs ← l.mapM fun a => do
        let raw ← v.val a
        return (raw, ← s.run raw)
      let us ← valList (xs.map (·.2.expr))
      let none' (t : Expr) := mkApp (mkConst ``List.nil [0]) t
      let init := (none' (mkConst ``Val), none' w64, mkApp2 (mkConst ``vals_nil) v.ρ v.base)
      let (_, _, hu) ← (l.zip xs).foldrM (init := init) fun (a, raw, r) (ls, us, h) => do
        let ae := toExpr a
        let ex ← mkExpectedTypeHint (← mkEqRefl raw)
          (← mkEq (mkApp3 (mkConst ``Val.now) v.base v.ρ ae) raw)
        let ex ← probe (fun _ => s!"value {repr a} at the head") ex
        let ex ← andThen ex r
        let x := r.expr
        return (cons (mkConst ``Val) ae ls, cons w64 x us,
          mkAppN (mkConst ``vals_cons) #[v.ρ, v.base, ae, ls, x, us, ex, h])
      let raw := (mkApp2 I (mkNatLit off) us).headBeta
      let goal ← openInv raw
      let refl (a b : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)
      let hp ← refl (mkApp (mkConst ``Exit.pc) e) (toExpr (Val.image off))
      let hf ← refl (mkApp2 (mkConst ``Heads.find) H offE) (← mkAppM ``Option.some #[h])
      let hv ← refl (mkApp3 (mkConst ``Head.vals) C h e) (toExpr l)
      let pf := mkAppN (mkConst ``Meets.at)
        #[v.ρ, v.base, C, H, c, f, args, us, I, e, offE, h, toExpr l, hp, hf, hv, hu]
      return ⟨goal, fun g => return mkApp pf g⟩
    | .node r =>
      let o ← results s v f args e 0 res
      let hp ← mkExpectedTypeHint (← mkEqRefl (toExpr pc))
        (← mkEq (mkApp (mkConst ``Exit.pc) e) (toExpr pc))
      let pf := mkAppN (mkConst ``Meets.back)
        #[C, H, v.base, c, f, args, I, e, v.ρ, mkRawNatLit r, hp]
      return ⟨o.goal, fun g => return mkApp pf (← o.pf g)⟩
    | _ => throwError "an end at {repr pc}"
  let o ← build s atEnd v tree
  let step ← withLocalDeclD `h o.goal fun h => do
    mkLambdaFVars #[h] (mkAppN (mkConst ``Prog.wp_at) #[X, Q, ρ, p, chain, eChain, ← o.pf h])
  let step ← mkAuxTheorem (← mkArrow o.goal t) step
  let new ← mkFreshExprSyntheticOpaqueMVar o.goal (← g.getTag)
  g.assign (mkApp step new)
  return new.mvarId!
where
  cons (t x l : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) t x l

/-- Introduce a list `l` with `l.length = n` as these names. -/
def nameList (ids : Array Ident) : TacticM Unit := do
  for i in ids do evalTactic (← `(tactic| refine args_cons ?_; intro $i:ident))
  evalTactic (← `(tactic| refine args_nil ?_))

def loopGoal (ids : Array Ident) (vs : Option (Array Ident)) : TacticM Unit := do
  evalTactic (← `(tactic| refine goal_at ?_))
  let (hs, g) ← (← getMainGoal).introN 7
  replaceMainGoal [g]
  nameList ids
  let (h, g) ← (← getMainGoal).intro `hp
  let (_, g) ← openPre g h
  replaceMainGoal [g]
  if let some vs := vs then
    nameList vs
    let (h, g) ← (← getMainGoal).intro `inv
    let (_, g) ← openPre g h
    replaceMainGoal [g]
  let g ← goalMeets (← getMainGoal)
  replaceMainGoal [← tidy g hs]

end Goal

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| machine_goal [$ids,*]) => do
    unless Goal.postIs ``Meets (← getMainTarget) do throwUnsupportedSyntax
    Goal.loopGoal ids.getElems none

/-- `machine_goal [a, b] [x, y]` for the program from a head on: `x` and `y` are the values there.
The invariant is the hypothesis `inv`. -/
syntax (name := machineGoalAt) "machine_goal" " [" ident,* "]" " [" ident,* "]" : tactic

elab_rules : tactic
  | `(tactic| machine_goal [$ids,*] [$vs,*]) => Goal.loopGoal ids.getElems (some vs.getElems)

/-- One goal for each head. -/
macro "loop_pieces" : tactic => `(tactic| (
  repeat' first | exact EachPiece.nil | refine EachPiece.cons ?_ ?_
  all_goals dsimp only))

/-! ## The heads -/

namespace Loops

def dropCut (C : Cfg) : Cfg := { C with cut := fun _ => none }

/-- `run`, with ends at the offsets `at'` that have all known registers. -/
def scout (C : Cfg) (at' : List Nat) : Nat → Nat → St → Prog
  | 0, off, _ => .fail off
  | n+1, off, st =>
    let all (off : Nat) (st : St) : Prog := .stop ⟨.image off,
      (List.range 128).filterMap fun r => (st.regs.get r).map fun v => (r, v), st.mem⟩
    let go (off : Nat) (st : St) : Prog :=
      if at'.contains off then all off st else
      match C.calls off with
      | some c => call C c st fun off st =>
          if at'.contains off then all off st else scout C at' n off st
      | none => scout C at' n off st
    loosen C off st fun st => match C.insn off with
    | none => .fail off
    | some i => micros C i.body st fun st =>
      match i.flow with
      | .next => go (off + i.size) st
      | .jump t => go t st
      | .branch c t => fork off c st (go t) (go (off + i.size))
      | .goto a => match Exp.choice a with
        | some (c, t, e) => fork off c st (go t) (go e)
        | none => settle a st fun st => exp a st fun v st => match v.tag, v.val with
          | .word, .image t => go t st
          | .word, x => .stop ⟨x, [], st.mem⟩
          | _, _ => .fail off

/-- The offsets that can be reached, and the jumps back as pairs of the target and the jump. A call
is a jump that writes the return address, and the code behind it counts too. -/
def reach (C : Cfg) : Nat → List Nat → List Nat → List (Nat × Nat) → List Nat × List (Nat × Nat)
  | 0, _, seen, found => (seen, found)
  | _, [], seen, found => (seen, found)
  | n+1, off::todo, seen, found =>
    if seen.contains off then reach C n todo seen found else
    match C.insn off with
    | none => reach C n todo (off::seen) found
    | some i =>
      let back (t : Nat) := if t ≤ off && C.entry ≤ t && (C.calls t).isNone then [(t, off)] else []
      let next := off + i.size
      let (l, b) := match i.flow with
        | .next => ([next], [])
        | .jump t => ((if i.body.isEmpty then [] else [next]) ++
          if (C.calls t).isSome then [] else [t], back t)
        | .branch _ t => ([next, t], back t)
        | .goto a => match Exp.choice a with
          | some (_, t, e) => ([t, e], back t ++ back e)
          | none => ([], [])
      reach C n (l ++ todo) (off::seen) (b ++ found)

/-- The targets of the jumps back from which the program can come to that jump again. -/
def heads (C : Cfg) : List Nat :=
  ((reach C 100000 [C.entry] [] []).2.filterMap fun (t, off) =>
    if (reach C 100000 [t] [] []).1.contains off then some t else none).eraseDups

def exits : Prog → List Exit
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k => exits k
  | .test _ y n => exits y ++ exits n
  | .stop e => [e]
  | _ => []

abbrev Var := Nat × Tag × Nat

def joinTag (a b : Tag) : Option Tag := if a.le b then some b else if b.le a then some a else none

/-- Places with a value that is fixed, or that changes. -/
abbrev Known := List (Nat × (Var ⊕ (Nat × Val)))

def known (r : Nat) (v : SV) : Nat × (Var ⊕ (Nat × Val)) :=
  (r, if v.tag = .word && v.val.old then .inr (r, v.val) else .inl (r, v.tag, v.bits))

def joinKnown (a b : Known) : Known := a.filterMap fun (r, x) =>
  match x, b.lookup r with
  | _, none => none
  | .inr (_, v), some (.inr (_, w)) => some (r, if v = w then .inr (r, v) else .inl (r, .word, 64))
  | .inl (_, t, n), some (.inr _) | .inr _, some (.inl (_, t, n)) =>
    (joinTag t .word).map fun t => (r, .inl (r, t, max n 64))
  | .inl (_, t, n), some (.inl (_, u, m)) => (joinTag t u).map fun t => (r, .inl (r, t, max n m))

def ofExit (C : Cfg) (e : Exit) : Known × Known :=
  let offs := (e.mem.filterMap fun w => match w.addr with
    | .plus i o => if i = C.sp then some o else none
    | .node i => if i = C.sp then some 0 else none
    | _ => none).eraseDups
  (e.regs.map fun (r, v) => known r v,
    offs.filterMap fun o => match slotAt C o 8 e.mem, slotAt C o 4 e.mem with
      -- A word of at most 32 bits would get only 4 bytes.
      | some v, _ =>
        some (known o (if v.tag = .word then { v with bits := max v.bits 33 } else v))
      -- A slot of 4 bytes has the tag `half` or `s`.
      | none, some v => some (o, .inl (o, if v.tag = .s then .s else .half, v.bits))
      | none, none => none)

def toHead (k : Known × Known) : Head where
  vars := k.1.filterMap fun (_, x) => x.getLeft?
  slots := k.2.filterMap fun (_, x) => x.getLeft?
  regs := k.1.filterMap fun (_, x) => x.getRight?
  saved := k.2.filterMap fun (_, x) => x.getRight?

def ofHead (h : Head) : Known × Known :=
  (h.vars.map (fun v => (v.1, .inl v)) ++ h.regs.map (fun v => (v.1, .inr v)),
    h.slots.map (fun v => (v.1, .inl v)) ++ h.saved.map fun v => (v.1, .inr v))

def sortHead (h : Head) : Head where
  vars := h.vars.mergeSort fun a b => a.1 ≤ b.1
  slots := h.slots.mergeSort fun a b => a.1 ≤ b.1
  regs := h.regs.mergeSort fun a b => a.1 ≤ b.1
  saved := h.saved.mergeSort fun a b => a.1 ≤ b.1

def meet (C : Cfg) (H : Heads) (p : Prog) : Heads :=
  (exits p).foldl (init := H) fun H e => match e.pc with
    | .image off =>
      let new := ofExit C e
      match H.find off with
      | none => H ++ [(off, sortHead (toHead new))]
      | some h =>
        let old := ofHead h
        let j := sortHead (toHead (joinKnown old.1 new.1, joinKnown old.2 new.2))
        H.map fun d => if d.1 = off then (off, j) else d
    | _ => H

def bads : Prog → List Nat
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k => bads k
  | .test _ y n => bads y ++ bads n
  | .fail off => [off]
  | _ => []

/-- The state at the start of the function. -/
def first (C : Cfg) (tags : List (Nat × Tag)) : St :=
  ⟨startOf C.depth tags 112, match C.link with
    | some _ => []
    | none => [⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩], 128⟩

/-- What holds at the heads, from a finite number of rounds. -/
def infer (C : Cfg) (c : Call) (offs : List Nat) (fuel : Nat) : Heads :=
  let start := meet C [] (scout C offs fuel C.entry (first C c.args))
  let round (H : Heads) := H.foldl (init := H) fun H d =>
    match H.find d.1 with
    | some h => meet C H (scout C offs fuel d.1 (h.state C))
    | none => H
  let rec go : Nat → Heads → Heads
    | 0, H => H
    | n+1, H => let H' := round H; if H' = H then H else go n H'
  go 30 start

/-- No end is `.fail`. -/
def ends : Prog → Bool
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k => ends k
  | .test _ y n => ends y && ends n
  | .stop _ | .quit => true
  | .fail _ => false

/-- Whether the executor gets from each head to a head or to the return. -/
def works (C : Cfg) (c : Call) (H : Heads) (fuel : Nat) : Bool :=
  let C := { C with cut := H.cut }
  let good (p : Prog) := ends p && p.all (Exit.goes C H c)
  good (C.prog c.args fuel) && H.all fun d => good (run C fuel d.1 (d.2.state C))

/-- A place at the head `off`, or at all heads. -/
structure Place where
  off : Option Nat
  slot : Bool
  id : Nat
  deriving BEq

def without (l : List Place) (H : Heads) : Heads := H.map fun (off, h) =>
  let gone (slot : Bool) (r : Nat) := l.any fun p =>
    p.slot = slot && p.id = r && (p.off = none || p.off = some off)
  (off, { vars := h.vars.filter fun v => !gone false v.1
          slots := h.slots.filter fun v => !gone true v.1
          regs := h.regs.filter fun v => !gone false v.1
          saved := h.saved.filter fun v => !gone true v.1 })

/-- How often a program reads something unknown, or memory that it has not written before. -/
def unknowns : Prog → Nat
  | .bind _ (.load ..) k => unknowns k + 1
  | .bind _ _ k | .need _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k => unknowns k
  | .any _ none k => unknowns k + 1
  | .any _ _ k => unknowns k
  | .test _ y n => unknowns y + unknowns n
  | _ => 0

/-- The unknown values that the programs of these heads read, if the heads work. -/
def cost (C : Cfg) (c : Call) (H : Heads) (fuel : Nat) : Option Nat :=
  let C := { C with cut := H.cut }
  let l := C.prog c.args fuel :: H.map fun d => run C fuel d.1 (d.2.state C)
  if l.all fun p => ends p && p.all (Exit.goes C H c) then some (l.map unknowns).sum else none

/-- Drop what can go from `l`: all of it, or the parts of each half. -/
def reduce (good : Heads → Bool) : Nat → List Place → Heads → Heads
  | 0, _, H => H
  | _, [], H => H
  | n+1, l, H =>
    let H' := without l H
    if good H' then H' else
    if l.length ≤ 1 then H else
    let k := l.length / 2
    reduce good n (l.drop k) (reduce good n (l.take k) H)

/-- Drop the places that nothing reads, first at all heads together. -/
def prune (C : Cfg) (c : Call) (H : Heads) (fuel : Nat) : Heads :=
  match cost C c H fuel with
  | none => H
  | some m =>
    let good (H : Heads) := match cost C c H fuel with
      | some k => Nat.ble k m
      | none => false
    let places (off : Option Nat) (h : Head) : List Place :=
      (h.regs.map fun v => ⟨off, false, v.1⟩) ++ (h.vars.map fun v => ⟨off, false, v.1⟩) ++
      (h.saved.map fun v => ⟨off, true, v.1⟩) ++ h.slots.map fun v => ⟨off, true, v.1⟩
    let H := reduce good 12 (H.flatMap fun d => places none d.2).eraseDups H
    if H.length ≤ 1 then H else
    H.foldl (init := H) fun H d => reduce good 12 (places (some d.1) d.2) H

open Diag in
/-- Why an end is neither at a head nor the return of the function. -/
def why (C : Cfg) (H : Heads) (c : Call) (e : Exit) : List String :=
  let var (what : String) (g : Nat → Option SV) (p : Var) : List String :=
    if fitsVar g p then [] else [s!"{what} {p.1}: " ++ match g p.1 with
      | none => "unknown"
      | some v => s!"{showVal v.val} has the relation {op v.tag} and {v.bits} bits"]
  let val (what : String) (g : Nat → Option SV) (p : Nat × Val) : List String :=
    if fitsVal g p then [] else [s!"{what} {p.1}: it must be {showVal p.2}, and it is " ++
      match g p.1 with
      | none => "unknown"
      | some v => showVal v.val]
  match e.pc with
  | .image off => match H.find off with
    | none => [s!"an end at {hex off}, which is no head"]
    | some h =>
      let l := h.vars.flatMap (var "register" (look e.regs)) ++
        (h.slots.flatMap fun p => var "slot" (fun o => slotAt C o (p.2.1.size p.2.2) e.mem) p) ++
        h.regs.flatMap (val "register" (look e.regs)) ++
        h.saved.flatMap (val "slot" fun o => slotAt C o 8 e.mem) ++
        (e.mem.filter fun w => !(C.quiet w)).map fun w =>
          s!"a write of {w.n} bytes at {showVal w.addr}, which is not in the frame of {C.frame}"
      l.map fun s => s!"at the head {hex off}: {s}"
  | _ => if e.returns C c then [] else [s!"an end at {showVal e.pc} is not the return: {
      Diag.why C c (.stop e)}"]

/-- All reasons why `works` is false. -/
def report (C : Cfg) (c : Call) (H : Heads) (fuel : Nat) : String :=
  let one (name : String) (p : Prog) : List String :=
    ((bads p).eraseDups.map fun off => s!"{name}: the executor stops at {Diag.hex off}" ++
      (if off = 0 then ", for example at an end with an unknown register" else "")) ++
    ((exits p).flatMap fun e => (why C H c e).map fun s => s!"{name}: {s}").eraseDups
  "\n".intercalate (one "from the start" (C.prog c.args fuel) ++
    H.flatMap fun d => one s!"from {Diag.hex d.1}" (run C fuel d.1 (d.2.state C)))

/-- The parts with `, ` between them, in lines of at most 100 characters, after `n` characters. -/
def wrap (n : Nat) : List String → String
  | [] => "]"
  | [a] => a ++ "]"
  | a::b::l =>
    let m := n + a.length + 2
    if m + b.length + 6 > 100 then a ++ ",\n      " ++ wrap 6 (b::l) else a ++ ", " ++ wrap m (b::l)

open Diag in
/-- `H` as a term, without the fixed values if `short`. -/
def showHeads (H : Heads) (short : Bool := false) : String :=
  let var (p : Var) := s!"({num' p.1}, .{op p.2.1}, {p.2.2})"
  let val (p : Nat × Val) := s!"({num' p.1}, " ++ (match p.2 with
    | .const n => s!".const {num' n}"
    | .image o => s!".image {hex o}"
    | .node i => s!".node {i}"
    | .plus i o => s!".plus {i} {num' o}"
    | .mix i o => s!".mix {i} {hex o}") ++ ")"
  let list (n : String) (l : List String) := s!"    {n} := [{wrap (n.length + 9) l}"
  let some' (n : String) (l : List String) := if l.isEmpty || short then [] else [list n l]
  "[" ++ ",\n  ".intercalate (H.map fun d => s!"({hex d.1}, \{\n" ++ "\n".intercalate (
    [list "vars" (d.2.vars.map var)] ++ some' "slots" (d.2.slots.map var) ++
    some' "regs" (d.2.regs.map val) ++ some' "saved" (d.2.saved.map val)) ++ " })") ++ "]"
where num' (n : Nat) : String := if n < 1000 then toString n else
  if 2^64 - 100000 < n then s!"(2^64 - {2^64 - n})" else hex n

/-- The functions that are called and stand in no list. -/
def missing (C : Cfg) : List Nat :=
  ((reach C 100000 [C.entry] [] []).1.filterMap fun off => match C.insn off with
    | some ⟨_, _::_, .jump t⟩ => if (C.calls t).isNone then some t else none
    | _ => none).eraseDups

/-- The text of `loop_heads`. -/
def find (C : Cfg) (c : Call) (offs : List Nat) (fuel : Nat) : String :=
  let C := dropCut C
  let offs := if offs.isEmpty then heads C else offs
  let calls := missing C
  let note := if calls.isEmpty then "" else
    s!"it calls {", ".intercalate (calls.map Diag.hex)}, and the list of functions has no contract \
      for this\n"
  if offs.isEmpty then s!"{note}no loop" else
  let H := infer C c offs fuel
  let C := { C with cut := H.cut }
  if works C c H fuel then note ++ showHeads (prune C c H fuel)
  else s!"{note}these heads do not work, here without the fixed values:\n{showHeads H true}\n{
    report C c H fuel}"

end Loops

/-! ## The commands -/

deriving instance Lean.ToExpr for Head

section
open Lean Meta Elab Command Term

def elabAs (type : Expr) (s : Syntax) : TermElabM Expr := do
  let e ← elabTermEnsuringType s type
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- `cfg` with the cut as another argument. `X64.cfg l` has a default value there. -/
def withCut (s : Term) : TermElabM Term := match s with
  | `(($f:ident $as*)) => `(fun c cut => $f $as* c cut)
  | _ => return s

def cutT : MetaM Expr := do
  mkArrow (Lean.mkConst ``Nat) (mkApp (Lean.mkConst ``Option [0])
    (mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Nat)))

/-- `loop_heads cfg call [offsets] fuel` prints the heads for `lift_loops`. With `[]` it takes the
targets of all jumps back. It is for the time of writing a proof. -/
elab "loop_heads " cfg:term:max ppSpace call:term:max ppSpace offs:term:max ppSpace fuel:num :
    command => liftTermElabM do
  let cfgT := Lean.mkConst ``Cfg
  let callT := Lean.mkConst ``Call
  let c ← elabAs callT call
  let f ← elabAs (← mkArrow callT (← mkArrow (← cutT) cfgT)) (← withCut ⟨cfg⟩)
  let l ← elabAs (mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Nat)) offs
  let none' ← elabAs (← cutT) (← `(fun _ => none))
  let s ← evalAs String (Lean.mkConst ``String) (mkApp4 (Lean.mkConst ``Loops.find)
    (← plainCallees (mkApp2 f c none').headBeta) c l (mkRawNatLit fuel.getNat))
  logInfo s

/-- `lift_loops F cfg call heads fuel` runs the executor from the start and from the heads. It adds
`F.call`, `F.heads`, `F.cfg`, `F.prog`, `F.pieces`, and `F.lifted`, which the kernel checks. -/
elab "lift_loops " id:ident ppSpace cfg:term:max ppSpace call:term:max ppSpace heads:term:max
    ppSpace fuel:num : command => liftTermElabM do
  let base := (← getCurrNamespace) ++ id.getId
  let define (n : Name) (type e : Expr) (compile : Bool) : TermElabM Expr := do
    let d := .defnDecl {
      name := base ++ n, levelParams := [], type, value := e, hints := .abbrev, safety := .safe }
    if compile then addAndCompile d else addDecl d
    setReducibleAttribute (base ++ n)
    return Lean.mkConst (base ++ n)
  let cfgT := Lean.mkConst ``Cfg
  let callT := Lean.mkConst ``Call
  let progT := Lean.mkConst ``Prog
  let headsT := Lean.mkConst ``Heads
  let fuelE := mkRawNatLit fuel.getNat
  let d ← define `call callT (← elabAs callT call) true
  let H ← define `heads headsT (← elabAs headsT heads) true
  let f ← elabAs (← mkArrow callT (← mkArrow (← cutT) cfgT)) (← withCut ⟨cfg⟩)
  let c := (mkApp2 f d (mkApp (Lean.mkConst ``Heads.cut) H)).headBeta
  let plain ← plainCallees c
  let c ← if plain == c then define `cfg cfgT c true else do
    let run ← define `cfgRun cfgT plain true
    let c ← define `cfg cfgT c false
    Lean.setImplementedBy c.constName! run.constName!
    pure c
  unless ← evalAs Bool (Lean.mkConst ``Bool) (mkApp4 (Lean.mkConst ``Loops.works) c d H fuelE) do
    let s ← evalAs String (Lean.mkConst ``String)
      (mkApp4 (Lean.mkConst ``Loops.report) c d H fuelE)
    throwError "the heads do not work{indentD s}"
  let goes (q : Expr) := mkApp2 (Lean.mkConst ``Prog.all)
    (mkApp3 (Lean.mkConst ``Exit.goes) c H d) q
  let tt := Lean.mkConst ``Bool.true
  let thm (n : Name) (l r : Expr) : TermElabM Expr := do
    addRfl (base ++ n) l r
    return Lean.mkConst (base ++ n)
  let start := mkApp3 (Lean.mkConst ``Cfg.prog) c (mkApp (Lean.mkConst ``Call.args) d) fuelE
  let q ← define `prog progT (literal (← evalAs Prog progT start)) false
  let eStart ← thm `prog_eq start q
  let eGoes ← thm `prog_goes (goes q) tt
  let hs ← evalAs Heads headsT H
  let pieceT := Lean.mkConst ``Piece
  let mut pieces : Array (Expr × Expr) := #[]
  for (h, i) in hs.zipIdx 1 do
    let hE := mkApp2 (Lean.mkConst ``Head.state) c (toExpr h.2)
    let run := mkApp4 (Lean.mkConst ``run) c fuelE (mkRawNatLit h.1) hE
    let q ← define (.mkSimple s!"prog{i}") progT (literal (← evalAs Prog progT run)) false
    let e ← thm (.mkSimple s!"prog{i}_eq") run q
    let g ← thm (.mkSimple s!"prog{i}_goes") (goes q) tt
    pieces := pieces.push (mkApp3 (Lean.mkConst ``Piece.mk) (mkRawNatLit h.1) (toExpr h.2) q,
      ← mkAppM ``And.intro #[e, g])
  let S ← define `pieces (mkApp (Lean.mkConst ``List [0]) pieceT)
    (← mkListLit pieceT (pieces.toList.map (·.1))) false
  let type := mkAppN (Lean.mkConst ``Lifted) #[c, fuelE, d, H, q, S]
  let steps ← withLocalDeclD `s pieceT fun s => do
    let q := mkApp (Lean.mkConst ``Piece.prog) s
    let run := mkApp4 (Lean.mkConst ``run) c fuelE (mkApp (Lean.mkConst ``Piece.off) s)
      (mkApp2 (Lean.mkConst ``Head.state) c (mkApp (Lean.mkConst ``Piece.head) s))
    mkLambdaFVars #[s] (mkAnd (← mkEq run q) (← mkEq (goes q) tt))
  let init := (← mkListLit pieceT [], mkApp (Lean.mkConst ``EachPiece.nil) steps)
  let (_, each) ← pieces.foldrM (init := init) fun (s, h) (l, r) => do
    return (← mkAppM ``List.cons #[s, l],
      mkAppN (Lean.mkConst ``EachPiece.cons) #[steps, s, l, h, r])
  let refl (e : Expr) := mkEqRefl e
  let value := mkAppN (Lean.mkConst ``Lifted.mk) #[c, fuelE, d, H, q, S, eStart, ← refl tt, eGoes,
    ← refl H, ← refl tt, each]
  addDecl <| .thmDecl { name := base ++ `lifted, levelParams := [], type, value }

end

end AsIf.Machine.Sym

namespace AsIf.Machine

open Sym AsIf.Math64

theorem X64.fn₀_of_loops {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {H : Heads} {p : Prog} {S : List Piece} (L : Lifted (cfg l c.call H.cut) fuel c.call H p S)
    (calls : ∀ d ∈ l, Fn₀ E Ab d) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args (I args))
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args → ∀ vs, vs.length = s.head.size →
      I args s.off vs → s.prog.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S) :
    Fn₀ E Ab c :=
  implements_loops L I μ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) start step

theorem X64.fn_of_loops {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {H : Heads} {p : Prog} {S : List Piece} (L : Lifted (cfg l c.call H.cut) fuel c.call H p S)
    (calls : ∀ d ∈ l, Fn E Ab d) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args (I args))
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args → ∀ vs, vs.length = s.head.size →
      I args s.off vs → s.prog.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S) : Fn E Ab c :=
  fun m f a y => implements_loops L I μ List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls fun d hd => calls d hd m f a y) start step

theorem A64.fn₀_of_loops {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {H : Heads} {p : Prog} {S : List Piece} (L : Lifted (cfg l c.call H.cut) fuel c.call H p S)
    (calls : ∀ d ∈ l, Fn₀ E Ab d) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args (I args))
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args → ∀ vs, vs.length = s.head.size →
      I args s.off vs → s.prog.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S) :
    Fn₀ E Ab c :=
  implements_loops L I μ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) start step

theorem A64.fn_of_loops {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {H : Heads} {p : Prog} {S : List Piece} (L : Lifted (cfg l c.call H.cut) fuel c.call H p S)
    (calls : ∀ d ∈ l, Fn E Ab d) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args (I args))
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args → ∀ vs, vs.length = s.head.size →
      I args s.off vs → s.prog.wp X (Meets (cfg l c.call H.cut) H X.base c.call c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S) : Fn E Ab c :=
  fun m f a y => implements_loops L I μ List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls fun d hd => calls d hd m f a y) start step

end AsIf.Machine
