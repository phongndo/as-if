import AsIf.Machine.Strip
import AsIf.Machine.Link32

/-!
A loop with a constant number of rounds that tests the same condition in each round has `2^n` paths
in the symbolic executor, and two in the machine. `prune` leaves out the paths that take two tests
of the same value in different ways. `prune_wp` says that what is left suffices.

`short_program F cfg call fuel` is `lift_program` with this pass: `F.prog` is the short program,
`F.prog_eq` says so, and `F.checks` is about the short one too. `X64.fn32_short` and
`A64.fn32_short` take them in place of the theorems of `lift_program`.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

/-- The definitions, and the tests on the way with their results. -/
structure Seen where
  facts : Facts
  tests : List (Val × Bool)

def Val.beq : Val → Val → Bool
  | .const a, .const b | .image a, .image b | .node a, .node b => Nat.beq a b
  | .plus i a, .plus j b | .mix i a, .mix j b => Nat.beq i j && Nat.beq a b
  | _, _ => false

/-- The same operation, with operands that `r` relates. -/
def Node.twin (r : Val → Val → Bool) : Node → Node → Bool
  | .un o a, .un p b => decide (o = p) && r a b
  | .bi o a b, .bi p c d => decide (o = p) && (r a c && r b d)
  | .tr o a b c, .tr p d e f => decide (o = p) && (r a d && (r b e && r c f))
  | _, _ => false

/-- The same value by the definitions `D`, up to this depth. -/
def Val.twin (D : Map Node) : Nat → Val → Val → Bool
  | 0, a, b => a.beq b
  | n+1, a, b => a.beq b || match a, b with
    | .node i, .node j => match D.get i, D.get j with
      | some x, some y => x.twin (Val.twin D n) y
      | _, _ => false
    | _, _ => false

/-- The result of a test of `c`, if the list has a test of the same value. -/
def Seen.find (D : Map Node) (c : Val) : List (Val × Bool) → Option Bool
  | [] => none
  | (d, t)::l => cond (Val.twin D 8 c d) (some t) (find D c l)

/-- A test of `c` with the result `t`. The value `a = 0` is one if and only if `a` is zero. -/
def Seen.root (D : Map Node) (c : Val) (t : Bool) : Val × Bool :=
  match c with
  | .node i => match D.get i with
    | some (.bi .eq a (.const 0)) => (a, !t)
    | _ => (c, t)
  | _ => (c, t)

namespace Seen

/-- The result of a test of `c`, if it is known. -/
def known (S : Seen) (c : Val) : Option Bool :=
  match root S.facts.defs c true with
  | (d, t) => match find S.facts.defs d S.tests with
    | some u => some (Nat.beq (cond t 1 0) (cond u 1 0))
    | none => none

def learn (S : Seen) (c : Val) (t : Bool) : Seen :=
  cond (c.lt S.facts.next) { S with tests := root S.facts.defs c t :: S.tests } S

def set (S : Seen) (i : Nat) (nd : Option Node) : Seen :=
  ⟨S.facts.set i .any nd, cond (Nat.ble S.facts.next i) S.tests []⟩

def start : Seen := ⟨⟨Map.empty 9, Map.empty 9, 128⟩, []⟩

end Seen

def prune (S : Seen) : Prog → Prog
  | .bind i nd k => .bind i nd (prune (S.set i (some nd)) k)
  | .need p k => .need p (prune S k)
  | .test c yes no => match S.known c with
    | some true => prune S yes
    | some false => prune S no
    | none => .test c (prune (S.learn c true) yes) (prune (S.learn c false) no)
  | .any i r k => .any i r (prune (S.set i none) k)
  | .peek i n a k => .peek i n a k
  | .put n a v k => .put n a v k
  | .heap g l i r k => .heap g l i r k
  | .stop e => .stop e
  | .quit => .quit
  | .fail off => .fail off

/-! ### Soundness -/

variable {X : Ctx} {ρ : Defs} {S : Seen}

theorem Val.eq_of_beq : ∀ {a b : Val}, a.beq b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first
    | exact Bool.noConfusion h
    | exact congrArg _ (Nat.eq_of_beq_eq_true h)
    | (have h := (Bool.and_eq_true _ _ ▸ h : _ ∧ _)
       rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2])

theorem Node.eval_twin {r : Val → Val → Bool}
    (h : ∀ a b, r a b = true → a.eval X.base ρ = b.eval X.base ρ) {x y : Node}
    (e : x.twin r y = true) : x.eval X ρ = y.eval X ρ := by
  unfold Node.twin at e
  split at e
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    unfold Node.eval; rw [e.1]; simp only [h _ _ e.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    unfold Node.eval; rw [e.1]; simp only [h _ _ e.2.1, h _ _ e.2.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    unfold Node.eval; rw [e.1]; simp only [h _ _ e.2.1, h _ _ e.2.2.1, h _ _ e.2.2.2]
  · exact Bool.noConfusion e

theorem Val.eval_twin {F : Facts} (h : F.Ok X ρ) : ∀ (n : Nat) (a b : Val),
    Val.twin F.defs n a b = true → a.eval X.base ρ = b.eval X.base ρ
  | 0, _, _, e => by rw [Val.eq_of_beq e]
  | n+1, a, b, e => by
    unfold Val.twin at e
    rcases (Bool.or_eq_true _ _ ▸ e : _ ∨ _) with e | e
    · rw [Val.eq_of_beq e]
    split at e
    · split at e
      · rename_i i j _ _ _ x y ex ey
        show ρ i = ρ j
        rw [(h.defs ex).2.2, (h.defs ey).2.2]
        exact Node.eval_twin (eval_twin h n) e
      · exact Bool.noConfusion e
    · exact Bool.noConfusion e

/-- The value `c` is not zero if `t`, and zero if not. -/
def Went (X : Ctx) (ρ : Defs) (p : Val × Bool) : Prop := (p.1.eval X.base ρ == 0#64) = !p.2

theorem Went.root {F : Facts} (h : F.Ok X ρ) (c : Val) (t : Bool) :
    Went X ρ (Seen.root F.defs c t) ↔ Went X ρ (c, t) := by
  unfold Seen.root
  split
  · split
    · rename_i i _ a e
      have e : ρ i = _ := (h.defs e).2.2
      unfold Went
      show (a.eval X.base ρ == 0#64) = !!t ↔ (ρ i == 0#64) = !t
      rw [e]
      show _ ↔ (bit64 (a.eval X.base ρ == 0#64) == 0#64) = !t
      cases a.eval X.base ρ == 0#64 <;> cases t <;> decide
    · exact Iff.rfl
  · exact Iff.rfl

structure Seen.Ok (X : Ctx) (ρ : Defs) (S : Seen) : Prop where
  facts : S.facts.Ok X ρ
  tests : ∀ p ∈ S.tests, p.1.lt S.facts.next = true ∧ Went X ρ p

theorem Seen.start_ok : start.Ok X ρ where
  facts := {
    ranges := fun e => by unfold start at e; rw [Map.get_empty] at e; cases e
    defs := fun e => by unfold start at e; rw [Map.get_empty] at e; cases e }
  tests _ m := nomatch m

theorem Seen.Ok.find (h : S.Ok X ρ) {c : Val} {t : Bool} :
    ∀ {l : List (Val × Bool)}, (∀ p ∈ l, Went X ρ p) → Seen.find S.facts.defs c l = some t →
      Went X ρ (c, t)
  | [], _, e => nomatch e
  | (d, u)::l, w, e => by
    unfold Seen.find at e
    cases k : Val.twin S.facts.defs 8 c d with
    | true =>
      rw [k] at e
      cases e
      have := w _ List.mem_cons_self
      unfold Went at this ⊢
      rw [show c.eval X.base ρ = d.eval X.base ρ from Val.eval_twin h.facts 8 c d k]
      exact this
    | false =>
      rw [k] at e
      exact Seen.Ok.find h (fun p m => w p (List.mem_cons_of_mem _ m)) e

theorem Seen.Ok.known (h : S.Ok X ρ) {c : Val} {t : Bool} (e : S.known c = some t) :
    Went X ρ (c, t) := by
  unfold Seen.known at e
  have r := fun u => Went.root h.facts c u
  generalize g : Seen.root S.facts.defs c true = p at e
  obtain ⟨d, v⟩ := p
  dsimp only at e
  split at e
  · rename_i u f
    have f := h.find (fun p m => (h.tests p m).2) f
    have r := r true
    rw [g] at r
    unfold Went at f r ⊢
    dsimp only at f r ⊢
    cases e
    rw [f] at r
    generalize (c.eval X.base ρ == 0#64) = z at r ⊢
    revert r
    cases u <;> cases v <;> cases z <;> decide
  · cases e

theorem Seen.root_lt {F : Facts} (h : F.Ok X ρ) (c : Val) (t : Bool)
    (l : c.lt F.next = true) : (Seen.root F.defs c t).1.lt F.next = true := by
  unfold Seen.root
  split
  · split
    · rename_i e
      exact (Bool.and_eq_true _ _ ▸ (h.defs e).1 : _ ∧ _).1
    · exact l
  · exact l

theorem Seen.Ok.learn (h : S.Ok X ρ) {c : Val} {t : Bool} (w : Went X ρ (c, t)) :
    (S.learn c t).Ok X ρ := by
  unfold Seen.learn
  cases l : c.lt S.facts.next with
  | false => exact h
  | true =>
    refine ⟨h.facts, fun p m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨Seen.root_lt h.facts c t l, (Went.root h.facts c t).mpr w⟩
    · exact h.tests p m

theorem Seen.Ok.set (h : S.Ok X ρ) {i : Nat} {nd : Option Node} {x : W64}
    (e : ∀ n, nd = some n → x = n.eval X ρ) : (S.set i nd).Ok X (ρ.set i x) := by
  have f : (S.facts.set i .any nd).Ok X (ρ.set i x) := h.facts.set trivial e
  refine ⟨f, fun p m => ?_⟩
  change p ∈ cond (Nat.ble S.facts.next i) S.tests [] at m
  cases l : Nat.ble S.facts.next i with
  | false => rw [l] at m; cases m
  | true =>
    rw [l] at m
    have ⟨a, b⟩ := h.tests p m
    have le := Nat.ble_eq.mp l
    have n : (S.facts.set i .any nd).next = i+1 := by
      unfold Facts.set; rw [l]; cases nd <;> rfl
    refine ⟨?_, ?_⟩
    · show p.1.lt (S.facts.set i .any nd).next = true
      rw [n]
      exact Val.lt_mono (Nat.le_succ_of_le le) _ a
    · unfold Went at b ⊢
      rw [Val.eval_set le _ a]
      exact b

theorem prune_wp {Q : Exit → Defs → Prop} : ∀ (p : Prog) {S : Seen} {ρ : Defs}, S.Ok X ρ →
    (prune S p).wp X Q ρ → p.wp X Q ρ
  | .bind i nd p, S, ρ, h, w =>
    prune_wp p (h.set fun n e => by rw [← Option.some.inj e]) w
  | .need n p, S, ρ, h, w => ⟨w.1, prune_wp p h w.2⟩
  | .test c yes no, S, ρ, h, w => by
    unfold prune at w
    unfold Prog.wp
    split at w
    · rename_i k
      rw [show (c.eval X.base ρ == 0#64) = false from h.known k]
      exact prune_wp yes h w
    · rename_i k
      rw [show (c.eval X.base ρ == 0#64) = true from h.known k]
      exact prune_wp no h w
    · unfold Prog.wp at w
      cases e : (c.eval X.base ρ == 0#64) with
      | true =>
        rw [e] at w
        exact prune_wp no (h.learn (t := false) e) w
      | false =>
        rw [e] at w
        exact prune_wp yes (h.learn (t := true) e) w
  | .any i r p, S, ρ, h, w => fun b fits =>
    prune_wp p (h.set (nd := none) (x := b) fun _ e => nomatch e) (w b fits)
  | .stop _, _, _, _, w | .quit, _, _, _, w | .fail _, _, _, _, w => w
  | .peek .., _, _, _, w | .put .., _, _, _, w | .heap .., _, _, _, w => False.elim w

/-! ### Functions -/

section
variable {C : Cfg} {E : Env}

theorem Prog.all_ends {f : Exit → Bool} {Q : Exit → Defs → Prop} : ∀ {p : Prog} {ρ : Defs},
    p.all f = true → p.wp X Q ρ → p.wp X (fun e ρ => f e = true ∧ Q e ρ) ρ
  | .bind _ _ k, _, a, h => all_ends (p := k) a h
  | .need _ k, _, a, h => ⟨h.1, all_ends (p := k) a h.2⟩
  | .any _ _ k, _, a, h => fun b g => all_ends (p := k) a (h b g)
  | .test c y n, ρ, a, h => by
    simp only [Prog.all, Bool.and_eq_true] at a
    unfold Prog.wp at h ⊢
    cases z : c.eval X.base ρ == 0#64 with
    | true => rw [z] at h; exact all_ends (p := n) a.2 h
    | false => rw [z] at h; exact all_ends (p := y) a.1 h
  | .stop _, _, a, h => ⟨a, h⟩
  | .quit, _, _, _ => trivial
  | .fail _, _, _, h | .peek .., _, _, h | .put .., _, _, h | .heap .., _, _, h => h.elim

-- else the unifier computes the 112 registers
attribute [local irreducible] startOf in
/-- `transforms` without the condition that all ends of the program return: the proof about the
program shows it for the ends that it reaches. -/
theorem transforms_ends {c : Call} {fuel : Nat} {p : Prog} {P : List Chunk} {Ab : State → Prop}
    {S : Specs} {pre : List W64 → Heap → Prop} {post : List W64 → Heap → List W64 → Heap → Prop}
    (hp : C.prog c.args fuel = p) (ch : Checked C c) (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Keeps C.abi P E Ab S (E.base + BitVec.ofNat 64 off) d)
    (imports : Imported C P E Ab S)
    (h : ∀ X K args regs ret, X.base = E.base → X.rom = C.rom → X.specs = S →
      args.length = c.args.length → pre args K →
      p.wpH X (fun K' e ρ => Exit.returns C c e = true ∧ Makes X.base c (post args K) K' e ρ) K
        (Defs.start regs ret c.args args)) :
    Transforms C.abi P E Ab (E.base + BitVec.ofNat 64 C.entry) c pre post := by
  intro s args R K pc ready ha heap hpre
  let X : HCtx :=
    ⟨⟨E.base, s.mem, R.rd, R.wr, s.ctl, C.rom, S.fn, S.pre⟩, S.hpre, S.hpost, R.live⟩
  have slots := imports.links (X := X) (s := s) (args := args) (ret := C.abi.back s) ch rfl
    ready.program
  have st := ch.starts (s := s) args fun r lt => imports.regs (E := E) lt
  have inv := ch.inv (X := X) ready heap rfl rfl rfl rfl code rom st (fun p m => (slots p m).1)
    (fun r lt => Defs.start_same (by omega) (imports.regs lt) ha)
    fun r v e => start_get (d := C.depth) (Nat.le_refl _) e
  have w := h X K args (C.regs E s) (C.abi.back s) rfl rfl rfl (args_length ha) hpre
  rw [← hp, prog_eq] at w
  refine (run_sound (P := P) (Ab := Ab) (Links.mk (X := X) ready.program calls
    fun p m => (slots p m).2) inv pc w).mono fun t o => ?_
  rcases o with ab | ⟨K', e, ρ', m, ⟨ret, vs, len, good, hpost⟩, g, ends⟩
  · exact .inl ab
  refine .inr ⟨vs, K', ch.returned (X := X) rfl rfl st g.2 ends ret, ends.heap, len, ?_, hpost⟩
  simp only [Exit.returns, Bool.and_eq_true] at ret
  exact good_results ends.regs ret.2 good

/-- `implements` for the program that `prune` leaves. -/
theorem implements_short {c : Call} {fuel : Nat} {q : Prog} {P : List Chunk} {Ab : State → Prop}
    {cpre : Nat → List W64 → Prop} {fn : Nat → Nat → List W64 → W64} {pre : List W64 → Prop}
    {f : Nat → List W64 → W64} (hp : prune Seen.start (C.prog c.args fuel) = q)
    (hc : C.checks c q = true) (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (h : ∀ X args regs ret, X.rom = C.rom → X.fn = fn → X.pre = cpre →
      args.length = c.args.length → pre args →
      q.wp X (Good X.base c f args) (Defs.start regs ret c.args args)) :
    Implements C.abi P E Ab C.entry c pre f :=
  have ⟨hc, no⟩ := Cfg.checks_shape hc
  have ⟨all, ch⟩ := Cfg.checked hc
  Transforms.implements <| transforms_ends rfl ch code rom (keeps_calls calls) (.none no)
    fun X K args regs ret _ hr hs len hpre => by
      have w := Prog.all_ends all
        (h X.toCtx args regs ret hr (congrArg Specs.fn hs) (congrArg Specs.pre hs) len hpre)
      rw [← hp] at w
      exact Prog.wpH_mono (fun _ _ _ g => ⟨g.2.1, g.2.2.makes g.1⟩)
        (Prog.wp_heap (h := K) (prune_wp _ Seen.start_ok w))

end

/-- What `short_program` evaluates. -/
def shortRun (C : Cfg) (c : Call) (fuel : Nat) : Prog := prune Seen.start (C.prog c.args fuel)

/-- Why the executor stops on the paths that `prune` leaves. -/
def shortWhy (C : Cfg) (c : Call) (fuel : Nat) : String :=
  Diag.reasons C (prune Seen.start (Diag.prog C c.args fuel))

open Lean Meta Elab Command Term in
/-- `short_program F cfg call fuel` is `lift_program F cfg call fuel` for the program that `prune`
makes. -/
elab "short_program " id:ident ppSpace cfg:term:max ppSpace call:term:max ppSpace fuel:num :
    command => liftTermElabM do
  let base := (← getCurrNamespace) ++ id.getId
  let define (n : Name) (type : Expr) (e : Expr) (compile : Bool) : TermElabM Expr := do
    let d := .defnDecl {
      name := base ++ n
      levelParams := []
      type
      value := e
      hints := .abbrev
      safety := .safe }
    if compile then addAndCompile d else addDecl d
    if compile then setReducibleAttribute (base ++ n)
    return Lean.mkConst (base ++ n)
  let term (t : Expr) (s : Syntax) : TermElabM Expr := do
    let e ← elabTermEnsuringType s t
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let callT := Lean.mkConst ``Call
  let progT := Lean.mkConst ``Prog
  let d ← define `call callT (← term callT call) true
  let c ← term (← mkArrow callT (Lean.mkConst ``Cfg)) cfg
  let c := (mkApp c d).headBeta
  let n := mkRawNatLit fuel.getNat
  let plain ← plainCallees c
  let p ← evalAs Prog progT (mkApp3 (Lean.mkConst ``shortRun) plain d n)
  if Diag.bad p then
    let s ← evalAs String (Lean.mkConst ``String) (mkApp3 (Lean.mkConst ``shortWhy) plain d n)
    throwError "the executor stops{indentD s}"
  let q ← define `prog progT (literal p) false
  let run := mkApp3 (Lean.mkConst ``Cfg.prog) c (mkApp (Lean.mkConst ``Call.args) d) n
  addRfl (base ++ `prog_eq) (mkApp2 (Lean.mkConst ``prune) (Lean.mkConst ``Seen.start) run) q
  addRfl (base ++ `checks) (mkApp3 (Lean.mkConst ``Cfg.checks) c d q) (Lean.mkConst ``Bool.true)

end AsIf.Machine.Sym

namespace AsIf.Machine
open Sym AsIf.Math64

/-- `fn32_of` for `short_program`. -/
theorem X64.fn32_short {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {q : Prog} (hp : prune Seen.start ((cfg32 l c.call).prog c.call.args fuel) = q)
    (hc : (cfg32 l c.call).checks c.call q = true)
    (calls : ∀ d ∈ l, Fn32 E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      q.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args))
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c := by
  refine Implements.of_halves lp lf ?_
  exact implements_short hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) h

/-- `fn32_of` for `short_program`. -/
theorem A64.fn32_short {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {q : Prog} (hp : prune Seen.start ((cfg32 l c.call).prog c.call.args fuel) = q)
    (hc : (cfg32 l c.call).checks c.call q = true)
    (calls : ∀ d ∈ l, Fn32 E Ab d)
    (h : ∀ X args regs ret, X.rom = rodata32 → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
      q.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args))
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c := by
  refine Implements.of_halves lp lf ?_
  exact implements_short hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) h

end AsIf.Machine
