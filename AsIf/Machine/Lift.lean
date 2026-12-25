import Lean
import AsIf.Machine.Attr
import AsIf.Machine.Function

/-!
Commands and tactics for the proofs about machine code.

`lift_program F cfg call fuel` runs the symbolic executor and adds
* `F.call`, `F.cfg := cfg call` and `F.prog`, the last one as a literal,
* `F.prog_eq : F.cfg.prog F.call.args fuel = F.prog`,
* `F.checks : F.cfg.checks F.call F.prog = true`.
The kernel evaluates both. If the executor fails, the error names the instruction and the registers.

`machine_goal [a, b]` replaces the last hypothesis of `Sym.implements` by a readable statement about
the arguments `a` and `b`, and `machine_split` makes one goal for each condition and each end.

This file only builds terms. The kernel checks every proof that it makes, so nothing here is trusted.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

/-- `if* b then G else H` is what is left to prove at a test. A structure and not `if`, because
some tactics evaluate the condition of an `if`, and that does not end for `x < 2^63`. -/
structure Branch (b : Bool) (G H : Prop) : Prop where
  yes : b = true → G
  no : b = false → H

@[inherit_doc Branch]
notation:lead "if* " b " then " G " else " H => Branch b G H

/-! ## The steps of a goal

The kernel compares each step with the program by computing. The definitions here say the same as
those of `Sem.lean`, but the kernel unfolds them before it looks into an operation, so it never
compares two different conditions. -/

abbrev Defs.put (ρ : Defs) (i : Nat) (v : W64) : Defs := fun j =>
  match Nat.beq j i with
  | true => v
  | false => ρ j

theorem Defs.put_eq (ρ : Defs) (i : Nat) (v : W64) : ρ.set i v = ρ.put i v :=
  funext fun j => by unfold set put; cases Nat.beq j i <;> rfl

abbrev Val.now (B : W64) (ρ : Defs) (a : Val) : W64 :=
  match a with
  | .const n => BitVec.ofNat 64 n
  | .image off => B + BitVec.ofNat 64 off
  | .node i => ρ i
  | .plus i off => ρ i + BitVec.ofNat 64 off
  | .mix i off => B + BitVec.ofNat 64 off + ρ i

theorem Val.now_eq (B : W64) (ρ : Defs) (a : Val) : a.eval B ρ = a.now B ρ := by cases a <;> rfl

abbrev Node.now (X : Ctx) (ρ : Defs) (nd : Node) : W64 :=
  match nd with
  | .un o a => o.eval (a.now X.base ρ)
  | .bi o a b => o.eval (a.now X.base ρ) (b.now X.base ρ)
  | .tr o a b c => o.eval (a.now X.base ρ) (b.now X.base ρ) (c.now X.base ρ)
  | .load n a => BitVec.ofNat 64 (X.mem.read (a.now X.base ρ).toNat n)
  | .rom n off i => X.rom.get n (BitVec.ofNat 64 off + ρ i)
  | .app g k l => X.fn g k (l.map (·.now X.base ρ))

theorem Node.now_eq (X : Ctx) (ρ : Defs) (nd : Node) : nd.eval X ρ = nd.now X ρ := by
  cases nd <;> simp only [Node.eval, Val.now_eq]

abbrev Need.now (X : Ctx) (ρ : Defs) (p : Need) : Prop :=
  match p with
  | .num64 a => isNaN64 (a.now X.base ρ) = false
  | .num32 a => isNaN32 (lo (a.now X.base ρ)) = false
  | .nonzero a => a.now X.base ρ ≠ 0#64
  | .can w a n => allowed (cond w X.wr X.rd) (a.now X.base ρ).toNat n = true
  | .apart a n b m => (a.now X.base ρ).toNat + n ≤ (b.now X.base ρ).toNat ∨
      (b.now X.base ρ).toNat + m ≤ (a.now X.base ρ).toNat
  | .table n off i => X.rom.off ≤ (BitVec.ofNat 64 off + ρ i).toNat ∧
      (BitVec.ofNat 64 off + ρ i).toNat + n ≤ X.rom.off + X.rom.size
  | .pre g l => X.pre g (l.map (·.now X.base ρ))

theorem Need.now_eq (X : Ctx) (ρ : Defs) (p : Need) : p.holds X ρ = p.now X ρ := by
  cases p <;> simp only [Need.holds, Val.now_eq]

section
variable {X : Ctx} {Q : Exit → Defs → Prop} {ρ : Defs}

theorem Prog.bind_of {i : Nat} {nd : Node} {k : Prog} {v : W64} (e : nd.now X ρ = v)
    (h : k.wp X Q (ρ.put i v)) : (Prog.bind i nd k).wp X Q ρ := by
  unfold Prog.wp
  rw [Node.now_eq, e, Defs.put_eq]
  exact h

theorem Prog.need_of {p : Need} {k : Prog} {P : Prop} (e : p.now X ρ = P) (h : P)
    (g : k.wp X Q ρ) : (Prog.need p k).wp X Q ρ := by
  unfold Prog.wp
  rw [Need.now_eq, e]
  exact ⟨h, g⟩

theorem Prog.test_of {c : Val} {y n : Prog} {b : Bool} {G H : Prop}
    (e : (!(c.now X.base ρ == 0#64)) = b) (hy : G → y.wp X Q ρ) (hn : H → n.wp X Q ρ)
    (h : if* b then G else H) : (Prog.test c y n).wp X Q ρ := by
  unfold Prog.wp
  rw [Val.now_eq]
  cases z : c.now X.base ρ == 0#64 <;> rw [z] at e <;> cases e
  · exact hy (h.yes rfl)
  · exact hn (h.no rfl)

theorem Prog.test_swap {c : Val} {y n : Prog} {b : Bool} {G H : Prop}
    (e : (!(c.now X.base ρ == 0#64)) = !b) (hy : G → y.wp X Q ρ) (hn : H → n.wp X Q ρ)
    (h : if* b then H else G) : (Prog.test c y n).wp X Q ρ := by
  cases b
  · exact test_of e hy hn ⟨fun _ => h.no rfl, nofun⟩
  · exact test_of e hy hn ⟨nofun, fun _ => h.yes rfl⟩

theorem Prog.test_yes {c : Val} {y n : Prog} (e : (!(c.now X.base ρ == 0#64)) = true)
    (h : y.wp X Q ρ) : (Prog.test c y n).wp X Q ρ :=
  test_of (G := True) (H := False) e (fun _ => h) False.elim ⟨fun _ => trivial, nofun⟩

theorem Prog.test_no {c : Val} {y n : Prog} (e : (!(c.now X.base ρ == 0#64)) = false)
    (h : n.wp X Q ρ) : (Prog.test c y n).wp X Q ρ :=
  test_of (G := False) (H := True) e False.elim (fun _ => h) ⟨nofun, fun _ => trivial⟩

theorem Prog.any_of {i : Nat} {r : Option (Tag × Val)} {k : Prog}
    (h : ∀ b, k.wp X Q (ρ.put i b)) : (Prog.any i r k).wp X Q ρ := by
  unfold Prog.wp
  intro b _
  rw [Defs.put_eq]
  exact h b

theorem Prog.any_some {i : Nat} {t : Tag} {a : Val} {k : Prog} {v : W64}
    (e : a.now X.base ρ = v) (h : ∀ b, t.Same b v → k.wp X Q (ρ.put i b)) :
    (Prog.any i (some (t, a)) k).wp X Q ρ := by
  unfold Prog.wp Fits
  intro b s
  dsimp only at s
  rw [Val.now_eq, e] at s
  rw [Defs.put_eq]
  exact h b s

/-! The definitions at the start -/

theorem Defs.start_nil {regs : Defs} {ret : W64} : Defs.start regs ret [] [] = regs.put 127 ret :=
  Defs.put_eq _ _ _

theorem Defs.start_cons {regs : Defs} {ret a : W64} {r : Nat} {t : Tag} {rs : List (Nat × Tag)}
    {as : List W64} (e : Defs.start regs ret rs as = ρ) :
    Defs.start regs ret ((r, t)::rs) (a::as) = ρ.put r a := by
  cases e; exact Defs.put_eq _ _ _

theorem Prog.wp_at {p : Prog} {ρ' : Defs} (e : ρ = ρ') (h : p.wp X Q ρ') : p.wp X Q ρ := e ▸ h

/-! The results -/

theorem GoodFrom.nil {B : W64} {f : Nat → List W64 → W64} {args : List W64} {e : Exit} {j : Nat} :
    GoodFrom B f args e ρ j [] := trivial

theorem GoodFrom.cons {B x y : W64} {f : Nat → List W64 → W64} {args : List W64} {e : Exit}
    {j r b : Nat} {k : Tag} {rs : List (Nat × Tag × Nat)} (ex : (e.at r).now B ρ = x)
    (ey : f j args = y) (s : k.Same x y) (lt : y.toNat < 2^b) (h : GoodFrom B f args e ρ (j+1) rs) :
    GoodFrom B f args e ρ j ((r, k, b)::rs) := by
  unfold GoodFrom
  rw [Val.now_eq, ex, ey]
  exact ⟨⟨s, lt⟩, h⟩

theorem Prog.stop_of {e : Exit} (h : Q e ρ) : (Prog.stop e).wp X Q ρ := h

theorem Prog.quit_of : Prog.quit.wp X Q ρ := trivial

end

theorem Tag.same_of (k : Tag) {x v : W64} (h : x = v) : k.Same x v := by
  cases h; cases k <;> first | rfl | exact .inl rfl

theorem Tag.same_low (k : Tag) {x v : W64} (h : lo x = lo v) (e : k = .half ∨ k = .s) :
    k.Same x v := by
  rcases e with e | e <;> cases e
  · exact h
  · exact .inl h

/-- The start of a goal: the hypotheses of `implements` about the surroundings are used. -/
theorem goal_of {p : Prog} {rom : Chunk} {fn : Nat → Nat → List W64 → W64}
    {cpre : Nat → List W64 → Prop} {n : Nat} {pre : List W64 → Prop} {c : Call}
    {f : Nat → List W64 → W64}
    (h : ∀ (base : W64) (mem : Mem) (rd wr : Nat → Bool) (ctl : W64) (regs : Defs) (ret : W64)
      (args : List W64), args.length = n → pre args →
      p.wp ⟨base, mem, rd, wr, ctl, rom, fn, cpre⟩ (Good base c f args)
        (Defs.start regs ret c.args args)) :
    ∀ (X : Ctx) (args : List W64) (regs : Defs) (ret : W64), X.rom = rom → X.fn = fn →
      X.pre = cpre → args.length = n → pre args →
      p.wp X (Good X.base c f args) (Defs.start regs ret c.args args) := by
  rintro ⟨base, mem, rd, wr, ctl, _, _, _⟩ args regs ret rfl rfl rfl hl hp
  exact h base mem rd wr ctl regs ret args hl hp

theorem args_cons {P : List W64 → Prop} {n : Nat}
    (h : ∀ a : W64, ∀ l : List W64, l.length = n → P (a::l)) : ∀ l : List W64, l.length = n+1 → P l
  | [], e => nomatch e
  | a::l, e => h a l (Nat.succ.inj e)

theorem args_nil {P : List W64 → Prop} (h : P []) : ∀ l : List W64, l.length = 0 → P l
  | [], _ => h
  | _::_, e => nomatch e

/-! ## Functions that call others -/

/-- The contract of a function: its registers, its precondition and its results. The number in `call`
is the offset of its code. -/
structure Callee where
  call : Call
  pre : List W64 → Prop := fun _ => True
  f : Nat → List W64 → W64

abbrev Callees := List Callee

/-- Only the registers of a callee, for the evaluation of the executor. -/
def Callee.plain (c : Call) : Callee where
  call := c
  f _ _ := 0#64

/-- For `Cfg.calls`. -/
def Callees.find : Callees → Nat → Option Call
  | [], _ => none
  | c::l, off => cond (Nat.beq c.call.id off) (some c.call) (find l off)

/-- For `Ctx.pre`. -/
def Callees.need : Callees → Nat → List W64 → Prop
  | [], _ => fun _ => False
  | c::l, id => cond (Nat.beq c.call.id id) c.pre (need l id)

/-- For `Ctx.fn`. -/
def Callees.fn : Callees → Nat → Nat → List W64 → W64
  | [], _ => fun _ _ => 0#64
  | c::l, id => cond (Nat.beq c.call.id id) c.f (fn l id)

/-! The entries of a table, for terms that the kernel checks without unfolding a function. -/

theorem Callees.fn_hit {c : Callee} {l : Callees} {i : Nat} (h : Nat.beq c.call.id i = true) :
    Callees.fn (c::l) i = c.f := by unfold fn; rw [h, Bool.cond_true]

theorem Callees.fn_miss {c : Callee} {l : Callees} {i : Nat} (h : Nat.beq c.call.id i = false)
    {f : Nat → List W64 → W64} (e : Callees.fn l i = f) : Callees.fn (c::l) i = f := by
  unfold fn; rw [h, Bool.cond_false, e]

theorem Callees.need_hit {c : Callee} {l : Callees} {i : Nat} (h : Nat.beq c.call.id i = true) :
    Callees.need (c::l) i = c.pre := by unfold need; rw [h, Bool.cond_true]

theorem Callees.need_miss {c : Callee} {l : Callees} {i : Nat} (h : Nat.beq c.call.id i = false)
    {f : List W64 → Prop} (e : Callees.need l i = f) : Callees.need (c::l) i = f := by
  unfold need; rw [h, Bool.cond_false, e]

theorem Node.app_of {X : Ctx} {ρ : Defs} {g k : Nat} {l : List Val} {f : Nat → List W64 → W64}
    {v : W64} (h : X.fn g = f) (e : f k (l.map (·.now X.base ρ)) = v) :
    (Node.app g k l).now X ρ = v := by cases h; exact e

theorem Need.pre_of {X : Ctx} {ρ : Defs} {g : Nat} {l : List Val} {f : List W64 → Prop}
    {P : Prop} (h : X.pre g = f) (e : f (l.map (·.now X.base ρ)) = P) :
    (Need.pre g l).now X ρ = P := by cases h; exact e

/-- The hypothesis `calls` of `implements` from one theorem for each function. -/
theorem Callees.calls {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} : ∀ {l : Callees},
    (∀ c ∈ l, Implements A P E Ab c.call.id c.call c.pre c.f) →
    ∀ off d, l.find off = some d → Implements A P E Ab off d (l.need d.id) (l.fn d.id)
  | [], _, _, _, e => nomatch e
  | c::l, h, off, d, e => by
    unfold find at e
    cases b : Nat.beq c.call.id off with
    | true =>
      rw [b, Bool.cond_true] at e
      cases e
      have b' : Nat.beq c.call.id c.call.id = true := Nat.beq_refl _
      cases Nat.eq_of_beq_eq_true b
      unfold need fn
      rw [b', Bool.cond_true, Bool.cond_true]
      exact h c List.mem_cons_self
    | false =>
      rw [b, Bool.cond_false] at e
      have i : d.id = off := find_id e
      unfold need fn
      rw [i, b, Bool.cond_false, Bool.cond_false, ← i]
      rw [i]
      have := calls (fun c m => h c (List.mem_cons_of_mem _ m)) off d e
      rwa [i] at this
where
  find_id : ∀ {l : Callees} {off : Nat} {d : Call}, l.find off = some d → d.id = off
    | [], _, _, e => nomatch e
    | c::l, off, d, e => by
      unfold find at e
      cases b : Nat.beq c.call.id off with
      | true =>
        rw [b, Bool.cond_true] at e
        cases e
        exact Nat.eq_of_beq_eq_true b
      | false =>
        rw [b, Bool.cond_false] at e
        exact find_id e

/-! ## Why the executor fails -/

namespace Diag

def expRegs : Exp → List Nat
  | .reg r => [r]
  | .const _ | .image _ => []
  | .un _ a => expRegs a
  | .bi _ a b => expRegs a ++ expRegs b
  | .tr _ a b c => expRegs a ++ expRegs b ++ expRegs c

def microRegs : Micro → List Nat
  | .set _ e | .low _ e | .load _ _ e | .guard e => expRegs e
  | .store _ a v => expRegs a ++ expRegs v
  | .junk _ => []
  | .blur _ d => [d]

/-- Registers with their tags and values, as a list of values. The tag 9 is an unknown register. -/
def info (st : St) (l : List Nat) : List Val :=
  l.eraseDups.flatMap fun r => .const r :: match cond (Nat.blt r 128) (st.regs.get r) none with
    | none => [.const 9, .const 0, .const 0]
    | some v => [.const (match v.tag with | .word => 0 | .d => 1 | .half => 2 | .s => 3),
        .const v.bits, v.val]

def bad : Prog → Bool
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k =>
    bad k
  | .test _ y n => bad y || bad n
  | .stop _ | .quit => false
  | .fail _ => true

def dummy : Prog := .stop ⟨.const 0, [], []⟩

/-- A failure at `off`. `code` is the number of the micro-operation, 1000 for the flow, 2000 for a
call, 3000 for no instruction, 4000 for the end of the fuel, 5000 for the end of the function. -/
def mark (code off : Nat) (l : List Val) : Prog := .need (.pre code l) (.fail off)

def step (C : Cfg) (off : Nat) (body : List Micro) (st : St) (k : St → Prog) : Prog :=
  if bad (micros C body st fun _ => dummy) then
    let n := ((List.range body.length).find? fun n =>
      bad (micros C (body.take (n+1)) st fun _ => dummy)).getD 0
    micros C (body.take n) st fun st =>
      mark n off (info st (((body.drop n).take 1).flatMap microRegs))
  else micros C body st k

/-- `p`, or the mark `m` if `p` fails on a path. -/
def orMark (p m : Prog) : Prog := cond (bad p) m p

def finish (off : Nat) (st : St) (pc : Val) (rs : List Nat) : Prog :=
  orMark (Sym.finish st pc rs)
    (mark 5000 off (info st (rs.filter fun r => (st.regs.get r).isNone)))

/-- `run`, with a mark at each failure. It has the same cases, and tests/machine/stops.py compares
the two. -/
def run (C : Cfg) : Nat → Nat → St → Prog
  | 0, off, _ => mark 4000 off []
  | n+1, off, st =>
    let after (off' : Nat) (st : St) : Prog :=
      match C.cut off' with
      | some rs => finish off st (.image off') rs
      | none => run C n off' st
    let enter (c : Call) (st : St) : Prog :=
      if bad (call C c st fun _ _ => dummy) then
        mark 2000 off (info st (C.sp :: c.args.map (·.1)))
      else call C c st after
    let go (off' : Nat) (st : St) : Prog :=
      match C.cut off' with
      | some rs => finish off st (.image off') rs
      | none => match C.calls off' with
        | some c => enter c st
        | none => run C n off' st
    let split (c : Exp) (st : St) (yes no : Nat) : Prog :=
      if bad (fork off c st (fun _ => dummy) fun _ => dummy) then
        mark 1000 off (info st (expRegs c))
      else fork off c st (go yes) (go no)
    loosen C off st fun st => match C.insn off with
    | none => mark 3000 off []
    | some i => step C off i.body st fun st =>
      match i.flow with
      | .next => go (off + i.size) st
      | .jump t => go t st
      | .branch c t => split c st t (off + i.size)
      | .goto a => match Exp.choice a with
        | some (c, t, e) => split c st t e
        | none => settle a st fun st =>
          if bad (exp a st fun _ _ => dummy) then mark 1000 off (info st (expRegs a))
          else exp a st fun v st => match v.tag, v.val with
            | .word, .image t => go t st
            | .word, .node i => match C.import? i with
              | some p => enter p.2.2 st
              | none => words C.whole st fun st => finish off st (.node i) C.obs
            | .word, x => finish off st x C.obs
            | _, _ => mark 1000 off (info st (expRegs a))

def fails : Prog → List (Nat × Nat × List Val)
  | .need (.pre c l) (.fail off) => [(off, c, l)]
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k =>
    fails k
  | .test _ y n => fails y ++ fails n
  | .stop _ | .quit => []
  | .fail off => [(off, 9999, [])]

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def showVal : Val → String
  | .const n => if n < 1000 then toString n else hex n
  | .image o => s!"image+{hex o}"
  | .node i => name i
  | .plus i o => if o < 2^63 then s!"{name i}+{o}" else s!"{name i}-{2^64 - o}"
  | .mix i o => s!"image+{hex o}+{name i}"
where name (i : Nat) : String := if i < 128 then s!"r{i}" else s!"x{i}"

def showInfo : List Val → String
  | .const r :: .const t :: .const b :: v :: l =>
    (if t = 9 then s!"r{r} is unknown" else
      s!"r{r} = {showVal v} ({if t = 0 then "word" else if t = 1 then "d" else if t = 2 then "half"
        else "s"}, {b} bits)") ++ (if l.isEmpty then "" else ", ") ++ showInfo l
  | _ => ""

def op {α : Type} [Repr α] (o : α) : String := (((toString (repr o)).splitOn ".").getLast?).getD ""

def showExp : Exp → String
  | .reg r => s!"r{r}"
  | .const n => showVal (.const n)
  | .image o => showVal (.image o)
  | .un o a => s!"({op o} {showExp a})"
  | .bi o a b => s!"({op o} {showExp a} {showExp b})"
  | .tr o a b c => s!"({op o} {showExp a} {showExp b} {showExp c})"

def showMicro : Micro → String
  | .set d e => s!"r{d} := {showExp e}"
  | .low d e => s!"low half of r{d} := {showExp e}"
  | .load d n a => s!"r{d} := {n} bytes at {showExp a}"
  | .store n a v => s!"{n} bytes at {showExp a} := {showExp v}"
  | .junk d => s!"r{d} := undefined"
  | .blur _ d => s!"r{d}: any NaN for a NaN"
  | .guard e => s!"fault unless {showExp e}"

def reason (C : Cfg) : Nat × Nat × List Val → String
  | (off, c, l) =>
    let what := match C.insn off with
      | none => "no instruction"
      | some i =>
        if c < 1000 then ((i.body[c]?).map showMicro).getD "?"
        else if c = 1000 then match i.flow with
          | .branch e _ => s!"branch on {showExp e}"
          | .goto e => s!"jump to {showExp e}"
          | _ => "?"
        else if c = 2000 then "call"
        else if c = 4000 then "no fuel left"
        else if c = 5000 then "unknown registers at the end"
        else "?"
    s!"{hex off}: {what}" ++ (if l.isEmpty then "" else s!"\n    where {showInfo l}")

/-- `Cfg.prog`, with a mark at each failure. -/
def prog (C : Cfg) (tags : List (Nat × Tag)) (fuel : Nat) : Prog :=
  run C fuel C.entry ⟨startOf C.depth tags 112, match C.link with
    | some _ => []
    | none => [⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩], 128⟩

/-- The reasons for the failures in a program with marks. -/
def reasons (C : Cfg) (p : Prog) : String :=
  "\n".intercalate (((fails p).map (reason C)).eraseDups)

def report (C : Cfg) (tags : List (Nat × Tag)) (fuel : Nat) : String :=
  reasons C (prog C tags fuel)

/-- The conditions of `Cfg.checks` that fail. -/
def why (C : Cfg) (c : Call) (p : Prog) : String :=
  let ends := exits p
  let part (b : Bool) (s : String) := if b then [] else [s]
  "\n".intercalate (ends.eraseDups.flatMap (fun e =>
    part (decide (e.pc = .node C.ret)) s!"an end at {showVal e.pc}, which is not the return address" ++
    part (c.keep.all fun r => match look e.regs r with
      | some ⟨.word, _, .node i⟩ => Nat.beq i r
      | _ => false) "a register of the caller is not back" ++
    (e.mem.filter fun w => !(C.inFrame w.addr w.n ||
      decide (w = ⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩))).map (fun w =>
        s!"a write of {w.n} bytes at {showVal w.addr}, which is not in the frame of {C.frame}") ++
    c.res.flatMap fun q => match look e.regs q.1 with
      | some v => part (v.tag.le q.2.1) s!"the result in r{q.1} has another relation"
      | none => [s!"the result in r{q.1} is not in `obs`"]) |>.eraseDups)
where exits : Prog → List Exit
  | .bind _ _ k | .need _ k | .any _ _ k | .peek _ _ _ k | .put _ _ _ k | .heap _ _ _ _ k =>
    exits k
  | .test _ y n => exits y ++ exits n
  | .stop e => [e]
  | .fail _ | .quit => []

end Diag

/-! ## Literals -/

section Literals
open Lean

deriving instance ToExpr for AsIf.Machine.Un
deriving instance ToExpr for AsIf.Machine.Bi
deriving instance ToExpr for AsIf.Machine.Tr
deriving instance ToExpr for Tag
deriving instance ToExpr for Val
deriving instance ToExpr for SV
deriving instance ToExpr for Node
deriving instance ToExpr for Need
deriving instance ToExpr for Write
deriving instance ToExpr for Exit
deriving instance ToExpr for Prog

/-- A closed value as a term, with literals that the kernel need not unfold and with shared parts. -/
def literal {α : Type} [ToExpr α] (a : α) : Expr :=
  ShareCommon.shareCommon' <| (toExpr a).replace fun e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | n@(.lit (.natVal _)) => some n
      | _ => none
    else none

end Literals

/-! ## The command -/

open Lean Meta Elab Command Term in
/-- Add a theorem whose proof is that the kernel computes both sides to the same. -/
def addRfl (name : Name) (lhs rhs : Expr) : MetaM Unit := do
  let t ← mkEq lhs rhs
  addDecl <| .thmDecl { name, levelParams := [], type := t, value := ← mkEqRefl rhs }

open Lean Meta Elab Command Term in
unsafe def evalUnsafe (α : Type) [Inhabited α] (type : Expr) (e : Expr) : MetaM α := evalExpr α type e .unsafe

open Lean Meta Elab Command Term in
@[implemented_by evalUnsafe]
opaque evalAs (α : Type) [Inhabited α] (type : Expr) (e : Expr) : MetaM α

deriving instance Inhabited for Prog

open Lean Meta in
/-- The callees in `e` without their preconditions and results, which need not have code. -/
partial def plainCallees (e : Expr) : MetaM Expr := do
  let type := Lean.mkConst ``Callee
  let rec list (l : Expr) : MetaM Expr := do
    let l ← whnf l
    match l.getAppFnArgs with
    | (``List.nil, _) => mkListLit type []
    | (``List.cons, #[_, c, l]) =>
      let c ← whnf (mkApp (Lean.mkConst ``Callee.call) c)
      mkAppM ``List.cons #[mkApp (Lean.mkConst ``Callee.plain) c, ← list l]
    | _ => throwError "the callees are not a list{indentExpr l}"
  Meta.transform e (pre := fun e => do
    if e.hasLooseBVars || !(e.isConst || e.isApp) then return .continue
    let t ← whnfR (← inferType e)
    if t.isAppOfArity ``List 1 && t.appArg!.isConstOf ``Callee then return .done (← list e)
    return .continue)

open Lean Meta Elab Command Term in
/-- `lift_program F cfg call fuel` runs the executor on the function that `cfg call` describes, for at most
`fuel` instructions on each path. See the top of `AsIf/Machine/Lift.lean`. -/
elab "lift_program " id:ident ppSpace cfg:term:max ppSpace call:term:max ppSpace fuel:num :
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
  let cfgT := Lean.mkConst ``Cfg
  let callT := Lean.mkConst ``Call
  let progT := Lean.mkConst ``Prog
  let d ← define `call callT (← term callT call) true
  let c ← term (← mkArrow callT cfgT) cfg
  let c := (mkApp c d).headBeta
  let plain ← plainCallees c
  let c ← if plain == c then define `cfg cfgT c true else do
    let run ← define `cfgRun cfgT plain true
    let c ← define `cfg cfgT c false
    setReducibleAttribute c.constName!
    Lean.setImplementedBy c.constName! run.constName!
    pure c
  let tags := mkApp (Lean.mkConst ``Call.args) d
  let run := mkApp3 (Lean.mkConst ``Cfg.prog) c tags (mkRawNatLit fuel.getNat)
  let p ← evalAs Prog progT run
  if Diag.bad p then
    let s ← evalAs String (Lean.mkConst ``String)
      (mkApp3 (Lean.mkConst ``Diag.report) c tags (mkRawNatLit fuel.getNat))
    throwError "the executor stops{indentD s}"
  let q ← define `prog progT (literal p) false
  let checks := mkApp2 (Lean.mkConst ``Cfg.checks) c d
  unless ← evalAs Bool (Lean.mkConst ``Bool) (mkApp checks (literal p)) do
    let s ← evalAs String (Lean.mkConst ``String) (mkApp3 (Lean.mkConst ``Diag.why) c d (literal p))
    throwError "`Cfg.checks` fails{indentD s}"
  addRfl (base ++ `prog_eq) run q
  addRfl (base ++ `checks) (mkApp checks q) (Lean.mkConst ``Bool.true)

end AsIf.Machine.Sym
