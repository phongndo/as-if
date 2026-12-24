import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Span

/-!
# A function of one float in parts

The proof for a long function can take each part of the inputs in a theorem of its own. `cover` says
that the parts have all `2^32` inputs together.
-/

namespace AsIf.Machine

open AsIf.MathCore AsIf.Machine.Sym

/-- The only argument lies in `S`. -/
def On (S : Span) : List W64 → Prop
  | [x] => Span.Is (lo x) S
  | _ => False

theorem Span.parts {n : Nat} : ∀ (l : List Span) (S : Span), l.foldl Span.minus S = [] →
    Span.mem n S = true → ∃ T ∈ l, Span.mem n T = true
  | [], S, e, h => by
    have e : S = [] := e
    rw [e] at h; exact nomatch h
  | T::l, S, e, h => by
    cases t : Span.mem n T with
    | true => exact ⟨T, List.mem_cons_self, t⟩
    | false =>
      obtain ⟨U, m, g⟩ := Span.parts l (Span.minus S T) e (by rw [Span.mem_minus, h, t]; rfl)
      exact ⟨U, List.mem_cons_of_mem _ m, g⟩

theorem on_parts {l : List Span} (cover : l.foldl Span.minus Span.full = []) :
    ∀ args : List W64, args.length = 1 → ∃ S ∈ l, On S args
  | [x], _ => Span.parts l Span.full cover (Span.Is.start (lo x))

/-- `P` holds for each part. -/
def EachPart (P : Span → Prop) : List Span → Prop
  | [] => True
  | s::l => P s ∧ EachPart P l

theorem EachPart.of_mem {P : Span → Prop} : ∀ {l : List Span}, EachPart P l → ∀ S ∈ l, P S
  | _::_, h, S, m => by
    cases m with
    | head => exact h.1
    | tail _ m => exact EachPart.of_mem h.2 S m

/-- The premise of `X64.fn32_of` for the inputs in `S`. -/
def X64.Part (l : Callees) (c : Callee) (p : Prog) (S : Span) : Prop :=
  ∀ X args regs ret, X.rom = X64.rodata32 → X.fn = l.fn → X.pre = l.need →
    args.length = c.call.args.length → Halves c.call.args args ∧ On S args →
    p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)

@[inherit_doc X64.Part]
def A64.Part (l : Callees) (c : Callee) (p : Prog) (S : Span) : Prop :=
  ∀ X args regs ret, X.rom = A64.rodata32 → X.fn = l.fn → X.pre = l.need →
    args.length = c.call.args.length → Halves c.call.args args ∧ On S args →
    p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)

theorem X64.fn32_of_parts {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {p : Prog} (hp : (cfg32 l c.call).prog c.call.args fuel = p)
    (hc : (cfg32 l c.call).checks c.call p = true) (calls : ∀ d ∈ l, Fn32 E Ab d)
    (parts : List Span) (cover : parts.foldl Span.minus Span.full = [])
    (one : c.call.args.length = 1) (h : EachPart (X64.Part l c p) parts)
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  fn32_of hp hc calls (fun X args regs ret e1 e2 e3 n g => by
    obtain ⟨S, m, s⟩ := on_parts cover args (n.trans one)
    exact h.of_mem S m X args regs ret e1 e2 e3 n ⟨g.1, s⟩) lp lf

theorem A64.fn32_of_parts {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat}
    {p : Prog} (hp : (cfg32 l c.call).prog c.call.args fuel = p)
    (hc : (cfg32 l c.call).checks c.call p = true) (calls : ∀ d ∈ l, Fn32 E Ab d)
    (parts : List Span) (cover : parts.foldl Span.minus Span.full = [])
    (one : c.call.args.length = 1) (h : EachPart (A64.Part l c p) parts)
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  fn32_of hp hc calls (fun X args regs ret e1 e2 e3 n g => by
    obtain ⟨S, m, s⟩ := on_parts cover args (n.trans one)
    exact h.of_mem S m X args regs ret e1 e2 e3 n ⟨g.1, s⟩) lp lf

/-! ### The same for a program that is cut -/

theorem EachPiece.of_all {P : Piece → Prop} : ∀ {l : List Piece}, (∀ s ∈ l, P s) → EachPiece P l
  | [], _ => trivial
  | _::_, h => ⟨h _ List.mem_cons_self, EachPiece.of_all fun s m => h s (List.mem_cons_of_mem _ m)⟩

/-- The premises of `X64.fn32_of_loops` for the program from the start on. -/
def X64.StartOk (l : Callees) (c : Callee) (H : Heads) (p : Prog)
    (I : List W64 → Nat → List W64 → Prop) : Prop :=
  ∀ X args regs ret, X.rom = X64.rodata32 → X.fn = l.fn → X.pre = l.need →
    args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
    p.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args (I args))
      (Defs.start regs ret c.call.args args)

/-- The premises for the program from each head on, for the inputs in `S`. -/
def X64.PartAt (l : Callees) (c : Callee) (H : Heads) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat) (pieces : List Piece) (S : Span) : Prop :=
  EachPiece (fun s => ∀ X args regs ret, X.rom = X64.rodata32 → X.fn = l.fn → X.pre = l.need →
    args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args ∧ On S args →
    ∀ vs, vs.length = s.head.size → I args s.off vs →
    s.prog.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args
      fun off us => I args off us ∧ μ args off us < μ args s.off vs)
      ((Defs.start regs ret c.call.args args).loop 128 vs)) pieces

theorem X64.fn32_of_loops_parts {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee}
    {fuel : Nat} {H : Heads} {p : Prog} {pieces : List Piece}
    (L : Lifted (cfg32 l c.call H.cut) fuel c.call H p pieces) (calls : ∀ d ∈ l, Fn32 E Ab d)
    (I : List W64 → Nat → List W64 → Prop) (μ : List W64 → Nat → List W64 → Nat)
    (start : X64.StartOk l c H p I) (parts : List Span)
    (cover : parts.foldl Span.minus Span.full = []) (one : c.call.args.length = 1)
    (step : EachPart (X64.PartAt l c H I μ pieces) parts)
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  fn32_of_loops L calls I μ start (EachPiece.of_all fun _ m X args regs ret e1 e2 e3 n g => by
    obtain ⟨S, k, s⟩ := on_parts cover args (n.trans one)
    exact EachPiece.of_mem (step.of_mem S k) m X args regs ret e1 e2 e3 n ⟨g.1, g.2, s⟩) lp lf

/-- The premises of `A64.fn32_of_loops` for the program from the start on. -/
def A64.StartOk (l : Callees) (c : Callee) (H : Heads) (p : Prog)
    (I : List W64 → Nat → List W64 → Prop) : Prop :=
  ∀ X args regs ret, X.rom = A64.rodata32 → X.fn = l.fn → X.pre = l.need →
    args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args →
    p.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args (I args))
      (Defs.start regs ret c.call.args args)

/-- The premises for the program from each head on, for the inputs in `S`. -/
def A64.PartAt (l : Callees) (c : Callee) (H : Heads) (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → Nat) (pieces : List Piece) (S : Span) : Prop :=
  EachPiece (fun s => ∀ X args regs ret, X.rom = A64.rodata32 → X.fn = l.fn → X.pre = l.need →
    args.length = c.call.args.length → Halves c.call.args args ∧ c.pre args ∧ On S args →
    ∀ vs, vs.length = s.head.size → I args s.off vs →
    s.prog.wp X (Meets (cfg32 l c.call H.cut) H X.base c.call c.f args
      fun off us => I args off us ∧ μ args off us < μ args s.off vs)
      ((Defs.start regs ret c.call.args args).loop 128 vs)) pieces

theorem A64.fn32_of_loops_parts {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee}
    {fuel : Nat} {H : Heads} {p : Prog} {pieces : List Piece}
    (L : Lifted (cfg32 l c.call H.cut) fuel c.call H p pieces) (calls : ∀ d ∈ l, Fn32 E Ab d)
    (I : List W64 → Nat → List W64 → Prop) (μ : List W64 → Nat → List W64 → Nat)
    (start : A64.StartOk l c H p I) (parts : List Span)
    (cover : parts.foldl Span.minus Span.full = []) (one : c.call.args.length = 1)
    (step : EachPart (A64.PartAt l c H I μ pieces) parts)
    (lp : ∀ l, c.pre l → c.pre (lows c.call.args l) := by low_args)
    (lf : ∀ j l, c.f j (lows c.call.args l) = c.f j l := by low_args) : Fn32 E Ab c :=
  fn32_of_loops L calls I μ start (EachPiece.of_all fun _ m X args regs ret e1 e2 e3 n g => by
    obtain ⟨S, k, s⟩ := on_parts cover args (n.trans one)
    exact EachPiece.of_mem (step.of_mem S k) m X args regs ret e1 e2 e3 n ⟨g.1, g.2, s⟩) lp lf

end AsIf.Machine
