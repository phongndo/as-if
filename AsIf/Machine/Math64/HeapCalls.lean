import AsIf.Machine.Config
import AsIf.Machine.Link
import AsIf.Machine.Step

/-!
Functions that call functions with a heap.

`HCallee` is the contract of such a function: its registers, its precondition `pre args h` and its
postcondition `post args h results h'`. A function can call these and ordinary ones (`Callee`), so
its configuration has two lists, `X64.hcfg l hs c cut` or `A64.hcfg l hs c cut`.

`X64.hfn_cut` and `A64.hfn_cut` prove an `HFn` from one goal for each piece of the program, as
`transforms_cut` does. `hfn_line` is for a function without a loop. In these goals the hypothesis
`e : X.specs = specs l hs` says what the calls do. `Prog.heap0 e rfl args` opens a call without a
result, and `Prog.heap1 e rfl args` one with a result: they leave the arguments, the precondition,
and the rest of the program with the new heap and the postcondition.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- The contract of a function with a heap. The number in `call` is the offset of its code. -/
structure HCallee where
  call : Call
  pre : List W64 → Heap → Prop
  post : List W64 → Heap → List W64 → Heap → Prop

abbrev HCallees := List HCallee

def HCallees.look : HCallees → Nat → Option HCallee
  | [], _ => none
  | d::l, off => cond (Nat.beq d.call.id off) (some d) (look l off)

namespace HeapCalls

/-- For `Cfg.calls`: the functions of both lists. -/
def calls (l : Callees) (hs : HCallees) (off : Nat) : Option Call :=
  match hs.look off with
  | some d => some d.call
  | none => l.find off

/-- What the functions of both lists do. -/
def specs (l : Callees) (hs : HCallees) : Specs where
  fn := l.fn
  pre := l.need
  hpre g := match hs.look g with
    | some d => d.pre
    | none => fun _ _ => False
  hpost g := match hs.look g with
    | some d => d.post
    | none => fun _ _ _ _ => False

/-- The two lists have the right kind. -/
def kinds (l : Callees) (hs : HCallees) : Bool :=
  l.all (fun d => !d.call.heap) && hs.all fun d => d.call.heap

variable {l : Callees} {hs : HCallees}

theorem look_mem : ∀ {hs : HCallees} {off : Nat} {d : HCallee}, hs.look off = some d →
    d ∈ hs ∧ d.call.id = off
  | c::hs, off, d, e => by
    unfold HCallees.look at e
    cases b : Nat.beq c.call.id off with
    | true =>
      rw [b, Bool.cond_true] at e
      cases e
      exact ⟨List.mem_cons_self, Nat.eq_of_beq_eq_true b⟩
    | false =>
      rw [b, Bool.cond_false] at e
      exact ⟨List.mem_cons_of_mem _ (look_mem e).1, (look_mem e).2⟩

theorem find_mem : ∀ {l : Callees} {off : Nat} {c : Call}, l.find off = some c →
    ∃ d ∈ l, d.call = c
  | d::l, off, c, e => by
    unfold Callees.find at e
    cases b : Nat.beq d.call.id off with
    | true =>
      rw [b, Bool.cond_true] at e
      cases e
      exact ⟨d, List.mem_cons_self, rfl⟩
    | false =>
      rw [b, Bool.cond_false] at e
      have ⟨d, m, e⟩ := find_mem e
      exact ⟨d, List.mem_cons_of_mem _ m, e⟩

/-- The hypothesis `calls` of `transforms_cut` from one theorem for each function. -/
theorem keeps {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} (k : kinds l hs = true)
    (fl : ∀ d ∈ l, Implements A P E Ab d.call.id d.call d.pre d.f)
    (fh : ∀ d ∈ hs, Transforms A P E Ab (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post)
    (off : Nat) (c : Call) (e : calls l hs off = some c) :
    Keeps A P E Ab (specs l hs) (E.base + BitVec.ofNat 64 off) c := by
  obtain ⟨kl, kh⟩ := Bool.and_eq_true_iff.1 k
  unfold calls at e
  unfold Keeps
  cases o : hs.look off with
  | some d =>
    rw [o] at e
    cases e
    obtain ⟨m, rfl⟩ := look_mem o
    rw [List.all_eq_true.1 kh d m]
    dsimp only [specs]
    rw [o]
    exact fh d m
  | none =>
    rw [o] at e
    obtain ⟨d, m, rfl⟩ := find_mem e
    have k := List.all_eq_true.1 kl d m
    rw [Bool.not_eq_true'] at k
    rw [k]
    exact ⟨off, rfl, Callees.calls fl off _ e⟩

/-! ### The rule for a call -/

section
variable {X : HCtx} {Q : Post} {g i r : Nat} {a : List Val} {k : Prog} {K : Heap} {ρ : Defs}

theorem _root_.AsIf.Machine.Sym.Prog.heap_at (e : X.specs = specs l hs) {d : HCallee}
    (hd : hs.look g = some d) (args : List W64) (ha : a.map (·.eval X.base ρ) = args)
    (hp : d.pre args K)
    (h : ∀ us K', us.length = r → d.post args K us K' → k.wpH X Q K' (ρ.loop i us)) :
    (Prog.heap g a i r k).wpH X Q K ρ := by
  have e1 : X.hpre g = d.pre := (congrFun (congrArg Specs.hpre e) g).trans (by
    dsimp only [specs]; rw [hd])
  have e2 : X.hpost g = d.post := (congrFun (congrArg Specs.hpost e) g).trans (by
    dsimp only [specs]; rw [hd])
  unfold Prog.wpH
  rw [e1, e2, ha]
  exact ⟨hp, h⟩

/-- A load from a table: its address is in the constants `R`, and `v` is what is there. -/
theorem _root_.AsIf.Machine.Sym.Prog.rom_atH {R : Chunk} {n off j : Nat} (rom : X.rom = R)
    (a v : W64) (ha : ρ i = a) (ok : R.off ≤ (BitVec.ofNat 64 off + a).toNat ∧
      (BitVec.ofNat 64 off + a).toNat + n ≤ R.off + R.size)
    (hv : R.get n (BitVec.ofNat 64 off + a) = v) (h : k.wpH X Q K (ρ.set j v)) :
    (Prog.need (.table n off i) (.bind j (.rom n off i) k)).wpH X Q K ρ := by
  subst rom ha hv
  exact ⟨ok, h⟩

/-- A call without a result. -/
theorem _root_.AsIf.Machine.Sym.Prog.heap0 (e : X.specs = specs l hs) {d : HCallee}
    (hd : hs.look g = some d) (args : List W64) (ha : a.map (·.eval X.base ρ) = args)
    (hp : d.pre args K) (h : ∀ K', d.post args K [] K' → k.wpH X Q K' ρ) :
    (Prog.heap g a i 0 k).wpH X Q K ρ :=
  Prog.heap_at e hd args ha hp fun us K' len po => by
    cases List.length_eq_zero_iff.1 len
    exact h K' po

/-- A call with one result. -/
theorem _root_.AsIf.Machine.Sym.Prog.heap1 (e : X.specs = specs l hs) {d : HCallee}
    (hd : hs.look g = some d) (args : List W64) (ha : a.map (·.eval X.base ρ) = args)
    (hp : d.pre args K) (h : ∀ v K', d.post args K [v] K' → k.wpH X Q K' (ρ.set i v)) :
    (Prog.heap g a i 1 k).wpH X Q K ρ :=
  Prog.heap_at e hd args ha hp fun us K' len po => by
    match us, len with
    | [v], _ => exact h v K' po

end

/-! ### The rule for a function -/

/-- `transforms_cut` for a function that calls functions of both kinds, and no import. -/
theorem cut {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {C : Cfg} {H : Heads}
    {c : Call} {fuel : Nat} {p : Prog} {q : Nat → Prog} {P : List Chunk} {E : Env}
    {Ab : State → Prop}
    {pre : List W64 → Heap → Prop} {post : List W64 → Heap → List W64 → Heap → Prop}
    (I : List W64 → Heap → Nat → List W64 → Heap → Prop)
    (μ : List W64 → Heap → Nat → List W64 → Heap → β)
    (hp : C.prog c.args fuel = p) (hc : (C.shape c && p.all (Exit.goes C H c)) = true)
    (hq : ∀ d ∈ H, run C fuel d.1 (d.2.state C) = q d.1 ∧ (q d.1).all (Exit.goes C H c) = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P) (hi : C.imports = []) (hf : C.calls = calls l hs)
    (kind : kinds l hs = true)
    (fl : ∀ d ∈ l, Implements C.abi P E Ab d.call.id d.call d.pre d.f)
    (fh : ∀ d ∈ hs,
      Transforms C.abi P E Ab (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post)
    (start : ∀ X K args regs ret, X.base = E.base → X.rom = C.rom → X.specs = specs l hs →
      args.length = c.args.length → pre args K →
      p.wpH X (MeetsH C H X.base c (post args K) (I args K)) K (Defs.start regs ret c.args args))
    (step : ∀ X K₀ K args regs ret, X.base = E.base → X.rom = C.rom → X.specs = specs l hs →
      args.length = c.args.length → pre args K₀ → ∀ d ∈ H, ∀ vs, vs.length = d.2.size →
      I args K₀ d.1 vs K → (q d.1).wpH X (MeetsH C H X.base c (post args K₀) fun off us K' =>
        I args K₀ off us K' ∧ lt (μ args K₀ off us K') (μ args K₀ d.1 vs K)) K
        ((Defs.start regs ret c.args args).loop 128 vs)) :
    Transforms C.abi P E Ab (E.base + BitVec.ofNat 64 C.entry) c pre post :=
  transforms_cut wf I μ hp (Bool.and_eq_true_iff.1 hc).1 (Bool.and_eq_true_iff.1 hc).2 hq code rom
    (fun off d e => keeps kind fl fh off d (hf ▸ e)) (.none hi) start step

end HeapCalls

open HeapCalls

/-- The contract of a function that gives the heap back, and whose results do not depend on it. -/
def Sym.Callee.heap (c : Sym.Callee) : HCallee where
  call := { c.call with heap := true }
  pre := fun args _ => c.pre args
  post := fun args h vs h' => vs = outcomes c.call c.f args ∧ h' = h

/-- The flag `heap` of a call only tells the executor how to treat it. -/
theorem implements_of_heap {A : Abi} {P : List Chunk} {E : Env}
    {Ab : State → Prop} {c : Callee} (h : Transforms A P E Ab (E.base + BitVec.ofNat 64 c.call.id)
      c.heap.call c.heap.pre c.heap.post) : Implements A P E Ab c.call.id c.call c.pre c.f := by
  have t := Transforms.implements (c := { c.call with heap := true }) (pre := c.pre) (f := c.f) h
  intro s args pc r ha hp
  refine (t s args pc r ha hp).mono fun u => Or.imp id ?_
  rintro ⟨q, res⟩
  exact ⟨⟨q.back, q.pc, q.sp, q.keep, q.mem, q.rd, q.wr, q.live, q.ctl⟩, res⟩

namespace X64

/-- The function `c` with a heap, which calls the functions of `l` and `hs`. -/
def hcfg (l : Callees) (hs : HCallees) (c : Call)
    (cut : Nat → Option (List Nat) := fun _ => none) : Cfg :=
  { cfg [] c cut with calls := calls l hs, heap := true }

/-- The code of the function in the x86-64 image keeps its contract. -/
def HFn (E : Env) (Ab : State → Prop) (d : HCallee) : Prop :=
  ∀ m f a, Library abi (program m f a) E Ab lib m f a → Transforms abi (program m f a) E Ab
    (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post

@[inherit_doc X64.Fn₀]
def HFn₀ (E : Env) (Ab : State → Prop) (d : HCallee) : Prop :=
  Transforms abi [text, rodata] E Ab (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post

theorem HFn₀.fn {E : Env} {Ab : State → Prop} {d : HCallee} (h : HFn₀ E Ab d) : HFn E Ab d :=
  fun _ _ _ _ => Transforms.more h mem_three

/-- The callers of such a function need no heap. -/
theorem fn_of_heap {E : Env} {Ab : State → Prop} {c : Callee} (h : HFn E Ab c.heap) : Fn E Ab c :=
  fun m f a L => implements_of_heap (h m f a L)

theorem hfn_cut {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {l : Callees} {hs : HCallees}
    {E : Env} {Ab : State → Prop} {c : HCallee} {H : Heads} {fuel : Nat} {p : Prog}
    {q : Nat → Prog}
    (I : List W64 → Heap → Nat → List W64 → Heap → Prop)
    (μ : List W64 → Heap → Nat → List W64 → Heap → β)
    (hp : (hcfg l hs c.call H.cut).prog c.call.args fuel = p)
    (hc : ((hcfg l hs c.call H.cut).shape c.call &&
      p.all (Exit.goes (hcfg l hs c.call H.cut) H c.call)) = true)
    (hq : ∀ d ∈ H, run (hcfg l hs c.call H.cut) fuel d.1 (d.2.state (hcfg l hs c.call H.cut)) =
      q d.1 ∧ (q d.1).all (Exit.goes (hcfg l hs c.call H.cut) H c.call) = true)
    (kind : kinds l hs = true) (fl : ∀ d ∈ l, Fn E Ab d) (fh : ∀ d ∈ hs, HFn E Ab d)
    (start : ∀ X K args regs ret, X.rom = rodata → X.specs = specs l hs →
      args.length = c.call.args.length → c.pre args K →
      p.wpH X (MeetsH (hcfg l hs c.call H.cut) H X.base c.call (c.post args K) (I args K)) K
        (Defs.start regs ret c.call.args args))
    (step : ∀ X K₀ K args regs ret, X.rom = rodata → X.specs = specs l hs →
      args.length = c.call.args.length → c.pre args K₀ → ∀ d ∈ H, ∀ vs, vs.length = d.2.size →
      I args K₀ d.1 vs K →
      (q d.1).wpH X (MeetsH (hcfg l hs c.call H.cut) H X.base c.call (c.post args K₀)
        fun off us K' => I args K₀ off us K' ∧ lt (μ args K₀ off us K') (μ args K₀ d.1 vs K)) K
        ((Defs.start regs ret c.call.args args).loop 128 vs)) : HFn E Ab c :=
  fun m f a L => HeapCalls.cut (C := hcfg l hs c.call H.cut) wf I μ hp hc hq List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl kind (fun d hd => fl d hd m f a L)
    (fun d hd => fh d hd m f a L)
    (fun X K args regs ret _ => start X K args regs ret)
    fun X K₀ K args regs ret _ => step X K₀ K args regs ret

/-- A function without a loop. -/
theorem hfn_line {l : Callees} {hs : HCallees} {E : Env} {Ab : State → Prop} {c : HCallee}
    {fuel : Nat} {p : Prog} (hp : (hcfg l hs c.call).prog c.call.args fuel = p)
    (hc : ((hcfg l hs c.call).shape c.call &&
      p.all (Exit.goes (hcfg l hs c.call) [] c.call)) = true)
    (kind : kinds l hs = true) (fl : ∀ d ∈ l, Fn E Ab d) (fh : ∀ d ∈ hs, HFn E Ab d)
    (h : ∀ X K args regs ret, X.rom = rodata → X.specs = specs l hs →
      args.length = c.call.args.length → c.pre args K →
      p.wpH X (MeetsH (hcfg l hs c.call) [] X.base c.call (c.post args K) fun _ _ _ => False) K
        (Defs.start regs ret c.call.args args)) : HFn E Ab c :=
  hfn_cut (H := []) (q := fun _ => .quit) Nat.lt_wfRel.wf (fun _ _ _ _ _ => False)
    (fun _ _ _ _ _ => 0) hp hc (fun _ m => nomatch m) kind fl fh h
    fun _ _ _ _ _ _ _ _ _ _ _ m => nomatch m

end X64

namespace A64

@[inherit_doc X64.hcfg]
def hcfg (l : Callees) (hs : HCallees) (c : Call)
    (cut : Nat → Option (List Nat) := fun _ => none) : Cfg :=
  { cfg [] c cut with calls := calls l hs, heap := true }

/-- The code of the function in the AArch64 image keeps its contract. -/
def HFn (E : Env) (Ab : State → Prop) (d : HCallee) : Prop :=
  ∀ m f a, Library abi (program m f a) E Ab lib m f a → Transforms abi (program m f a) E Ab
    (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post

@[inherit_doc X64.Fn₀]
def HFn₀ (E : Env) (Ab : State → Prop) (d : HCallee) : Prop :=
  Transforms abi [text, rodata] E Ab (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post

theorem HFn₀.fn {E : Env} {Ab : State → Prop} {d : HCallee} (h : HFn₀ E Ab d) : HFn E Ab d :=
  fun _ _ _ _ => Transforms.more h mem_three

/-- The callers of such a function need no heap. -/
theorem fn_of_heap {E : Env} {Ab : State → Prop} {c : Callee} (h : HFn E Ab c.heap) : Fn E Ab c :=
  fun m f a L => implements_of_heap (h m f a L)

theorem hfn_cut {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {l : Callees} {hs : HCallees}
    {E : Env} {Ab : State → Prop} {c : HCallee} {H : Heads} {fuel : Nat} {p : Prog}
    {q : Nat → Prog}
    (I : List W64 → Heap → Nat → List W64 → Heap → Prop)
    (μ : List W64 → Heap → Nat → List W64 → Heap → β)
    (hp : (hcfg l hs c.call H.cut).prog c.call.args fuel = p)
    (hc : ((hcfg l hs c.call H.cut).shape c.call &&
      p.all (Exit.goes (hcfg l hs c.call H.cut) H c.call)) = true)
    (hq : ∀ d ∈ H, run (hcfg l hs c.call H.cut) fuel d.1 (d.2.state (hcfg l hs c.call H.cut)) =
      q d.1 ∧ (q d.1).all (Exit.goes (hcfg l hs c.call H.cut) H c.call) = true)
    (kind : kinds l hs = true) (fl : ∀ d ∈ l, Fn E Ab d) (fh : ∀ d ∈ hs, HFn E Ab d)
    (start : ∀ X K args regs ret, X.rom = rodata → X.specs = specs l hs →
      args.length = c.call.args.length → c.pre args K →
      p.wpH X (MeetsH (hcfg l hs c.call H.cut) H X.base c.call (c.post args K) (I args K)) K
        (Defs.start regs ret c.call.args args))
    (step : ∀ X K₀ K args regs ret, X.rom = rodata → X.specs = specs l hs →
      args.length = c.call.args.length → c.pre args K₀ → ∀ d ∈ H, ∀ vs, vs.length = d.2.size →
      I args K₀ d.1 vs K →
      (q d.1).wpH X (MeetsH (hcfg l hs c.call H.cut) H X.base c.call (c.post args K₀)
        fun off us K' => I args K₀ off us K' ∧ lt (μ args K₀ off us K') (μ args K₀ d.1 vs K)) K
        ((Defs.start regs ret c.call.args args).loop 128 vs)) : HFn E Ab c :=
  fun m f a L => HeapCalls.cut (C := hcfg l hs c.call H.cut) wf I μ hp hc hq List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl kind (fun d hd => fl d hd m f a L)
    (fun d hd => fh d hd m f a L)
    (fun X K args regs ret _ => start X K args regs ret)
    fun X K₀ K args regs ret _ => step X K₀ K args regs ret

/-- A function without a loop. -/
theorem hfn_line {l : Callees} {hs : HCallees} {E : Env} {Ab : State → Prop} {c : HCallee}
    {fuel : Nat} {p : Prog} (hp : (hcfg l hs c.call).prog c.call.args fuel = p)
    (hc : ((hcfg l hs c.call).shape c.call &&
      p.all (Exit.goes (hcfg l hs c.call) [] c.call)) = true)
    (kind : kinds l hs = true) (fl : ∀ d ∈ l, Fn E Ab d) (fh : ∀ d ∈ hs, HFn E Ab d)
    (h : ∀ X K args regs ret, X.rom = rodata → X.specs = specs l hs →
      args.length = c.call.args.length → c.pre args K →
      p.wpH X (MeetsH (hcfg l hs c.call) [] X.base c.call (c.post args K) fun _ _ _ => False) K
        (Defs.start regs ret c.call.args args)) : HFn E Ab c :=
  hfn_cut (H := []) (q := fun _ => .quit) Nat.lt_wfRel.wf (fun _ _ _ _ _ => False)
    (fun _ _ _ _ _ => 0) hp hc (fun _ m => nomatch m) kind fl fh h
    fun _ _ _ _ _ _ _ _ _ _ _ m => nomatch m

end A64

end AsIf.Machine
