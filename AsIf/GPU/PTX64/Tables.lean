import AsIf.GPU.PTX64.Proof
import AsIf.Machine.Loop

/-!
Functions that use more than one table.

A module has its tables at unrelated addresses. The program of a function has one base, the address
of its first table, and a load from there is an entry of the table. The address of the table `k+1`
is in the register `tableAt (k+1)` at the start, and a load from there is a read of the memory.

`Others W f mem rd wr regs` says what the start state has to do with these tables: a read is an
entry of the table, at each place of the program, because nothing may write there.
`fulfils_of_tables` and `fulfils_cut_tables` are `fulfils_of` and `fulfils_cut` with this as one
more hypothesis for the proof about the program. For that `transforms_in` and `transforms_cut_in`
prove again what `transforms` and `transforms_cut` of `AsIf.Machine.Sym` do, for one start state,
and tell in addition that the memory of the program is the memory of this state.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine Sym AsIf.Math64

/-! ## The tables in memory -/

/-- The table `t` is at the address `a`. -/
structure Table.Held (t : Table) (a : W64) (mem : Mem) (rd wr : Nat → Bool) : Prop where
  align : a.toNat % t.align = 0
  room : a.toNat + t.size ≤ 2^64
  wr : ∀ i, i < t.size → wr (a.toNat + i) = false
  read : ∀ n (p : W64), p.toNat + n ≤ t.size →
    allowed rd (a + p).toNat n = true ∧ mem.word n (a + p) = t.chunk.get n p

/-- The tables of `f` after the first one are where the registers say. -/
def Others (W : World) (f : Func) (mem : Mem) (rd wr : Nat → Bool) (regs : Defs) : Prop :=
  ∀ k t, t ∈ W.tables → f.tables[k+1]? = some t.name →
    t.Held (regs (tableAt (k+1))) mem rd wr

/-- From a start state `s` to a later memory `mem`. -/
theorem others {W : World} {f : Func} {s : State} {R : Rest} {mem : Mem} {regs : Defs}
    (l : W.Loaded (R.of s)) (n : Named W f s)
    (e : ∀ k, regs (tableAt (k+1)) = s.reg (tableAt (k+1)))
    (m : ∀ a, R.rd a = true → R.wr a = false → mem a = s.mem a) :
    Others W f mem R.rd R.wr regs := by
  intro k t ht hk
  rw [e k, n k _ hk]
  have ⟨al, room, bytes⟩ := l t ht
  have sum : t.chunk.off + t.chunk.size = t.size := Nat.zero_add _
  have place {i : Nat} (u : i < t.chunk.off + t.chunk.size) := bytes i (Nat.lt_of_lt_of_eq u sum)
  have h : t.chunk.Loaded { W.env f with base := W.addr t.name, size := t.size } R.rd R.wr s.mem :=
    ⟨Nat.le_of_eq sum, fun _ => Nat.le_trans (Nat.le_of_eq (congrArg _ sum)) room,
      fun _ _ u => (place u).1, fun _ _ u => (place u).2.1, fun i _ u => (place u).2.2⟩
  refine ⟨al, room, fun i lt => (bytes i lt).2.1, fun n p u => ?_⟩
  have ⟨a, v⟩ := (h.later m).access (p := p) (n := n) (Nat.zero_le _)
    (Nat.le_trans u (Nat.le_of_eq sum.symm))
  exact ⟨a, congrArg (BitVec.ofNat 64) v⟩

/-! ## A program from one start state -/

section
variable {C : Cfg} {E : Env} {c : Call} {fuel : Nat} {p : Prog} {P : List Chunk}
  {Ab : State → Prop} {S : Specs} {s : State} {args : List W64} {R : Rest} {K₀ : Heap}

/-- What the program has of the start state `s`, with the memory `R` that is not the heap. -/
structure From (s : State) (R : Rest) (X : Ctx) : Prop where
  rd : X.rd = R.rd
  wr : X.wr = R.wr
  mem : ∀ a, R.rd a = true → R.wr a = false → X.mem a = s.mem a

-- else the unifier computes the 112 registers
attribute [local irreducible] startOf in
/-- `transforms` for one start state. -/
theorem transforms_in {post : List W64 → Heap → Prop} (hp : C.prog c.args fuel = p)
    (hc : C.checksH c p = true) (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Keeps C.abi P E Ab S (E.base + BitVec.ofNat 64 off) d)
    (imports : Imported C P E Ab S) (pc : s.pc = E.base + BitVec.ofNat 64 C.entry)
    (ready : Ready C.abi P E c.frame (R.of s)) (ha : Args s c.args args) (heap : K₀.In R s)
    (h : ∀ X : HCtx, X.base = E.base → X.rom = C.rom → X.specs = S → From s R X →
      p.wpH X (Makes X.base c post) K₀ (Defs.start (C.regs E s) (C.abi.back s) c.args args)) :
    Machine.Reach C.abi.dec E (fun t => Ab t ∨ ∃ vs K, Returned C.abi c (R.of s) (R.of t) ∧
      K.In R t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧ post vs K) s := by
  have ⟨all, ch⟩ := Cfg.checked hc
  let X : HCtx :=
    ⟨⟨E.base, s.mem, R.rd, R.wr, s.ctl, C.rom, S.fn, S.pre⟩, S.hpre, S.hpost, R.live⟩
  have slots := imports.links (X := X) (s := s) (args := args) (ret := C.abi.back s) ch rfl
    ready.program
  have st := ch.starts (s := s) args fun r lt => imports.regs (E := E) lt
  have inv := ch.inv (X := X) ready heap rfl rfl rfl rfl code rom st (fun p m => (slots p m).1)
    (fun r lt => Defs.start_same (by omega) (imports.regs lt) ha)
    fun r v e => start_get (d := C.depth) (Nat.le_refl _) e
  have w := Prog.all_wp all (h X rfl rfl rfl ⟨rfl, rfl, fun _ _ _ => rfl⟩)
  rw [← hp, prog_eq] at w
  refine (run_sound (P := P) (Ab := Ab) (Links.mk (X := X) ready.program calls
    fun p m => (slots p m).2) inv pc w).mono fun t o => ?_
  rcases o with ab | ⟨K', e, ρ', m, ⟨ret, vs, len, good, hpost⟩, g, ends⟩
  · exact .inl ab
  refine .inr ⟨vs, K', ch.returned (X := X) rfl rfl st g.2 ends ret, ends.heap, len, ?_, hpost⟩
  simp only [Exit.returns, Bool.and_eq_true] at ret
  exact good_results ends.regs ret.2 good

attribute [local irreducible] startOf in
/-- `transforms_cut` for one start state. -/
theorem transforms_cut_in {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {H : Heads}
    {q : Nat → Prog} {post : List W64 → Heap → Prop} (I : Nat → List W64 → Heap → Prop)
    (μ : Nat → List W64 → Heap → β) (hp : C.prog c.args fuel = p) (hc : C.shape c = true)
    (hg : p.all (Exit.goes C H c) = true)
    (hq : ∀ d ∈ H, run C fuel d.1 (d.2.state C) = q d.1 ∧ (q d.1).all (Exit.goes C H c) = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Keeps C.abi P E Ab S (E.base + BitVec.ofNat 64 off) d)
    (imports : Imported C P E Ab S) (pc : s.pc = E.base + BitVec.ofNat 64 C.entry)
    (ready : Ready C.abi P E c.frame (R.of s)) (ha : Args s c.args args) (heap : K₀.In R s)
    (start : ∀ X : HCtx, X.base = E.base → X.rom = C.rom → X.specs = S → From s R X →
      p.wpH X (MeetsH C H X.base c post I) K₀
        (Defs.start (C.regs E s) (C.abi.back s) c.args args))
    (step : ∀ (X : HCtx) K, X.base = E.base → X.rom = C.rom → X.specs = S → From s R X →
      ∀ d ∈ H, ∀ vs, vs.length = d.2.size → I d.1 vs K →
      (q d.1).wpH X (MeetsH C H X.base c post fun off us K' => I off us K' ∧
        lt (μ off us K') (μ d.1 vs K)) K
        ((Defs.start (C.regs E s) (C.abi.back s) c.args args).loop 128 vs)) :
    Machine.Reach C.abi.dec E (fun t => Ab t ∨ ∃ vs K, Returned C.abi c (R.of s) (R.of t) ∧
      K.In R t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧ post vs K) s := by
  have ch := Cfg.shape_checked hc
  let X (m : Mem) : HCtx :=
    ⟨⟨E.base, m, R.rd, R.wr, s.ctl, C.rom, S.fn, S.pre⟩, S.hpre, S.hpost, R.live⟩
  have st := ch.starts (s := s) args fun r lt => imports.regs (E := E) lt
  have slots {t : State} (loaded : ∀ d ∈ P, d.Loaded E R.rd R.wr t.mem) :=
    imports.links (X := X t.mem) (s := t) (args := args) (ret := C.abi.back s) ch rfl loaded
  have links {t : State} (kept : Kept C c.frame (R.of s) t) : Links C E (X t.mem) P Ab :=
    have loaded := fun d m => (ready.program d m).later kept.same
    ⟨loaded, calls, fun p m => (slots loaded p m).2⟩
  have key : ∀ (b : β) (off : Nat) (h : Head) (vs : List W64) (K : Heap) (t : State),
      H.find off = some h → I off vs K → vs.length = h.size → μ off vs K = b →
      t.pc = E.base + BitVec.ofNat 64 off →
      Inv C E (X t.mem) K (h.state C)
        ((Defs.start (C.regs E s) (C.abi.back s) c.args args).loop 128 vs) t →
      Kept C c.frame (R.of s) t →
      Machine.Reach C.dec E (fun t => Ab t ∨ ∃ vs K, Returned C.abi c (R.of s) (R.of t) ∧
        K.In R t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
        post vs K) t := by
    intro b
    induction b using wf.induction with
    | _ b ih =>
      intro off h vs K t hh hi hl hb hpc inv kept
      have m := Heads.find_mem hh
      have ⟨eq, goes⟩ := hq _ m
      have w := step (X t.mem) K rfl rfl rfl ⟨rfl, rfl, kept.same⟩ _ m vs hl hi
      rw [← eq] at w goes
      refine (piece (X := X t.mem) ch ready rfl st (fun i lt => Defs.loop_lt lt) (links kept) kept
        rfl inv hpc goes w).trans fun u hu => ?_
      rcases hu with ab | ⟨off', h', us, K', hh', ⟨hi', hlt⟩, hl', pc', inv', kept'⟩ | ret
      · exact .done (.inl ab)
      · exact ih _ (hb ▸ hlt) off' h' us K' u hh' hi' hl' rfl pc' inv' kept'
      · exact .done (.inr ret)
  have inv := ch.inv (X := X s.mem) ready heap rfl rfl rfl rfl code rom st
    (fun p m => (slots (t := s) ready.program p m).1)
    (fun r lt => Defs.start_same (by omega) (imports.regs lt) ha)
    fun r v e => start_get (d := C.depth) (Nat.le_refl _) e
  have w := start (X s.mem) rfl rfl rfl ⟨rfl, rfl, fun _ _ _ => rfl⟩
  rw [← hp, prog_eq] at w hg
  have same : Kept C c.frame (R.of s) s := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine (piece (X := X s.mem) ch ready rfl st (fun _ _ => rfl) (links same) same rfl inv pc hg
    w).trans fun u hu => ?_
  rcases hu with ab | ⟨off', h', us, K', hh', hi', hl', pc', inv', kept'⟩ | ret
  · exact .done (.inl ab)
  · exact key _ off' h' us K' u hh' hi' hl' rfl pc' inv' kept'
  · exact .done (.inr ret)

/-- The registers of the start state, for a program without slots of the linker. -/
theorem regs_none (no : C.imports = []) : C.regs E s = s.reg := by
  funext r
  unfold Cfg.regs Cfg.import?
  rw [no]
  rfl

variable {cpre : Nat → List W64 → Prop} {fn : Nat → Nat → List W64 → W64}
  {f : Nat → List W64 → W64}

/-- `implements_at` for one start state and any heap `K₀`. -/
theorem implements_in (hp : C.prog c.args fuel = p) (hc : C.checks c p = true) (code : C.code ∈ P)
    (rom : C.rom ∈ P) (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (pc : s.pc = E.base + BitVec.ofNat 64 C.entry) (ready : Ready C.abi P E c.frame (R.of s))
    (ha : Args s c.args args) (heap : K₀.In R s)
    (h : ∀ (X : Ctx) ret, X.base = E.base → X.rom = C.rom → X.fn = fn → X.pre = cpre →
      From s R X → args.length = c.args.length →
      p.wp X (Good X.base c f args) (Defs.start s.reg ret c.args args)) :
    Machine.Reach C.abi.dec E (fun t => Ab t ∨ ∃ vs K, Returned C.abi c (R.of s) (R.of t) ∧
      K.In R t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
      vs = outcomes c f args ∧ K = K₀) s := by
  have ⟨hc, no⟩ := Cfg.checks_shape hc
  refine transforms_in hp hc code rom (keeps_calls calls) (.none no) pc ready ha heap
    fun X hb hr hs x => ?_
  rw [regs_none no]
  exact Prog.wpH_mono (fun _ _ _ ⟨k, good⟩ => good.makes k) <| Prog.wp_heap <|
    h X.toCtx _ hb hr (congrArg Specs.fn hs) (congrArg Specs.pre hs) x (args_length ha)

/-- `implements_cut_at` for one start state and any heap `K₀`. -/
theorem implements_cut_in {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {H : Heads}
    {q : Nat → Prog} (I : Nat → List W64 → Prop) (μ : Nat → List W64 → β)
    (hp : C.prog c.args fuel = p) (hc : C.fine c = true) (hg : p.all (Exit.goes C H c) = true)
    (hq : ∀ d ∈ H, run C fuel d.1 (d.2.state C) = q d.1 ∧ (q d.1).all (Exit.goes C H c) = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P) (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (pc : s.pc = E.base + BitVec.ofNat 64 C.entry) (ready : Ready C.abi P E c.frame (R.of s))
    (ha : Args s c.args args) (heap : K₀.In R s)
    (start : ∀ (X : Ctx) ret, X.base = E.base → X.rom = C.rom → X.fn = fn → X.pre = cpre →
      From s R X → args.length = c.args.length →
      p.wp X (Meets C H X.base c f args I) (Defs.start s.reg ret c.args args))
    (step : ∀ (X : Ctx) ret, X.base = E.base → X.rom = C.rom → X.fn = fn → X.pre = cpre →
      From s R X → args.length = c.args.length → ∀ d ∈ H, ∀ vs, vs.length = d.2.size → I d.1 vs →
      (q d.1).wp X (Meets C H X.base c f args fun off us => I off us ∧ lt (μ off us) (μ d.1 vs))
        ((Defs.start s.reg ret c.args args).loop 128 vs)) :
    Machine.Reach C.abi.dec E (fun t => Ab t ∨ ∃ vs K, Returned C.abi c (R.of s) (R.of t) ∧
      K.In R t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
      vs = outcomes c f args ∧ K = K₀) s := by
  have ⟨hc, no⟩ := Cfg.fine_shape hc
  refine transforms_cut_in wf (fun off vs K => I off vs ∧ K = K₀) (fun off vs _ => μ off vs) hp hc
    hg hq code rom (keeps_calls calls) (.none no) pc ready ha heap (fun X hb hr hs x => ?_)
    fun X K hb hr hs x d m vs hl hi => ?_
  · rw [regs_none no]
    exact Prog.wpH_mono (fun _ _ _ ⟨k, meets⟩ => meets.heap k) <| Prog.wp_heap <|
      start X.toCtx _ hb hr (congrArg Specs.fn hs) (congrArg Specs.pre hs) x (args_length ha)
  · obtain ⟨hi, rfl⟩ := hi
    rw [regs_none no]
    refine Prog.wpH_mono (fun _ _ _ ⟨k, meets⟩ => (meets.heap k).imp ?_) <| Prog.wp_heap <|
      step X.toCtx _ hb hr (congrArg Specs.fn hs) (congrArg Specs.pre hs) x (args_length ha) d m
        vs hl hi
    exact fun _ _ _ ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩

end

/-! ## The contract -/

/-- `fulfils`, where the proof about the program knows the start state. -/
theorem fulfils_from {W : World} {f : Func} {c : Spec} {calls : List Callee} {keep : List Nat}
    {rom : Chunk} {align : Nat} (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls)
    (hr : Rom W f rom align)
    (h : (W.env f).base.toNat % align = 0 → ∀ (s : State) (args : List W64) (R : Rest) (K : Heap),
      s.pc = (W.env f).base + BitVec.ofNat 64 0 →
      Ready (abi f (calls.map Callee.heap)) [⟨f.code.length, 0, 0⟩, rom]
        (outer W f (calls.map Callee.heap) keep) f.size (R.of s) →
      Args s c.args args → K.In R s → c.pre args → W.Loaded (R.of s) → Named W f s →
      Machine.Reach (abi f (calls.map Callee.heap)).dec (outer W f (calls.map Callee.heap) keep)
        (fun t => Over W f t ∨ ∃ vs h',
          Returned (abi f (calls.map Callee.heap)) (f.call c) (R.of s) (R.of t) ∧ h'.In R t ∧
          vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
          vs = outcomes (f.call c) c.f args ∧ h' = K) s) :
    Fulfils W f c := by
  refine (hfulfils_from (c := c.heap) fit lk hr
    fun al s args R K pc ready ha i hp ld nm => ?_).plain
  refine (h al s args R K pc ready ha i hp.1 ld nm).mono fun t => Or.imp id ?_
  rintro ⟨vs, K', r, i', len, res, rfl, rfl⟩
  exact ⟨_, K', r, i', len, res, ⟨rfl, rfl⟩, hp.2⟩

/-- `fulfils_of` for a function with more than one table. `ptx_goal` gives the tables together with
the alignment of the first table. -/
theorem fulfils_of_tables {W : World} {f : Func} {c : Spec} {calls : List Callee}
    {keep : List Nat} {rom : Chunk} {align depth fuel : Nat} {loose : List (Nat × Nat)} {p : Prog}
    (hp : (f.cfg calls keep rom (fun _ => none) depth (f.call c) loose).prog c.args fuel = p)
    (hc : (f.cfg calls keep rom (fun _ => none) depth (f.call c) loose).checks (f.call c) p = true)
    (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls) (hr : Rom W f rom align)
    (h : ∀ (base : W64) (mem : Mem) (rd wr : Nat → Bool) (ctl : W64) (regs : Defs) (ret : W64)
      (args : List W64), base.toNat % align = 0 ∧ Others W f mem rd wr regs →
      args.length = c.args.length → c.pre args →
      p.wp ⟨base, mem, rd, wr, ctl, rom, (callees keep 0 calls).fn, (callees keep 0 calls).need⟩
        (Good base (f.call c) c.f args) (Defs.start regs ret (f.call c).args args)) :
    Fulfils W f c := by
  refine fulfils_from fit lk hr fun al s args R K pc ready ha i hpre ld nm =>
    implements_in (C := f.cfg calls keep rom (fun _ => none) depth (f.call c) loose) hp hc
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls (linked (f.fits_iff fit).many)) pc ready ha i ?_
  rintro ⟨base, mem, rd, wr, ctl, _, _, _⟩ ret hb rfl rfl rfl ⟨rfl, rfl, hm⟩ hl
  exact h base mem R.rd R.wr ctl s.reg ret args
    ⟨by rw [show base = _ from hb]; exact al, others ld nm (fun _ => rfl) hm⟩ hl hpre

/-- `fulfils_cut` for a function with more than one table. -/
theorem fulfils_cut_tables {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {W : World}
    {f : Func} {c : Spec} {calls : List Callee} {keep : List Nat} {rom : Chunk}
    {align depth fuel : Nat} {loose : List (Nat × Nat)} {H : Heads} {p : Prog} {q : Nat → Prog}
    (I : List W64 → Nat → List W64 → Prop) (μ : List W64 → Nat → List W64 → β)
    (hp : (f.cfg calls keep rom H.cut depth (f.call c) loose).prog c.args fuel = p)
    (hc : (f.cfg calls keep rom H.cut depth (f.call c) loose).fine (f.call c) = true)
    (hg : p.all (Exit.goes (f.cfg calls keep rom H.cut depth (f.call c) loose) H (f.call c)) = true)
    (hq : ∀ d ∈ H, run (f.cfg calls keep rom H.cut depth (f.call c) loose) fuel d.1
        (d.2.state (f.cfg calls keep rom H.cut depth (f.call c) loose)) = q d.1 ∧
      (q d.1).all (Exit.goes (f.cfg calls keep rom H.cut depth (f.call c) loose) H (f.call c)) =
        true)
    (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls) (hr : Rom W f rom align)
    (start : ∀ X args regs ret, X.base.toNat % align = 0 → X.rom = rom →
      X.fn = (callees keep 0 calls).fn → X.pre = (callees keep 0 calls).need →
      Others W f X.mem X.rd X.wr regs → args.length = c.args.length → c.pre args →
      p.wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c) loose) H X.base (f.call c) c.f args
        (I args)) (Defs.start regs ret c.args args))
    (step : ∀ X args regs ret, X.base.toNat % align = 0 → X.rom = rom →
      X.fn = (callees keep 0 calls).fn → X.pre = (callees keep 0 calls).need →
      Others W f X.mem X.rd X.wr regs → args.length = c.args.length → c.pre args →
      ∀ d ∈ H, ∀ vs, vs.length = d.2.size → I args d.1 vs →
      (q d.1).wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c) loose) H
        X.base (f.call c) c.f args fun off us => I args off us ∧ lt (μ args off us) (μ args d.1 vs))
        ((Defs.start regs ret c.args args).loop 128 vs)) :
    Fulfils W f c := by
  refine fulfils_from fit lk hr fun al s args R K pc ready ha i hpre ld nm => ?_
  have tables {X : Ctx} (x : From s R X) : Others W f X.mem X.rd X.wr s.reg := by
    rw [x.rd, x.wr]
    exact others ld nm (fun _ => rfl) x.mem
  exact implements_cut_in (C := f.cfg calls keep rom H.cut depth (f.call c) loose) wf (I args)
    (μ args) hp hc hg hq List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls (linked (f.fits_iff fit).many)) pc ready ha i
    (fun X ret hb hr hf hq x hl => start X args s.reg ret
      (by rw [show X.base = _ from hb]; exact al) hr hf hq (tables x) hl hpre)
    fun X ret hb hr hf hq x hl => step X args s.reg ret
      (by rw [show X.base = _ from hb]; exact al) hr hf hq (tables x) hl hpre

/-- `fulfils_of_loops` for a function with more than one table. A goal gives the tables before it is
opened: `ptx_loop_goal`. -/
theorem fulfils_of_loops_tables {W : World} {f : Func} {c : Spec} {calls : List Callee}
    {keep : List Nat} {rom : Chunk} {align depth fuel : Nat} {H : Heads} {p : Prog} {S : List Piece}
    (L : Lifted (f.cfg calls keep rom H.cut depth (f.call c)) fuel (f.call c) H p S)
    (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls) (hr : Rom W f rom align)
    (I : List W64 → Nat → List W64 → Prop) (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rom → X.fn = (callees keep 0 calls).fn →
      X.pre = (callees keep 0 calls).need → args.length = c.args.length → c.pre args →
      X.base.toNat % align = 0 ∧ Others W f X.mem X.rd X.wr regs →
      p.wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c)) H X.base (f.call c) c.f args
        (I args)) (Defs.start regs ret (f.call c).args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rom →
      X.fn = (callees keep 0 calls).fn → X.pre = (callees keep 0 calls).need →
      args.length = c.args.length → c.pre args → ∀ vs, vs.length = s.head.size → I args s.off vs →
      X.base.toNat % align = 0 ∧ Others W f X.mem X.rd X.wr regs →
      s.prog.wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c)) H X.base (f.call c) c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret (f.call c).args args).loop 128 vs)) S) : Fulfils W f c := by
  have find : ∀ d ∈ H, ∃ s ∈ S, d = (s.off, s.head) := fun d m => by
    rw [← L.heads] at m
    obtain ⟨s, ms, e⟩ := List.mem_map.1 m
    exact ⟨s, ms, e.symm⟩
  refine fulfils_cut_tables (q := progAt S) Nat.lt_wfRel.wf I μ L.start L.fine L.goes ?_ fit lk hr
    (fun X args regs ret al h1 h2 h3 o h4 h5 => start X args regs ret h1 h2 h3 h4 h5 ⟨al, o⟩) ?_
  · intro d m
    obtain ⟨s, ms, rfl⟩ := find d m
    dsimp only
    rw [progAt_mem L.once ms]
    exact L.steps.of_mem ms
  · intro X args regs ret al h1 h2 h3 o h4 h5 d m vs hv hi
    obtain ⟨s, ms, rfl⟩ := find d m
    dsimp only at hv hi ⊢
    rw [progAt_mem L.once ms]
    exact step.of_mem ms X args regs ret h1 h2 h3 h4 h5 vs hv hi ⟨al, o⟩

namespace Start
open Lean Meta Elab Tactic

/-- Split the hypothesis with the alignment of the first table and the other tables into `align` and
`tables`. -/
def splitTables : TacticM Unit := withMainContext do
  for d in ← getLCtx do
    if d.type.isAppOfArity ``And 2 && d.type.appArg!.isAppOf ``Others then
      let #[g] ← (← getMainGoal).cases d.fvarId | throwError "the tables have more than one case"
      let m ← g.mvarId.rename g.fields[0]!.fvarId! `align
      replaceMainGoal [← m.rename g.fields[1]!.fvarId! `tables]
      return
  throwError "no hypothesis about the tables"

/-- `Goal.loopGoal`, with the hypotheses `align` and `tables`. -/
def loopGoal (ids : Array Ident) (vs : Option (Array Ident)) : TacticM Unit := do
  evalTactic (← `(tactic| refine goal_at ?_))
  let (hs, g) ← (← getMainGoal).introN 7
  replaceMainGoal [g]
  Goal.nameList ids
  let (h, g) ← (← getMainGoal).intro `hp
  let (_, g) ← Goal.openPre g h
  replaceMainGoal [g]
  if let some vs := vs then
    Goal.nameList vs
    let (h, g) ← (← getMainGoal).intro `inv
    let (_, g) ← Goal.openPre g h
    replaceMainGoal [g]
  let (_, g) ← (← getMainGoal).intro `tables
  let g ← Goal.goalMeets g
  replaceMainGoal [← Goal.tidy g hs]
  splitTables
  evalTactic (← `(tactic| dsimp only at $(mkIdent `align):ident $(mkIdent `tables):ident))

end Start

/-- `machine_goal [a, b]` and `machine_goal [a, b] [x, y]` for the goals of
`fulfils_of_loops_tables`, with the hypotheses `align` and `tables`. -/
syntax "ptx_loop_goal" " [" ident,* "]" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ptx_loop_goal [$ids,*]) => Start.loopGoal ids.getElems none
  | `(tactic| ptx_loop_goal [$ids,*] [$vs,*]) => Start.loopGoal ids.getElems (some vs.getElems)

end AsIf.GPU.PTX64
