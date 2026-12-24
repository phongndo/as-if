import AsIf.Machine.Sound.Run

/-!
A function computes `f` if the conditions of its program hold and its ends are `Good`. The kernel
evaluates the program from the bytes and checks what `Cfg.checks` lists.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

variable {X : Ctx} {Q : Exit → Defs → Prop} {C : Cfg} {E : Env} {s t : State}
  {ρ ρ' : Defs} {n : Nat} {x y : W64}

/-! The start -/

theorem Defs.start_other {regs : Defs} {ret : W64} {r : Nat} (h : r ≠ 127) :
    ∀ {l : List (Nat × Tag)} {vs : List W64}, (∀ a ∈ l, a.1 ≠ r) →
      Defs.start regs ret l vs r = regs r
  | [], vs, _ => by cases vs <;> exact Defs.set_ne _ _ h
  | _::_, [], _ => Defs.set_ne _ _ h
  | (q, _)::l, v::vs, n => by
    unfold Defs.start
    rw [Defs.set_ne _ _ fun e => n (q, _) List.mem_cons_self e.symm]
    exact start_other h fun a m => n a (List.mem_cons_of_mem _ m)

theorem Defs.start_ret {regs : Defs} {ret : W64} :
    ∀ {l : List (Nat × Tag)} {vs : List W64}, (∀ a ∈ l, a.1 < 112) →
      Defs.start regs ret l vs 127 = ret
  | [], vs, _ => by cases vs <;> exact Defs.set_same _ _ _
  | _::_, [], _ => Defs.set_same _ _ _
  | (q, _)::l, v::vs, n => by
    unfold Defs.start
    have := n (q, _) List.mem_cons_self
    rw [Defs.set_ne _ _ (by dsimp only at this; omega)]
    exact start_ret fun a m => n a (List.mem_cons_of_mem _ m)

/-- The tag of a register at the start. -/
def tagOf (l : List (Nat × Tag)) (r : Nat) : Tag :=
  ((l.find? fun p => Nat.beq p.1 r).map (·.2)).getD .word

theorem Defs.start_same {ret : W64} {r : Nat} (h : r ≠ 127) :
    ∀ {l : List (Nat × Tag)} {vs : List W64}, Args s l vs →
      (tagOf l r).Same (s.reg r) (Defs.start s.reg ret l vs r)
  | [], [], _ => (Defs.set_ne _ _ h).symm
  | (q, t)::l, v::vs, ⟨a, as⟩ => by
    unfold Defs.start tagOf
    by_cases e : q = r
    · subst e
      simp only [List.find?, Nat.beq_refl, Option.map, Option.getD, Defs.set_same]
      exact a
    · have b : Nat.beq q r = false := Bool.eq_false_iff.2 fun h => e (Nat.eq_of_beq_eq_true h)
      simp only [List.find?, b]
      rw [Defs.set_ne _ _ (Ne.symm e)]
      exact start_same h as

theorem start_get {d : Nat} {l : List (Nat × Tag)} : ∀ {k r : Nat} {v : SV}, k ≤ 112 →
    (startOf d l k).get r = some v → r < k ∧ v = ⟨tagOf l r, 64, .node r⟩
  | 0, r, v, _, h => by simp only [startOf, Map.get_empty] at h; cases h
  | k+1, r, v, le, h => by
    unfold startOf at h
    rcases Map.get_of_put h with ⟨e, h⟩ | ⟨_, h⟩
    · cases h
      exact ⟨by omega, by rw [e]; rfl⟩
    · exact (start_get (by omega) h).imp (by omega) id

/-! The end -/

theorem look_mem : ∀ {l : List (Nat × SV)} {r : Nat} {v : SV}, look l r = some v → (r, v) ∈ l
  | [], _, _, h => by cases h
  | (q, w)::l, r, v, h => by
    unfold look at h
    cases b : Nat.beq q r with
    | true =>
      dsimp only at h
      rw [b] at h
      cases h
      rw [Nat.eq_of_beq_eq_true b]
      exact List.mem_cons_self
    | false =>
      dsimp only at h
      rw [b] at h
      exact List.mem_cons_of_mem _ (look_mem h)

theorem Tag.link {a b : Tag} {z : W64} (h : a.le b = true) (e : a.Same x y) (g : b.Same y z) :
    b.Same x z := by
  cases a <;> cases b <;> first
    | (cases h; done)
    | (cases (show x = y from e); exact g)
    | exact (show lo x = lo y from e).trans g
    | (simp only [Tag.Same] at e g ⊢
       rcases e with e | e <;> rcases g with g | g
       · exact .inl (e.trans g)
       · exact .inr ⟨e ▸ g.1, g.2⟩
       · exact .inr ⟨e.1, g ▸ e.2⟩
       · exact .inr ⟨e.1, g.2⟩)
    | (simp only [Tag.Same] at e g ⊢; rw [e]; exact g)

theorem good_results {B : W64} {f : Nat → List W64 → W64} {args : List W64} {e : Exit}
    (regs : ∀ r v, (r, v) ∈ e.regs → ∃ n, v.Ok B ρ n (t.reg r)) :
    ∀ {l : List (Nat × Tag × Nat)} {j : Nat}, (l.all fun p => match look e.regs p.1 with
        | some v => v.tag.le p.2.1
        | none => false) = true → GoodFrom B f args e ρ j l → Results t (f · args) j l
  | [], _, _, _ => trivial
  | (r, k, b)::l, j, c, ⟨⟨same, lt⟩, more⟩ => by
    rw [List.all_cons, Bool.and_eq_true] at c
    refine ⟨?_, lt, good_results regs c.2 more⟩
    have c := c.1
    dsimp only at c
    split at c
    · rename_i v hv
      obtain ⟨n, ok⟩ := regs r v (look_mem hv)
      have e1 : (e.at r).eval B ρ = v.val.eval B ρ := by simp only [Exit.at, hv]
      rw [e1] at same
      -- both relations go through the value of the register
      exact Tag.link c ok.same same
    · cases c

theorem Prog.all_wp {f : Exit → Bool} : ∀ {p : Prog} {ρ : Defs}, p.all f = true → p.wp X Q ρ →
    p.wp X (fun e ρ => f e = true ∧ Q e ρ) ρ
  | .bind _ _ k, _, a, h => all_wp (p := k) a h
  | .need _ k, _, a, h => ⟨h.1, all_wp (p := k) a h.2⟩
  | .any _ _ k, _, a, h => fun b g => all_wp (p := k) a (h b g)
  | .test c y n, ρ, a, h => by
    simp only [Prog.all, Bool.and_eq_true] at a
    unfold Prog.wp at h ⊢
    cases z : c.eval X.base ρ == 0#64 with
    | true => rw [z] at h; exact all_wp (p := n) a.2 h
    | false => rw [z] at h; exact all_wp (p := y) a.1 h
  | .stop _, _, a, h => ⟨a, h⟩
  | .quit, _, _, _ => trivial
  | .fail _, _, _, h => h.elim

/-- A function that writes only to its frame, or writes the return address back, leaves the rest of
the memory. -/
theorem frame_holds {lo hi : Nat} {ws : List Write} {m : Mem} (h : Holds X ρ n ws m)
    (c : ∀ w ∈ ws, (lo ≤ (w.addr.eval X.base ρ).toNat ∧ (w.addr.eval X.base ρ).toNat + w.n ≤ hi) ∨
      ∃ v, w.sv = some v ∧ v.tag = .word ∧
        v.val.eval X.base ρ =
          BitVec.ofNat 64 (X.mem.read (w.addr.eval X.base ρ).toNat w.n) ∧ w.n ≤ 8) :
    ∀ a, X.rd a = true → (a < lo ∨ hi ≤ a) → m a = X.mem a := by
  induction ws generalizing m with
  | nil => exact fun a r _ => h a r
  | cons w ws ih =>
    intro a r o
    obtain ⟨_, room, m', hm, hw⟩ := h
    have old := ih hm (fun w m => c w (List.mem_cons_of_mem _ m)) a r o
    rcases c w List.mem_cons_self with ⟨l, u⟩ | ⟨v, ev, tv, e, le⟩
    · cases hv : w.sv with
      | none => rw [hv] at hw; exact (hw a r (by omega)).trans old
      | some v =>
        rw [hv] at hw
        obtain ⟨x, _, _, _, hw⟩ := hw
        rw [hw a r, Mem.write_out _ _ (by omega), old]
    · rw [ev] at hw
      obtain ⟨x, ok, _, _, hw⟩ := hw
      rw [hw a r, ok.word tv, e, Mem.toNat_read _ _ le]
      by_cases i : (w.addr.eval X.base ρ).toNat ≤ a ∧ a < (w.addr.eval X.base ρ).toNat + w.n
      · rw [show m'.write (w.addr.eval X.base ρ).toNat w.n
            (X.mem.read (w.addr.eval X.base ρ).toNat w.n) a =
            X.mem.write (w.addr.eval X.base ρ).toNat w.n
              (X.mem.read (w.addr.eval X.base ρ).toNat w.n) a by simp only [Mem.write, old],
          Mem.write_read]
      · rw [Mem.write_out _ _ (by omega), old]

/-! The contract -/

theorem args_length : ∀ {l : List (Nat × Tag)} {vs : List W64}, Args s l vs → vs.length = l.length
  | [], [], _ => rfl
  | _::_, _::_, ⟨_, h⟩ => congrArg (· + 1) (args_length h)

theorem beq_ne {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

/-- What the checks of a function say. -/
structure Checked (C : Cfg) (c : Call) : Prop where
  frame : C.frame ≤ c.frame
  sp : C.sp < 112
  keep : ∀ r ∈ c.keep, r < 112 ∧ r ≠ C.sp ∧ ∀ a ∈ c.args, a.1 ≠ r
  args : ∀ a ∈ c.args, a.1 < 112 ∧ a.1 ≠ C.sp ∧ C.link ≠ some a.1
  stacked : C.link = none → C.ret = 127
  linked : ∀ l, C.link = some l → C.ret = l ∧ l < 112
  back : c.back = true

theorem Cfg.fine_checked {c : Call} (h : C.fine c = true) : Checked C c := by
  simp only [Cfg.fine, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq,
    Bool.not_eq_true', decide_eq_true_eq, beq_ne] at h
  obtain ⟨⟨⟨⟨⟨le, sp⟩, keep⟩, args⟩, link⟩, back⟩ := h
  refine ⟨le, sp, fun r m => ⟨(keep r m).1.1, (keep r m).1.2, (keep r m).2⟩,
    fun a m => ⟨(args a m).1.1, (args a m).1.2, (args a m).2⟩, fun e => ?_, fun l e => ?_, back⟩
  · simpa only [e, Nat.beq_eq] using link
  · simp only [e, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at link
    exact link.1

theorem Cfg.checked {c : Call} {p : Prog} (h : C.checks c p = true) :
    p.all (Exit.returns C c) = true ∧ Checked C c :=
  (Bool.and_eq_true _ _ ▸ h : _ ∧ _).imp id fine_checked

/-- The definitions at the start, for a function that is called in the state `s`. -/
structure Starts (C : Cfg) (c : Call) (s : State) (ρ : Defs) : Prop where
  sp : ρ C.sp = s.reg C.sp
  ret : ρ C.ret = C.abi.back s
  back : ρ 127 = C.abi.back s
  keep : ∀ r ∈ c.keep, ρ r = s.reg r

theorem Checked.starts {c : Call} (h : Checked C c) (args : List W64) :
    Starts C c s (Defs.start s.reg (C.abi.back s) c.args args) := by
  have sp := h.sp
  have back : Defs.start s.reg (C.abi.back s) c.args args 127 = C.abi.back s :=
    Defs.start_ret fun a m => (h.args a m).1
  refine ⟨Defs.start_other (by omega) fun a m => (h.args a m).2.1, ?_, back, fun r m =>
    Defs.start_other (by have := (h.keep r m).1; omega) (h.keep r m).2.2⟩
  cases hl : C.link with
  | none => rw [h.stacked hl, back]
  | some l =>
    have ⟨e, lt⟩ := h.linked l hl
    rw [e, Defs.start_other (by omega) fun a m e => (h.args a m).2.2 (by rw [hl, e])]
    simp only [Abi.back, Cfg.abi, hl]

theorem Checked.inv {c : Call} {P : List Chunk} (h : Checked C c)
    (ready : Ready C.abi P E c.frame s) (base : X.base = E.base) (hrom : X.rom = C.rom)
    (mem : X.mem = s.mem) (rd : X.rd = s.rd) (wr : X.wr = s.wr) (ctl : X.ctl = s.ctl)
    (code : C.code ∈ P) (rom : C.rom ∈ P) (st : Starts C c s ρ)
    (same : ∀ r, r < 112 → (tagOf c.args r).Same (s.reg r) (ρ r)) {regs : Map SV}
    (get : ∀ r v, regs.get r = some v →
      r < 112 ∧ v = ⟨tagOf c.args r, 64, .node r⟩) :
    Inv C E X ⟨regs, match C.link with
      | some _ => []
      | none => [⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩], 128⟩ ρ s := by
  have sp := h.sp
  have le := h.frame
  have room : c.frame ≤ (s.reg C.sp).toNat := ready.room
  have stack : ∀ a, (s.reg C.sp).toNat - c.frame ≤ a → a < (s.reg C.sp).toNat → s.wr a = true :=
    ready.stack
  exact {
    fixed := {
      base := base
      rom := hrom
      code := by rw [rd, wr, mem]; exact ready.program _ code
      const := by rw [rd, wr, mem]; exact ready.program _ rom
      stack := {
        room := by rw [st.sp]; exact Nat.le_trans le room
        rd := fun a l u => by
          rw [st.sp] at l u; rw [rd]
          exact ready.sub a (stack a (by omega) u)
        wr := fun a l u => by
          rw [st.sp] at l u; rw [wr]
          exact stack a (by omega) u }
      align := by rw [st.sp]; exact ready.align
      sub := by rw [rd, wr]; exact ready.sub
      sp := by omega
      mode := by rw [ctl]; exact ready.mode }
    regs := fun r v e => by
      obtain ⟨lt, rfl⟩ := get r v e
      exact ⟨same r lt, BitVec.isLt _, show r < 128 by omega⟩
    mem := by
      cases hl : C.link with
      | some l => exact fun a _ => by rw [mem]
      | none =>
        have al := ready.back hl
        have back : ρ 127 = BitVec.ofNat 64 (s.mem.read (s.reg C.sp).toNat 8) := by
          rw [st.back]; simp only [Abi.back, Cfg.abi, hl]
        refine ⟨show C.sp < 128 by omega, ?_, s.mem, fun a _ => by rw [mem], ρ 127,
          ⟨rfl, BitVec.isLt _, show 127 < 128 by omega⟩, .inl rfl, ?_, fun a _ => ?_⟩
        · show (ρ C.sp).toNat + 8 ≤ 2^64
          rw [st.sp]; exact allowed_room al
        · show allowed X.rd (ρ C.sp).toNat 8 = true
          rw [st.sp, rd]; exact al
        · show s.mem a = s.mem.write (ρ C.sp).toNat 8 (ρ 127).toNat a
          rw [st.sp, back, Mem.toNat_read _ _ (Nat.le_refl 8), Mem.write_read]
    same := fun _ _ _ => by rw [mem]
    rd := rd.symm
    wr := wr.symm
    ctl := ctl.symm
    next := Nat.le_refl _ }

theorem Checked.returned {c : Call} {e : Exit} (h : Checked C c)
    (mem : X.mem = s.mem) (rd : X.rd = s.rd) (wr : X.wr = s.wr) (ctl : X.ctl = s.ctl)
    (st : Starts C c s ρ) (old : ∀ i, i < 128 → ρ' i = ρ i) (ends : Ends C E X e ρ' t)
    (ret : e.returns C c = true) : Returned C.abi c s t := by
  simp only [Exit.returns, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ret
  obtain ⟨⟨⟨⟨rpc, rsp⟩, rkeep⟩, rmem⟩, _⟩ := ret
  have lsp := h.sp
  have esp : ρ' C.sp = s.reg C.sp := (old _ (by omega)).trans st.sp
  have lret : C.ret < 128 := by
    cases hl : C.link with
    | none => rw [h.stacked hl]; omega
    | some l => have := h.linked l hl; omega
  refine {
    back := h.back
    pc := by rw [ends.pc, rpc]; exact (old _ lret).trans st.ret
    sp := ?_
    keep := fun r m => ?_
    mem := fun a r o => ?_
    rd := ends.rd.trans rd
    wr := ends.wr.trans wr
    ctl := ends.ctl.trans ctl }
  · split at rsp
    · rename_i b v hv
      obtain ⟨n, ok⟩ := ends.regs _ _ (look_mem hv)
      have rsp := of_decide_eq_true rsp
      rw [show C.abi.sp = C.sp from rfl, ok.word rfl, rsp]
      cases hl : C.link with
      | none => simp only [Abi.popped, Cfg.abi, hl, Val.eval, esp]
      | some l => simp only [Abi.popped, Cfg.abi, hl, Val.eval, esp]
    · cases rsp
  · have k := rkeep r m
    split at k
    · rename_i b i hv
      obtain ⟨n, ok⟩ := ends.regs _ _ (look_mem hv)
      have lt := (h.keep r m).1
      rw [ok.word rfl]
      show ρ' i = _
      rw [Nat.eq_of_beq_eq_true k, old _ (by omega)]
      exact st.keep r m
    · cases k
  · obtain ⟨n, holds⟩ := ends.mem
    have le := h.frame
    have o : a < (s.reg C.sp).toNat - c.frame ∨ (s.reg C.sp).toNat ≤ a := o
    rw [← mem]
    refine frame_holds (lo := (s.reg C.sp).toNat - C.frame) (hi := (s.reg C.sp).toNat) holds
      (fun w mw => ?_) a (rd ▸ r) (by omega)
    have c := rmem w mw
    rw [Bool.or_eq_true, decide_eq_true_eq] at c
    rcases c with c | ⟨hl, rfl⟩
    · have ⟨l, u, _, _⟩ := inFrame_sound c ends.fixed.stack
      rw [esp] at l u
      exact .inl ⟨l, u⟩
    · refine .inr ⟨_, rfl, rfl, ?_, Nat.le_refl 8⟩
      show ρ' 127 = BitVec.ofNat 64 (X.mem.read (ρ' C.sp).toNat 8)
      rw [esp, old _ (by omega), st.back, mem]
      simp only [Abi.back, Cfg.abi, hl]

theorem prog_eq (tags : List (Nat × Tag)) (fuel : Nat) : C.prog tags fuel =
    run C fuel C.entry ⟨startOf C.depth tags 112, match C.link with
      | some _ => []
      | none => [⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩], 128⟩ := rfl

-- else the unifier computes the 112 registers
attribute [local irreducible] startOf in
/-- The same as `implements`, for a proof that needs to know something of the address of the program. -/
theorem implements_at {c : Call} {fuel : Nat} {p : Prog} {P : List Chunk} {Ab : State → Prop}
    {cpre : Nat → List W64 → Prop} {fn : Nat → Nat → List W64 → W64} {pre : List W64 → Prop}
    {f : Nat → List W64 → W64} (hp : C.prog c.args fuel = p) (hc : C.checks c p = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (h : ∀ X args regs ret, X.base = E.base → X.rom = C.rom → X.fn = fn →
      X.pre = cpre → args.length = c.args.length → pre args →
      p.wp X (Good X.base c f args) (Defs.start regs ret c.args args)) :
    Implements C.abi P E Ab C.entry c pre f := by
  intro s args pc ready ha hpre
  have ⟨all, ch⟩ := Cfg.checked hc
  have st := ch.starts (s := s) args
  have inv := ch.inv (X := ⟨E.base, s.mem, s.rd, s.wr, s.ctl, C.rom, fn, cpre⟩) ready
    rfl rfl rfl rfl rfl rfl code rom st
    (fun r lt => Defs.start_same (by omega) ha)
    fun r v e => start_get (d := C.depth) (Nat.le_refl _) e
  have w := Prog.all_wp all (h ⟨E.base, s.mem, s.rd, s.wr, s.ctl, C.rom, fn, cpre⟩ args s.reg
    (C.abi.back s) rfl rfl rfl rfl (args_length ha) hpre)
  rw [← hp, prog_eq] at w
  refine (run_sound (P := P) (Ab := Ab) (Links.mk (X := ⟨E.base, s.mem, s.rd, s.wr, s.ctl, C.rom, fn, cpre⟩)
    ready.program calls) inv pc w).mono fun t o => ?_
  rcases o with ab | ⟨e, ρ', m, ⟨ret, good⟩, g, ends⟩
  · exact .inl ab
  refine .inr ⟨ch.returned rfl rfl rfl rfl st g.2 ends ret, ?_⟩
  simp only [Exit.returns, Bool.and_eq_true] at ret
  exact good_results ends.regs ret.2 good

/-- The theorem that a proof about a function of the program ends with. -/
theorem implements {c : Call} {fuel : Nat} {p : Prog} {P : List Chunk} {Ab : State → Prop}
    {cpre : Nat → List W64 → Prop} {fn : Nat → Nat → List W64 → W64} {pre : List W64 → Prop}
    {f : Nat → List W64 → W64} (hp : C.prog c.args fuel = p) (hc : C.checks c p = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (h : ∀ X args regs ret, X.rom = C.rom → X.fn = fn → X.pre = cpre →
      args.length = c.args.length → pre args →
      p.wp X (Good X.base c f args) (Defs.start regs ret c.args args)) :
    Implements C.abi P E Ab C.entry c pre f :=
  implements_at hp hc code rom calls fun X args regs ret _ => h X args regs ret

end AsIf.Machine.Sym
