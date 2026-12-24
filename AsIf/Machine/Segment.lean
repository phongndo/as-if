import AsIf.Machine.Sound.Function

/-!
Functions with loops.

The executor stops at a cut, for example at the head of a loop. A `Head` says what is known there:
which registers and stack slots change from one time to the next, and which have a value that is
fixed by the registers at the start of the function. The execution goes on from a head with new
definitions, from 128 on, for the values that change.

`implements_cut` puts the pieces together. The kernel checks that each piece ends at a head, with
the fixed values as the head has them, or in the return of the function. What is left to prove is
one goal for each piece: an invariant about the values that change holds at the next head, and a
measure gets smaller. The memory of the function is its part of the stack here.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

/-- What is known at a cut. The changing values are the definitions 128, 129, ...: first those of
`vars`, then those of `slots`. The fixed values refer to the registers at the start. A slot is 8
bytes, and its place is a distance from the first stack pointer, modulo `2^64`. -/
structure Head where
  vars : List (Nat × Tag × Nat)
  slots : List (Nat × Tag × Nat) := []
  regs : List (Nat × Val)
  saved : List (Nat × Val) := []
  deriving DecidableEq, Repr

/-- The definitions from `i` on, at the given places. -/
def places : Nat → List (Nat × Tag × Nat) → List (Nat × SV)
  | _, [] => []
  | i, (r, t, b)::l => (r, ⟨t, b, .node i⟩) :: places (i+1) l

def fixedAt (l : List (Nat × Val)) : List (Nat × SV) := l.map fun p => (p.1, ⟨.word, 64, p.2⟩)

def putAll (d : Nat) : List (Nat × SV) → Map SV
  | [] => Map.empty d
  | p::l => (putAll d l).put p.1 (some p.2)

/-- The address of a slot. -/
def Cfg.slot (C : Cfg) (o : Nat) : Val := (Val.node C.sp).shift o

def Head.size (h : Head) : Nat := h.vars.length + h.slots.length

def Head.allRegs (h : Head) : List (Nat × SV) := places 128 h.vars ++ fixedAt h.regs
def Head.allSlots (h : Head) : List (Nat × SV) :=
  places (128 + h.vars.length) h.slots ++ fixedAt h.saved

/-- The state of the executor at a head. -/
def Head.state (C : Cfg) (h : Head) : St :=
  ⟨putAll C.depth h.allRegs, h.allSlots.map fun p => ⟨C.slot p.1, 8, some p.2⟩, 128 + h.size⟩

/-! What an end has at the places of a head -/

/-- The value of the slot `o` after some writes. -/
def slotAt (C : Cfg) (o : Nat) : List Write → Option SV
  | [] => none
  | w::ws => match relate (C.slot o) 8 w.addr w.n with
    | .same => cond (Nat.beq w.n 8) w.sv none
    | .apart => slotAt C o ws
    | _ => none

def valOf (v : Option SV) : Val :=
  match v with
  | some v => v.val
  | none => .const 0

/-- The values that change, at an end. -/
def Head.vals (C : Cfg) (h : Head) (e : Exit) : List Val :=
  h.vars.map (fun p => valOf (look e.regs p.1)) ++ h.slots.map fun p => valOf (slotAt C p.1 e.mem)

def fitsVar (g : Nat → Option SV) (p : Nat × Tag × Nat) : Bool :=
  match g p.1 with
  | some v => v.tag.le p.2.1 && Nat.ble v.bits p.2.2
  | none => false

/-- The value refers to the registers at the start only. -/
def Val.old : Val → Bool
  | .const _ | .image _ => true
  | .node i | .plus i _ | .mix i _ => Nat.blt i 128

def fitsVal (g : Nat → Option SV) (p : Nat × Val) : Bool :=
  match g p.1 with
  | some ⟨.word, _, v⟩ => decide (v = p.2) && p.2.old
  | _ => false

/-- A write in the frame, or the return address in its place. -/
def Cfg.quiet (C : Cfg) (w : Write) : Bool :=
  C.inFrame w.addr w.n ||
    decide (C.link = none ∧ w = ⟨.node C.sp, 8, some ⟨.word, 64, .node 127⟩⟩)

/-- The end is at the head `h`. -/
def Head.fits (C : Cfg) (h : Head) (e : Exit) : Bool :=
  h.vars.all (fitsVar (look e.regs)) && h.slots.all (fitsVar fun o => slotAt C o e.mem) &&
  h.regs.all (fitsVal (look e.regs)) && h.saved.all (fitsVal fun o => slotAt C o e.mem) &&
  e.mem.all C.quiet

/-- The heads of a function, by offset. -/
abbrev Heads := List (Nat × Head)

def Heads.find : Heads → Nat → Option Head
  | [], _ => none
  | p::l, off => cond (Nat.beq p.1 off) (some p.2) (find l off)

/-- Where the executor stops for these heads. -/
def Heads.cut (H : Heads) (off : Nat) : Option (List Nat) :=
  match H.find off with
  | some h => some (h.vars.map (·.1) ++ h.regs.map (·.1))
  | none => none

/-- The end is at a head, or it is the return of the function. -/
def Exit.goes (C : Cfg) (H : Heads) (c : Call) (e : Exit) : Bool :=
  match e.pc with
  | .image off => match H.find off with
    | some h => h.fits C e
    | none => false
  | _ => e.returns C c

/-- What is to prove at an end: `I off vs` at the head `off` for the changing values `vs`, or the
results. -/
def Meets (C : Cfg) (H : Heads) (B : W64) (c : Call) (f : Nat → List W64 → W64) (args : List W64)
    (I : Nat → List W64 → Prop) (e : Exit) (ρ : Defs) : Prop :=
  match e.pc with
  | .image off => match H.find off with
    | some h => I off ((h.vals C e).map (·.eval B ρ))
    | none => False
  | _ => Good B c f args e ρ

theorem Meets.head {C : Cfg} {H : Heads} {B : W64} {c : Call} {f : Nat → List W64 → W64}
    {args : List W64} {I : Nat → List W64 → Prop} {e : Exit} {ρ : Defs} {off : Nat} {h : Head}
    (hp : e.pc = .image off) (hf : H.find off = some h)
    (g : I off ((h.vals C e).map (·.eval B ρ))) : Meets C H B c f args I e ρ := by
  unfold Meets
  rw [hp]
  dsimp only
  rw [hf]
  exact g

theorem Meets.back {C : Cfg} {H : Heads} {B : W64} {c : Call} {f : Nat → List W64 → W64}
    {args : List W64} {I : Nat → List W64 → Prop} {e : Exit} {ρ : Defs} {r : Nat}
    (hp : e.pc = .node r) (g : Good B c f args e ρ) : Meets C H B c f args I e ρ := by
  unfold Meets
  rw [hp]
  exact g

/-- The definitions `vs` from `i` on. -/
def Defs.loop (ρ : Defs) : Nat → List W64 → Defs
  | _, [] => ρ
  | i, v::vs => (Defs.loop ρ (i+1) vs).set i v

/-! Lemmas about the places -/

variable {X : Ctx} {Q : Exit → Defs → Prop} {C : Cfg} {E : Env} {s t u : State}
  {ρ ρ' : Defs} {n : Nat} {x y : W64}

theorem Defs.loop_lt : ∀ {vs : List W64} {i j : Nat}, j < i → ρ.loop i vs j = ρ j
  | [], _, _, _ => rfl
  | _::_, _, _, h => by
    unfold Defs.loop
    rw [Defs.set_ne _ _ (by omega), loop_lt (by omega)]

theorem Defs.loop_ge : ∀ {vs : List W64} {i j : Nat}, i + vs.length ≤ j → ρ.loop i vs j = ρ j
  | [], _, _, _ => rfl
  | v::vs, i, j, h => by
    rw [List.length_cons] at h
    unfold Defs.loop
    rw [Defs.set_ne _ _ (by omega), loop_ge (by omega)]

theorem Defs.loop_at : ∀ {vs : List W64} {i k : Nat}, k < vs.length →
    ρ.loop i vs (i+k) = vs.getD k 0#64
  | v::vs, i, 0, _ => Defs.set_same _ _ _
  | v::vs, i, k+1, h => by
    rw [List.length_cons] at h
    unfold Defs.loop
    rw [Defs.set_ne _ _ (by omega), show i + (k+1) = i + 1 + k by omega, loop_at (by omega)]
    rfl

theorem Defs.loop_app : ∀ {us vs : List W64} {i : Nat},
    ρ.loop i (us ++ vs) = (ρ.loop (i + us.length) vs).loop i us
  | [], _, _ => rfl
  | u::us, vs, i => by
    show (ρ.loop (i+1) (us ++ vs)).set i u = _
    rw [loop_app, show i + 1 + us.length = i + (u::us).length by simp only [List.length_cons]; omega]
    rfl

theorem Tag.le_same {a b : Tag} (h : a.le b = true) (e : a.Same x y) : b.Same x y :=
  Tag.link h e (Tag.Same.refl b y)

theorem Val.old_below {v : Val} (h : v.old = true) (le : 128 ≤ n) : v.below n := by
  cases v <;> simp only [Val.old, Nat.blt_eq] at h <;>
    first | trivial | exact Nat.lt_of_lt_of_le h le

theorem Val.old_eval {v : Val} (B : W64) (h : v.old = true) (old : ∀ i, i < 128 → ρ' i = ρ i) :
    v.eval B ρ' = v.eval B ρ := by
  cases v <;> simp only [Val.old, Nat.blt_eq] at h <;> simp only [Val.eval] <;> rw [old _ h]

/-- The values at the places of the changing definitions. -/
theorem places_ok {B : W64} {g : Nat → Option SV} {get : Nat → W64}
    (hg : ∀ r v, g r = some v → ∃ m, v.Ok B ρ m (get r)) :
    ∀ {l : List (Nat × Tag × Nat)} {i : Nat}, l.all (fitsVar g) = true →
      (∀ k, k < l.length → ρ' (i+k) =
        ((l.map fun p => valOf (g p.1)).map (·.eval B ρ)).getD k 0#64) →
      i + l.length ≤ n → ∀ p ∈ places i l, p.2.Ok B ρ' n (get p.1)
  | [], _, _, _, _, _, m => nomatch m
  | (r, t, b)::l, i, c, e, le, p, m => by
    rw [List.all_cons, Bool.and_eq_true] at c
    simp only [List.length_cons] at e le
    cases m with
    | head =>
      have c := c.1
      unfold fitsVar at c
      dsimp only at c
      split at c
      · rename_i v hv
        rw [Bool.and_eq_true, Nat.ble_eq] at c
        obtain ⟨m, ok⟩ := hg r v hv
        have ev : ρ' i = v.val.eval B ρ := by
          have := e 0 (by omega)
          simpa only [List.map_cons, hv, valOf, Nat.add_zero, List.getD_cons_zero] using this
        refine ⟨?_, ?_, show i < n by omega⟩
        · show t.Same (get r) (ρ' i)
          rw [ev]; exact Tag.le_same c.1 ok.same
        · show (ρ' i).toNat < 2^b
          rw [ev]
          exact Nat.lt_of_lt_of_le ok.bits (Nat.pow_le_pow_right (by decide) c.2)
      · cases c
    | tail _ m =>
      refine places_ok hg c.2 (fun k lt => ?_) (by omega) p m
      have := e (k+1) (by omega)
      rwa [show i + (k+1) = i + 1 + k by omega] at this

theorem fixed_ok {B : W64} {g : Nat → Option SV} {get : Nat → W64}
    (hg : ∀ r v, g r = some v → ∃ m, v.Ok B ρ m (get r)) (old : ∀ i, i < 128 → ρ' i = ρ i)
    (le : 128 ≤ n) {l : List (Nat × Val)} (c : l.all (fitsVal g) = true) :
    ∀ p ∈ fixedAt l, p.2.Ok B ρ' n (get p.1) := by
  intro p m
  obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
  have c := List.all_eq_true.1 c q mq
  unfold fitsVal at c
  split at c
  · rename_i b v hv
    rw [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨_, ok⟩ := hg _ _ hv
    refine ⟨?_, BitVec.isLt _, Val.old_below c.2 le⟩
    show get q.1 = q.2.eval B ρ'
    rw [ok.word rfl, Val.old_eval B c.2 old, ← c.1]
  · cases c

theorem putAll_get {d : Nat} : ∀ {l : List (Nat × SV)} {r : Nat} {v : SV},
    (putAll d l).get r = some v → (r, v) ∈ l
  | [], r, v, h => by simp only [putAll, Map.get_empty] at h; cases h
  | p::l, r, v, h => by
    unfold putAll at h
    rcases Map.get_of_put h with ⟨e, h⟩ | ⟨_, h⟩
    · cases h
      subst e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (putAll_get h)

theorem slotAt_ok {o : Nat} : ∀ {ws : List Write} {m : Mem} {v : SV}, Holds X ρ n ws m →
    slotAt C o ws = some v → v.Ok X.base ρ n
        (BitVec.ofNat 64 (m.read ((C.slot o).eval X.base ρ).toNat 8)) ∧
      allowed X.rd ((C.slot o).eval X.base ρ).toNat 8 = true
  | [], _, _, _, h => nomatch h
  | w::ws, m, v, h, hs => by
    unfold slotAt at hs
    split at hs
    · rename_i hr
      cases b : Nat.beq w.n 8 with
      | false => rw [b] at hs; cases hs
      | true =>
        rw [b, Bool.cond_true] at hs
        have e := relate_same X.base ρ hr
        have hn := Nat.eq_of_beq_eq_true b
        obtain ⟨_, _, m', _, hw⟩ := h
        simp only [hs, hn] at hw
        obtain ⟨y, ok, _, al, eq⟩ := hw
        rw [← e] at al eq
        refine ⟨?_, al⟩
        rw [Mem.read_allowed al eq, Mem.read_write_same, Nat.mod_eq_of_lt (show y.toNat < 256^8
          from y.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact ok
    · rename_i hr
      obtain ⟨m', hm, eq⟩ := h.before
      obtain ⟨ok, al⟩ := slotAt_ok hm hs
      refine ⟨?_, al⟩
      have a := relate_apart X.base ρ hr
      rwa [Mem.read_congr fun i lt => eq _ ((allowed_iff.1 al).2 i lt) (by omega)]
    · cases hs

/-- Slots that hold what is in memory. -/
theorem cells_holds {m : Mem} (hsp : C.sp < n) (mem : X.mem = m) : ∀ {l : List (Nat × SV)},
    (∀ p ∈ l, p.2.Ok X.base ρ n (BitVec.ofNat 64 (m.read ((C.slot p.1).eval X.base ρ).toNat 8)) ∧
      allowed X.rd ((C.slot p.1).eval X.base ρ).toNat 8 = true) →
    Holds X ρ n (l.map fun p => ⟨C.slot p.1, 8, some p.2⟩) m
  | [], _ => fun _ _ => by rw [mem]
  | p::l, h => by
    obtain ⟨ok, al⟩ := h p List.mem_cons_self
    refine ⟨Val.shift_below (v := .node C.sp) hsp _, allowed_room al, m,
      cells_holds hsp mem fun q m => h q (List.mem_cons_of_mem _ m), _, ok, .inl rfl, al,
      fun a _ => ?_⟩
    rw [Mem.toNat_read _ _ (Nat.le_refl 8), Mem.write_read]

/-! The execution of the pieces -/

/-- The end of a piece at the head `h` is a start of the next one. -/
theorem fits_inv {h : Head} {e : Exit} (c : h.fits C e = true) (ends : Ends C E X e ρ' t)
    (old : ∀ i, i < 128 → ρ' i = ρ i) :
    Inv C E { X with mem := t.mem } (h.state C)
      (ρ.loop 128 ((h.vals C e).map (·.eval X.base ρ'))) t := by
  simp only [Head.fits, Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, _⟩ := c
  obtain ⟨m, holds⟩ := ends.mem
  have hsp := ends.fixed.sp
  have new : ∀ i, i < 128 → ρ.loop 128 ((h.vals C e).map (·.eval X.base ρ')) i = ρ' i :=
    fun i lt => (Defs.loop_lt lt).trans (old i lt).symm
  have regs : ∀ r v, look e.regs r = some v → ∃ m, v.Ok X.base ρ' m (t.reg r) :=
    fun r v h => ends.regs r v (look_mem h)
  have slot : ∀ o, (C.slot o).eval X.base (ρ.loop 128 ((h.vals C e).map (·.eval X.base ρ'))) =
      (C.slot o).eval X.base ρ' := fun o => by
    rw [Cfg.slot, Val.shift_eval, Val.shift_eval]
    show _ + _ = _ + _
    rw [show Val.eval X.base _ (.node C.sp) = _ from new _ hsp]
    rfl
  have cells : ∀ o v, slotAt C o e.mem = some v → ∃ m, v.Ok X.base ρ' m
      (BitVec.ofNat 64 (t.mem.read ((C.slot o).eval X.base ρ').toNat 8)) :=
    fun o v h => ⟨_, (slotAt_ok holds h).1⟩
  have readable : ∀ o v, slotAt C o e.mem = some v →
      allowed X.rd ((C.slot o).eval X.base ρ').toNat 8 = true :=
    fun o v h => (slotAt_ok holds h).2
  have split : ρ.loop 128 ((h.vals C e).map (·.eval X.base ρ')) =
      (ρ.loop (128 + ((h.vars.map fun p => valOf (look e.regs p.1)).map
        (·.eval X.base ρ')).length) ((h.slots.map fun p => valOf (slotAt C p.1 e.mem)).map
        (·.eval X.base ρ'))).loop 128 ((h.vars.map fun p => valOf (look e.regs p.1)).map
        (·.eval X.base ρ')) := by
    rw [Head.vals, List.map_append, Defs.loop_app]
  have okr : ∀ p ∈ h.allRegs, p.2.Ok X.base
      (ρ.loop 128 ((h.vals C e).map (·.eval X.base ρ'))) (128 + h.size) (t.reg p.1) := by
    intro p m
    rcases List.mem_append.1 m with m | m
    · refine places_ok regs c1 (fun k lt => ?_) (by simp only [Head.size]; omega) p m
      rw [split, Defs.loop_at (by simpa using lt)]
    · exact fixed_ok regs new (by omega) c3 p m
  have oks : ∀ p ∈ h.allSlots, p.2.Ok X.base
      (ρ.loop 128 ((h.vals C e).map (·.eval X.base ρ'))) (128 + h.size)
      (BitVec.ofNat 64 (t.mem.read ((C.slot p.1).eval X.base ρ').toNat 8)) := by
    intro p m
    rcases List.mem_append.1 m with m | m
    · refine places_ok (get := fun o => BitVec.ofNat 64
        (t.mem.read ((C.slot o).eval X.base ρ').toNat 8)) cells c2 (fun k lt => ?_)
        (by simp only [Head.size]; omega) p m
      rw [split, Defs.loop_ge (by simp only [List.length_map]; omega)]
      rw [show 128 + h.vars.length = 128 + ((h.vars.map fun p =>
        valOf (look e.regs p.1)).map (·.eval X.base ρ')).length by simp only [List.length_map]]
      rw [Defs.loop_at (by simpa using lt)]
    · exact fixed_ok (get := fun o => BitVec.ofNat 64
        (t.mem.read ((C.slot o).eval X.base ρ').toNat 8)) cells new (by omega) c4 p m
  have als : ∀ p ∈ h.allSlots, allowed X.rd ((C.slot p.1).eval X.base ρ').toNat 8 = true := by
    intro p m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨q, mq, e⟩ := places_mem m
      have c := List.all_eq_true.1 c2 q mq
      unfold fitsVar at c
      split at c
      · rename_i v hv
        rw [← e]
        exact readable _ v hv
      · cases c
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
      have c := List.all_eq_true.1 c4 q mq
      unfold fitsVal at c
      split at c
      · rename_i v hv
        exact readable _ _ hv
      · cases c
  exact {
    fixed := {
      base := ends.fixed.base
      rom := ends.fixed.rom
      code := ends.fixed.code.later ends.same
      const := ends.fixed.const.later ends.same
      stack := ⟨by rw [new _ hsp]; exact ends.fixed.stack.room,
        by rw [new _ hsp]; exact ends.fixed.stack.rd, by rw [new _ hsp]; exact ends.fixed.stack.wr⟩
      align := by rw [new _ hsp]; exact ends.fixed.align
      sub := ends.fixed.sub
      sp := hsp
      mode := ends.fixed.mode }
    regs := fun r v g => okr (r, v) (putAll_get g)
    mem := cells_holds (X := { X with mem := t.mem }) (show C.sp < 128 + h.size by omega) rfl
      fun p m => by
        show SV.Ok X.base _ _ p.2 (BitVec.ofNat 64 (t.mem.read (Val.eval X.base _ _).toNat 8)) ∧
          allowed X.rd (Val.eval X.base _ _).toNat 8 = true
        rw [slot]
        exact ⟨oks p m, als p m⟩
    same := fun _ _ _ => rfl
    rd := ends.rd
    wr := ends.wr
    ctl := ends.ctl
    next := Nat.le_add_right _ _ }
where
  places_mem {p : Nat × SV} : ∀ {l : List (Nat × Tag × Nat)} {i : Nat}, p ∈ places i l →
      ∃ q ∈ l, q.1 = p.1
    | (_, _, _)::_, _, m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact (places_mem m).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- A piece whose writes are `quiet` leaves the memory outside of the frame. -/
theorem quiet_mem {e : Exit} {f : Nat} (c : e.mem.all C.quiet = true) (ends : Ends C E X e ρ' t)
    (le : C.frame ≤ f)
    (ret : C.link = none → ρ' 127 = BitVec.ofNat 64 (X.mem.read (ρ' C.sp).toNat 8)) :
    ∀ a, X.rd a = true → (a < (ρ' C.sp).toNat - f ∨ (ρ' C.sp).toNat ≤ a) → t.mem a = X.mem a := by
  intro a r o
  obtain ⟨n, holds⟩ := ends.mem
  refine frame_holds (lo := (ρ' C.sp).toNat - C.frame) (hi := (ρ' C.sp).toNat) holds
    (fun w mw => ?_) a r (by omega)
  have c := List.all_eq_true.1 c w mw
  rw [Cfg.quiet, Bool.or_eq_true, decide_eq_true_eq] at c
  rcases c with c | ⟨hl, rfl⟩
  · have ⟨l, u, _, _⟩ := inFrame_sound c ends.fixed.stack
    exact .inl ⟨l, u⟩
  · exact .inr ⟨_, rfl, rfl, ret hl, Nat.le_refl 8⟩

/-- The memory is as at the call, except for the frame, and memory that cannot be written. -/
structure Kept (C : Cfg) (f : Nat) (s t : State) : Prop where
  mem : ∀ a, s.rd a = true → (a < (s.reg C.sp).toNat - f ∨ (s.reg C.sp).toNat ≤ a) →
    t.mem a = s.mem a
  same : ∀ a, s.rd a = true → s.wr a = false → t.mem a = s.mem a

theorem Kept.back {P : List Chunk} {f : Nat} (h : Kept C f s t) (ready : Ready C.abi P E f s) :
    C.abi.back { s with mem := t.mem } = C.abi.back s := by
  cases hl : C.link with
  | some l => simp only [Abi.back, Cfg.abi, hl]
  | none =>
    simp only [Abi.back, Cfg.abi, hl]
    exact congrArg _ (Mem.read_congr fun i lt => h.mem _ ((allowed_iff.1 (ready.back hl)).2 i lt)
      (.inr (Nat.le_add_right _ _)))

/-- What a piece of a function reaches: a head with `J`, or the return with the results. -/
def Reaches (C : Cfg) (E : Env) (H : Heads) (c : Call) (f : Nat → List W64 → W64)
    (args : List W64) (X : Ctx) (ρ : Defs) (s : State) (J : Nat → List W64 → Prop) (u : State) :
    Prop :=
  (∃ off h vs, H.find off = some h ∧ J off vs ∧ vs.length = h.size ∧
    u.pc = E.base + BitVec.ofNat 64 off ∧
    Inv C E { X with mem := u.mem } (h.state C) (ρ.loop 128 vs) u ∧ Kept C c.frame s u) ∨
  Returned C.abi c s u ∧ Results u (f · args) 0 c.res

theorem piece {H : Heads} {c : Call} {f : Nat → List W64 → W64} {args : List W64}
    {J : Nat → List W64 → Prop} {P : List Chunk} {Ab : State → Prop} {fuel off : Nat} {st : St}
    (ch : Checked C c) (ready : Ready C.abi P E c.frame s) (rd : X.rd = s.rd) (wr : X.wr = s.wr)
    (ctl : X.ctl = s.ctl) (start : Starts C c s ρ) (old : ∀ i, i < 128 → ρ' i = ρ i)
    (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (X.pre d.id) (X.fn d.id))
    (kept : Kept C c.frame s t) (mem : X.mem = t.mem) (inv : Inv C E X st ρ' t)
    (pc : t.pc = E.base + BitVec.ofNat 64 off)
    (goes : (run C fuel off st).all (Exit.goes C H c) = true)
    (w : (run C fuel off st).wp X (Meets C H X.base c f args J) ρ') :
    Reach C.dec E (fun u => Ab u ∨ Reaches C E H c f args X ρ s J u) t := by
  have loaded : ∀ d ∈ P, d.Loaded E X.rd X.wr X.mem := fun d m => by
    rw [rd, wr, mem]; exact (ready.program d m).later kept.same
  refine (run_sound (P := P) (Ab := Ab) ⟨loaded, calls⟩ inv pc (Prog.all_wp goes w)).mono
    fun u o => ?_
  rcases o with ab | ⟨e, ρ2, m, ⟨go, nx⟩, g, ends⟩
  · exact .inl ab
  refine .inr ?_
  have le := inv.next
  have old2 : ∀ i, i < 128 → ρ2 i = ρ i := fun i lt => (g.2 i (by omega)).trans (old i lt)
  have hsp := ends.fixed.sp
  have sp : ρ2 C.sp = s.reg C.sp := (old2 _ hsp).trans start.sp
  have back := kept.back ready
  have ret : C.link = none → ρ2 127 = BitVec.ofNat 64 (X.mem.read (ρ2 C.sp).toNat 8) := by
    intro hl
    rw [old2 127 (by omega), start.back, ← back, sp, mem]
    simp only [Abi.back, Cfg.abi, hl]
  unfold Exit.goes at go
  unfold Meets at nx
  split at go
  · rename_i off' hpc
    split at go
    · rename_i h hh
      rw [hpc] at nx
      simp only [hh] at nx
      refine .inl ⟨off', h, _, hh, nx, by simp [Head.vals, Head.size], ?_, fits_inv go ends old2, ?_⟩
      · rw [ends.pc, hpc, ends.fixed.base]; rfl
      · have q := quiet_mem (f := c.frame) (Bool.and_eq_true _ _ ▸ go : _ ∧ _).2 ends ch.frame ret
        rw [sp, rd, mem] at q
        refine ⟨fun a r o => (q a r o).trans (kept.mem a r o), fun a r w => ?_⟩
        exact ((ends.same a (rd ▸ r) (wr ▸ w)).trans (congrFun mem a)).trans (kept.same a r w)
    · cases go
  · rename_i hpc
    have nx : Good X.base c f args e ρ2 := by
      split at nx
      · rename_i off' h; exact absurd h (hpc off')
      · exact nx
    have st' : Starts C c { s with mem := t.mem } ρ :=
      ⟨start.sp, start.ret.trans back.symm, start.back.trans back.symm, start.keep⟩
    have r := ch.returned (s := { s with mem := t.mem }) mem rd wr ctl st' old2 ends go
    refine .inr ⟨?_, ?_⟩
    · exact {
        back := r.back
        pc := r.pc.trans back
        sp := r.sp
        keep := r.keep
        mem := fun a rr o => (r.mem a rr o).trans (kept.mem a rr o)
        rd := r.rd
        wr := r.wr
        ctl := r.ctl }
    · simp only [Exit.returns, Bool.and_eq_true] at go
      exact good_results ends.regs go.2 nx

theorem Heads.find_mem : ∀ {H : Heads} {off : Nat} {h : Head}, H.find off = some h → (off, h) ∈ H
  | p::l, off, h, e => by
    unfold Heads.find at e
    cases b : Nat.beq p.1 off with
    | true =>
      rw [b, Bool.cond_true] at e
      cases e
      rw [← Nat.eq_of_beq_eq_true b]
      exact List.mem_cons_self
    | false => rw [b] at e; exact List.mem_cons_of_mem _ (find_mem e)

-- else the unifier computes the 112 registers
attribute [local irreducible] startOf in
/-- The same as `implements_cut`, for a proof that needs to know something of the address of the
program. -/
theorem implements_cut_at {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {H : Heads} {c : Call}
    {fuel : Nat} {p : Prog} {q : Nat → Prog} {P : List Chunk} {Ab : State → Prop}
    {cpre : Nat → List W64 → Prop} {fn : Nat → Nat → List W64 → W64} {pre : List W64 → Prop}
    {f : Nat → List W64 → W64} (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → β)
    (hp : C.prog c.args fuel = p) (hc : C.fine c = true) (hg : p.all (Exit.goes C H c) = true)
    (hq : ∀ d ∈ H, run C fuel d.1 (d.2.state C) = q d.1 ∧ (q d.1).all (Exit.goes C H c) = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (start : ∀ X args regs ret, X.base = E.base → X.rom = C.rom → X.fn = fn →
      X.pre = cpre → args.length = c.args.length → pre args →
      p.wp X (Meets C H X.base c f args (I args)) (Defs.start regs ret c.args args))
    (step : ∀ X args regs ret, X.base = E.base → X.rom = C.rom → X.fn = fn →
      X.pre = cpre → args.length = c.args.length → pre args → ∀ d ∈ H, ∀ vs, vs.length = d.2.size →
      I args d.1 vs → (q d.1).wp X (Meets C H X.base c f args fun off us =>
        I args off us ∧ lt (μ args off us) (μ args d.1 vs))
        ((Defs.start regs ret c.args args).loop 128 vs)) :
    Implements C.abi P E Ab C.entry c pre f := by
  intro s args pc ready ha hpre
  have ch := Cfg.fine_checked hc
  have st := ch.starts (s := s) args
  have key : ∀ (b : β) (off : Nat) (h : Head) (vs : List W64) (t : State), H.find off = some h →
      I args off vs → vs.length = h.size → μ args off vs = b →
      t.pc = E.base + BitVec.ofNat 64 off →
      Inv C E ⟨E.base, t.mem, s.rd, s.wr, s.ctl, C.rom, fn, cpre⟩ (h.state C)
        ((Defs.start s.reg (C.abi.back s) c.args args).loop 128 vs) t →
      Kept C c.frame s t →
      Reach C.dec E (fun t => Ab t ∨ Returned C.abi c s t ∧ Results t (f · args) 0 c.res)
        t := by
    intro b
    induction b using wf.induction with
    | _ b ih =>
      intro off h vs t hh hi hl hb hpc inv kept
      have m := Heads.find_mem hh
      have ⟨eq, goes⟩ := hq _ m
      have w := step ⟨E.base, t.mem, s.rd, s.wr, s.ctl, C.rom, fn, cpre⟩ args s.reg (C.abi.back s)
        rfl rfl rfl rfl (args_length ha) hpre _ m vs hl hi
      rw [← eq] at w goes
      refine (piece ch ready rfl rfl rfl st (fun i lt => Defs.loop_lt lt) calls kept rfl inv hpc
        goes w).trans fun u hu => ?_
      rcases hu with ab | ⟨off', h', us, hh', ⟨hi', hlt⟩, hl', pc', inv', kept'⟩ | ret
      · exact .done (.inl ab)
      · exact ih _ (hb ▸ hlt) off' h' us u hh' hi' hl' rfl pc' inv' kept'
      · exact .done (.inr ret)
  have inv := ch.inv (X := ⟨E.base, s.mem, s.rd, s.wr, s.ctl, C.rom, fn, cpre⟩) ready
    rfl rfl rfl rfl rfl rfl code rom st
    (fun r lt => Defs.start_same (by omega) ha)
    fun r v e => start_get (d := C.depth) (Nat.le_refl _) e
  have w := start ⟨E.base, s.mem, s.rd, s.wr, s.ctl, C.rom, fn, cpre⟩ args s.reg
    (C.abi.back s) rfl rfl rfl rfl (args_length ha) hpre
  rw [← hp, prog_eq] at w hg
  refine (piece ch ready rfl rfl rfl st (fun _ _ => rfl) calls ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    rfl inv pc hg w).trans fun u hu => ?_
  rcases hu with ab | ⟨off', h', us, hh', hi', hl', pc', inv', kept'⟩ | ret
  · exact .done (.inl ab)
  · exact key _ off' h' us u hh' hi' hl' rfl pc' inv' kept'
  · exact .done (.inr ret)

/-- The rule for a function with cuts. `I args off vs` is the invariant at the head `off`, and the
measure `μ args off vs` gets smaller from a head to the next one. -/
theorem implements_cut {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {H : Heads} {c : Call}
    {fuel : Nat} {p : Prog} {q : Nat → Prog} {P : List Chunk} {Ab : State → Prop}
    {cpre : Nat → List W64 → Prop} {fn : Nat → Nat → List W64 → W64} {pre : List W64 → Prop}
    {f : Nat → List W64 → W64} (I : List W64 → Nat → List W64 → Prop)
    (μ : List W64 → Nat → List W64 → β)
    (hp : C.prog c.args fuel = p) (hc : C.fine c = true) (hg : p.all (Exit.goes C H c) = true)
    (hq : ∀ d ∈ H, run C fuel d.1 (d.2.state C) = q d.1 ∧ (q d.1).all (Exit.goes C H c) = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P)
    (calls : ∀ off d, C.calls off = some d →
      Implements C.abi P E Ab off d (cpre d.id) (fn d.id))
    (start : ∀ X args regs ret, X.rom = C.rom → X.fn = fn → X.pre = cpre →
      args.length = c.args.length → pre args →
      p.wp X (Meets C H X.base c f args (I args)) (Defs.start regs ret c.args args))
    (step : ∀ X args regs ret, X.rom = C.rom → X.fn = fn → X.pre = cpre →
      args.length = c.args.length → pre args → ∀ d ∈ H, ∀ vs, vs.length = d.2.size →
      I args d.1 vs → (q d.1).wp X (Meets C H X.base c f args fun off us =>
        I args off us ∧ lt (μ args off us) (μ args d.1 vs))
        ((Defs.start regs ret c.args args).loop 128 vs)) :
    Implements C.abi P E Ab C.entry c pre f :=
  implements_cut_at wf I μ hp hc hg hq code rom calls
    (fun X args regs ret _ => start X args regs ret) fun X args regs ret _ => step X args regs ret

end AsIf.Machine.Sym
