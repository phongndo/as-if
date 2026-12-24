import AsIf.Machine.Sem

/-! What the parts of the soundness proof of the symbolic executor share. -/

namespace AsIf.Machine.Sym

open AsIf.Math64

variable {X : HCtx} {Q : Post} {K K' : Heap} {C : Cfg} {E : Env} {st : St} {s : State}
  {ρ ρ' ρ'' : Defs} {n n' n'' : Nat} {x : W64}

/-- The rest of the execution gets a value for `x`. -/
def Gives (X : HCtx) (Q : Post) (K : Heap) (k : Next) (st : St) (ρ : Defs) (x : W64) : Prop :=
  ∃ ρ' n v, (k v { st with next := n }).wpH X Q K ρ' ∧ Grows ρ ρ' st.next n ∧ SV.Ok X.base ρ' n v x

theorem Grows.refl : Grows ρ ρ n n := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Grows.trans (h : Grows ρ ρ' n n') (g : Grows ρ' ρ'' n' n'') : Grows ρ ρ'' n n'' :=
  ⟨Nat.le_trans h.1 g.1, fun i lt => (g.2 i (Nat.lt_of_lt_of_le lt h.1)).trans (h.2 i lt)⟩

theorem Defs.set_same (ρ : Defs) (i : Nat) (v : W64) : ρ.set i v i = v := by simp [Defs.set]

theorem Defs.set_ne (ρ : Defs) {i j : Nat} (v : W64) (h : j ≠ i) : ρ.set i v j = ρ j := by
  simp [Defs.set, h]

/-- A definition with the next number. -/
theorem Grows.set (ρ : Defs) (n : Nat) (v : W64) : Grows ρ (ρ.set n v) n (n+1) :=
  ⟨Nat.le_succ _, fun _ lt => ρ.set_ne v (Nat.ne_of_lt lt)⟩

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

theorem Grows.loop (ρ : Defs) (n : Nat) (vs : List W64) :
    Grows ρ (ρ.loop n vs) n (n + vs.length) := ⟨Nat.le_add_right _ _, fun _ lt => Defs.loop_lt lt⟩

theorem Val.below.grow {a : Val} (h : a.below n) (le : n ≤ n') : a.below n' := by
  cases a <;> simp only [Val.below] at h ⊢ <;> omega

theorem Val.eval_grow {a : Val} (B : W64) (h : a.below n) (g : Grows ρ ρ' n n') :
    a.eval B ρ' = a.eval B ρ := by
  cases a <;> simp only [Val.below] at h <;> simp only [Val.eval] <;> rw [g.2 _ h]

theorem SV.Ok.grow {B : W64} {a : SV} (h : a.Ok B ρ n x) (g : Grows ρ ρ' n n') :
    a.Ok B ρ' n' x := by
  have e := Val.eval_grow B h.below g
  exact ⟨e ▸ h.same, e ▸ h.bits, h.below.grow g.1⟩

theorem Holds.grow {l : List Write} {m : Mem} (h : Holds X ρ n l m) (g : Grows ρ ρ' n n') :
    Holds X ρ' n' l m := by
  induction l generalizing m with
  | nil => exact h
  | cons w ws ih =>
    obtain ⟨b, r, m', hm, hw⟩ := h
    have e := Val.eval_grow X.base b g
    refine ⟨b.grow g.1, e ▸ r, m', ih hm, ?_⟩
    rw [e]
    cases hv : w.sv with
    | none => simpa only [hv] using hw
    | some v =>
      simp only [hv] at hw ⊢
      obtain ⟨y, ok, c, eq⟩ := hw
      exact ⟨y, ok.grow g, c, eq⟩

theorem Slot.keep {i off : Nat} (h : Slot E X ρ i off) (e : ρ' i = ρ i) : Slot E X ρ' i off :=
  { h with val := e.trans h.val }

theorem Inv.grow (h : Inv C E X K st ρ s) (g : Grows ρ ρ' st.next n) :
    Inv C E X K { st with next := n } ρ' s := by
  have old : ∀ i, i < 128 → ρ' i = ρ i := fun i lt => g.2 i (Nat.lt_of_lt_of_le lt h.next)
  have sp : ρ' C.sp = ρ C.sp := old _ h.fixed.sp
  exact {
    fixed := { h.fixed with
      stack := ⟨sp ▸ h.fixed.stack.room, sp ▸ h.fixed.stack.rd, sp ▸ h.fixed.stack.wr⟩
      align := sp ▸ h.fixed.align
      slots := fun p m => (h.fixed.slots p m).keep (old _ (h.fixed.slots p m).lt) }
    regs := fun r v e => (h.regs r v e).grow g
    mem := h.mem.grow g
    same := h.same
    heap := h.heap
    ctl := h.ctl
    next := Nat.le_trans h.next g.1 }

/-- A value that needs no definition. -/
theorem Gives.pure {k : Next} {v : SV} (h : (k v st).wpH X Q K ρ) (ok : v.Ok X.base ρ st.next x) :
    Gives X Q K k st ρ x :=
  ⟨ρ, st.next, v, h, Grows.refl, ok⟩

/-- A new definition. -/
theorem Gives.fresh {k : Next} {nd : Node} {t : Tag} {bits : Nat}
    (h : (fresh st nd t bits k).wpH X Q K ρ) (same : t.Same x (nd.eval X ρ))
    (lt : (nd.eval X ρ).toNat < 2^bits) : Gives X Q K k st ρ x := by
  refine ⟨ρ.set st.next (nd.eval X ρ), st.next+1, ⟨t, bits, .node st.next⟩, h, Grows.set _ _ _, ?_⟩
  have e : Val.eval X.base (ρ.set st.next (nd.eval X ρ)) (.node st.next) = nd.eval X ρ :=
    Defs.set_same _ _ _
  exact ⟨by rw [e]; exact same, by rw [e]; exact lt, Nat.lt_succ_self _⟩

/-- The same, with the result that `k` gets. -/
theorem fresh_sound {k : Next} {nd : Node} {t : Tag} {bits : Nat}
    (h : (fresh st nd t bits k).wpH X Q K ρ) (same : t.Same x (nd.eval X ρ))
    (lt : (nd.eval X ρ).toNat < 2^bits) : ∃ ρ' m w, (k w { st with next := m }).wpH X Q K ρ' ∧
      Grows ρ ρ' st.next m ∧ w.Ok X.base ρ' m x ∧ w.tag = t ∧ w.bits = bits := by
  have e : Val.eval X.base (ρ.set st.next (nd.eval X ρ)) (.node st.next) = nd.eval X ρ :=
    Defs.set_same _ _ _
  exact ⟨_, _, _, h, Grows.set _ _ _, ⟨by rw [e]; exact same, by rw [e]; exact lt,
    Nat.lt_succ_self _⟩, rfl, rfl⟩

/-- A second step with the state after a first one. -/
theorem Gives.after {k : Next} {m : Nat} (g : Grows ρ ρ' st.next m)
    (h : Gives X Q K k { st with next := m } ρ' x) : Gives X Q K k st ρ x := by
  obtain ⟨ρ'', i, v, h, g', ok⟩ := h
  exact ⟨ρ'', i, v, h, g.trans g', ok⟩

/-! The bytes of the program -/

theorem Chunk.piece_eq (c : Chunk) (off n : Nat) :
    c.piece off n = c.data / 256^(off - c.off) % 256^n := by
  show c.data >>> (8 * (off - c.off)) % 256^n = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem Chunk.read_eq (c : Chunk) (off n : Nat) : c.read off n =
    cond (Nat.ble c.off off && Nat.ble (off+n) (c.off+c.size))
      (some (c.data / 256^(off - c.off) % 256^n)) none := by
  simp only [Chunk.read, Chunk.piece_eq]

theorem Chunk.piece_byte (c : Chunk) {off i : Nat} (le : c.off ≤ off) (lt : i < 16) :
    Nat.shiftRight (c.piece off 16) (8*i) % 256 = c.byte (off+i) := by
  show c.piece off 16 >>> (8*i) % 256 = _
  rw [Chunk.piece_eq, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Chunk.byte,
    show (2^8 : Nat) = 256 from rfl, show off + i - c.off = off - c.off + i by omega, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  generalize c.data / 256^(off - c.off) = m
  rw [show (256 : Nat)^16 = 256^i * 256^(16-i) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  refine Nat.mod_mod_of_dvd _ ?_
  rw [show 16 - i = (15 - i) + 1 by omega, Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

/-- The instruction at an offset, by the bytes there. -/
theorem Cfg.insn_eq {C : Cfg} (text : C.text = none) (off : Nat) : C.insn off =
    cond (Nat.ble C.code.off off && Nat.ble (off+16) (C.code.off+C.code.size))
      (match C.dec (window fun i => C.code.byte (off+i)) off with
      | some i => cond (Nat.ble i.size 16) (some i) none
      | none => none) none := by
  unfold Cfg.insn
  rw [text]
  dsimp only
  cases h : Nat.ble C.code.off off with
  | false => rfl
  | true =>
    have e : (window fun i => Nat.shiftRight (C.code.piece off 16) (8*i) % 256) =
        window fun i => C.code.byte (off+i) := by
      funext i
      unfold window
      cases lt : Nat.blt i 16 with
      | false => rfl
      | true => exact C.code.piece_byte (Nat.le_of_ble_eq_true h) (by simpa using lt)
    rw [e]
    rfl

/-! The map of registers -/

theorem Map.get_empty {α : Type} : ∀ (d i : Nat), (Map.empty d : Map α).get i = none
  | 0, i => by unfold Map.empty Map.get; cases Nat.beq 0 i <;> rfl
  | d+1, i => by
    simp only [Map.empty, Map.get]
    cases Nat.beq (i%2) 0 <;> exact get_empty d _

/-- What a map holds after `put` is the new value or an old one. An old one can be lost. -/
theorem Map.get_of_put {α : Type} {v : Option α} {w : α} : ∀ {m : Map α} {i j : Nat},
    (m.put i v).get j = some w → j = i ∧ v = some w ∨ j ≠ i ∧ m.get j = some w
  | .leaf _ _, i, j, h => by
    unfold Map.put Map.get at h
    cases e : Nat.beq i j with
    | true => rw [e] at h; exact .inl ⟨(Nat.eq_of_beq_eq_true e).symm, h⟩
    | false => rw [e] at h; cases h
  | .fork l r, i, j, h => by
    have b : ∀ k : Nat, Nat.beq (k%2) 0 = decide (k%2 = 0) := fun k => by
      rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
    unfold Map.put at h
    rw [b i] at h
    by_cases ei : i%2 = 0 <;> by_cases ej : j%2 = 0 <;>
      simp only [ei, ej, decide_true, decide_false, Bool.cond_true, Bool.cond_false, Map.get,
        b j] at h ⊢
    · exact (get_of_put h).imp (fun h => ⟨by omega, h.2⟩) fun h => ⟨by omega, h.2⟩
    · exact .inr ⟨by omega, h⟩
    · exact .inr ⟨by omega, h⟩
    · exact (get_of_put h).imp (fun h => ⟨by omega, h.2⟩) fun h => ⟨by omega, h.2⟩

end AsIf.Machine.Sym
