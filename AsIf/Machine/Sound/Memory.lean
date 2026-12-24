import AsIf.Machine.Memory
import AsIf.Machine.Sound.Value

/-!
The memory part of the symbolic executor is sound: loads, stores, the bytes that a callee may
change, the constants of the program, and the bytes of an instruction.

A load goes through the writes, latest first. `scan_sound` follows it: a write that does not meet
the load changes nothing there, and a write to the same address gives its value. The constants and
the code are in memory that cannot be written, so they are still what they were at the start.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

variable {X : Ctx} {Q : Exit → Defs → Prop} {C : Cfg} {E : Env} {st : St} {s : State}
  {ρ : Defs} {n : Nat} {x y : W64}

/-! How two ranges lie -/

theorem Val.eval_place {a : Val} {i o : Nat} (B : W64) (ρ : Defs) (h : a.place = some (i, o)) :
    a.eval B ρ = ρ i + BitVec.ofNat 64 o := by
  cases a <;> simp only [Val.place, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    simp [Val.eval]
  · obtain ⟨rfl, rfl⟩ := h
    rfl

/-- What `relate` found, for the same definition and two offsets. -/
theorem relate_cases {a b : Val} {k m : Nat} (B : W64) (ρ : Defs) :
    (relate a k b m = .same → a.eval B ρ = b.eval B ρ) ∧
    (relate a k b m = .apart → (a.eval B ρ).toNat + k ≤ (b.eval B ρ).toNat ∨
      (b.eval B ρ).toNat + m ≤ (a.eval B ρ).toNat) := by
  unfold relate
  cases ha : a.place with
  | none => simp
  | some p =>
    cases hb : b.place with
    | none => simp
    | some q =>
      obtain ⟨i, x⟩ := p
      obtain ⟨j, y⟩ := q
      rw [Val.eval_place B ρ ha, Val.eval_place B ρ hb]
      dsimp only
      cases hij : Nat.beq i j with
      | false => simp
      | true =>
        cases Nat.eq_of_beq_eq_true hij
        generalize ρ i = r
        have := r.isLt
        have ex : (r + BitVec.ofNat 64 x).toNat = (r.toNat + x % 2^64) % 2^64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have ey : (r + BitVec.ofNat 64 y).toNat = (r.toNat + y % 2^64) % 2^64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [Bool.cond_true]
        cases hd : Nat.beq ((y + (2^64 - x % 2^64)) % 2^64) 0 with
        | true =>
          have := Nat.eq_of_beq_eq_true hd
          refine ⟨fun _ => BitVec.eq_of_toNat_eq ?_, fun h => by simp at h⟩
          rw [ex, ey]
          omega
        | false =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [Bool.cond_false] at h
            cases hc : Nat.ble k ((y + (2^64 - x % 2^64)) % 2^64) &&
              Nat.ble ((y + (2^64 - x % 2^64)) % 2^64 + m) (2^64) <;> simp [hc] at h
          · have := Nat.ne_of_beq_eq_false hd
            simp only [Bool.cond_false] at h
            cases hc : Nat.ble k ((y + (2^64 - x % 2^64)) % 2^64) &&
              Nat.ble ((y + (2^64 - x % 2^64)) % 2^64 + m) (2^64) with
            | false => simp [hc] at h
            | true =>
              simp only [Bool.and_eq_true, Nat.ble_eq] at hc
              rw [ex, ey]
              omega

theorem relate_same {a b : Val} {k m : Nat} (B : W64) (ρ : Defs) (h : relate a k b m = .same) :
    a.eval B ρ = b.eval B ρ := (relate_cases B ρ).1 h

/-- This needs no condition on the ends of the ranges: `relate` has checked them. -/
theorem relate_apart {a b : Val} {k m : Nat} (B : W64) (ρ : Defs) (h : relate a k b m = .apart) :
    (a.eval B ρ).toNat + k ≤ (b.eval B ρ).toNat ∨ (b.eval B ρ).toNat + m ≤ (a.eval B ρ).toNat :=
  (relate_cases B ρ).2 h

/-! The part of the stack that the function may use -/

theorem inFrame_sound {a : Val} (h : C.inFrame a n = true) (hs : Stack C X ρ) :
    (ρ C.sp).toNat - C.frame ≤ (a.eval X.base ρ).toNat ∧
    (a.eval X.base ρ).toNat + n ≤ (ρ C.sp).toNat ∧
    allowed X.rd (a.eval X.base ρ).toNat n = true ∧
    allowed X.wr (a.eval X.base ρ).toNat n = true := by
  cases a <;> simp only [Cfg.inFrame, Bool.false_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rename_i i o
  obtain ⟨⟨hi, lo⟩, hi'⟩ := h
  cases Nat.eq_of_beq_eq_true hi
  have room := hs.room
  have lt := (ρ C.sp).isLt
  have e : (Val.eval X.base ρ (.plus C.sp o)).toNat = ((ρ C.sp).toNat + o % 2^64) % 2^64 := by
    rw [Val.eval, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : (ρ C.sp).toNat - C.frame ≤ (Val.eval X.base ρ (.plus C.sp o)).toNat := by
    rw [e]; omega
  have h2 : (Val.eval X.base ρ (.plus C.sp o)).toNat + n ≤ (ρ C.sp).toNat := by
    rw [e]; omega
  exact ⟨h1, h2,
    allowed_iff_range.2 ⟨by omega, fun z l g => hs.rd z (by omega) (by omega)⟩,
    allowed_iff_range.2 ⟨by omega, fun z l g => hs.wr z (by omega) (by omega)⟩⟩

/-! The bytes of the program -/

/-- The bytes of a chunk are the same later. -/
theorem Chunk.Loaded.later {c : Chunk} {rd wr : Nat → Bool} {m m' : Mem}
    (h : c.Loaded E rd wr m) (g : ∀ a, rd a = true → wr a = false → m' a = m a) :
    c.Loaded E rd wr m' :=
  { h with byte := fun i l u => by rw [g _ (h.rd i l u) (h.wr i l u), h.byte i l u] }

/-- An access to a chunk. -/
theorem Chunk.Loaded.access {c : Chunk} {rd wr : Nat → Bool} {m : Mem} (h : c.Loaded E rd wr m)
    {p : W64} (l : c.off ≤ p.toNat) (u : p.toNat + n ≤ c.off + c.size) :
    allowed rd (E.base + p).toNat n = true ∧
      m.read (E.base + p).toNat n = c.data / 256^(p.toNat - c.off) % 256^n := by
  have size := h.size
  have e : (E.base + p).toNat = (E.base.toNat + p.toNat) % 2^64 := BitVec.toNat_add _ _
  by_cases z : n = 0
  · subst z
    exact ⟨allowed_zero (Nat.le_of_lt (E.base + p).isLt), by simp [Mem.read_zero, Nat.mod_one]⟩
  · have room := h.room (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at e
    rw [e]
    refine ⟨allowed_iff.2 ⟨by omega, fun i lt => ?_⟩, Mem.read_eq fun i lt => ?_⟩
    · rw [Nat.add_assoc]
      exact h.rd _ (by omega) (by omega)
    · rw [Nat.add_assoc, h.byte _ (by omega) (by omega), Chunk.byte, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, show p.toNat + i - c.off = p.toNat - c.off + i by omega]

theorem Inv.chunk {c : Chunk} (h : Inv C E X st ρ s) (g : c.Loaded E X.rd X.wr X.mem) :
    c.Loaded E X.rd X.wr s.mem := g.later h.same

/-! Loads -/

/-- The value of a cell, after its bytes were stored and read again. -/
theorem SV.Ok.cell {B : W64} {v : SV} (h : v.Ok B ρ n x) {k : Nat}
    (c : k = 8 ∨ v.tag ≠ .d ∧ (v.tag = .word → v.bits ≤ 8*k) ∧ (v.tag ≠ .word → k = 4)) :
    v.Ok B ρ n (BitVec.ofNat 64 (x.toNat % 256^k)) := by
  rcases c with rfl | ⟨nd, hw, hn⟩
  · rw [Nat.mod_eq_of_lt (show x.toNat < 256^8 from x.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h
  · by_cases t : v.tag = .word
    · have e := h.word t
      have : x.toNat < 256^k := by
        rw [pow256, e]
        exact Nat.lt_of_lt_of_le h.bits (Nat.pow_le_pow_right (by decide) (hw t))
      rw [Nat.mod_eq_of_lt this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact h
    · cases hn t
      have e : lo (BitVec.ofNat 64 (x.toNat % 256^4)) = lo x := by
        apply BitVec.eq_of_toNat_eq
        simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      refine ⟨?_, h.bits, h.below⟩
      have same := h.same
      cases ht : v.tag <;> simp only [ht, Tag.Same, ne_eq, not_true_eq_false] at same nd t ⊢ <;>
        rw [e] <;> exact same

/-- Outside of the latest write the memory is as before it. -/
theorem Holds.before {w : Write} {ws : List Write} {m : Mem} (h : Holds X ρ n (w::ws) m) :
    ∃ m', Holds X ρ n ws m' ∧ ∀ a, X.rd a = true → (a < (w.addr.eval X.base ρ).toNat ∨
      (w.addr.eval X.base ρ).toNat + w.n ≤ a) → m a = m' a := by
  obtain ⟨_, _, m', hm, hw⟩ := h
  refine ⟨m', hm, fun a r o => ?_⟩
  cases hv : w.sv with
  | none =>
    simp only [hv] at hw
    exact hw a r o
  | some v =>
    simp only [hv] at hw
    obtain ⟨_, _, _, _, eq⟩ := hw
    rw [eq a r, Mem.write_out _ _ o]

theorem scan_sound {own : Bool} {a : Val} {k : Next} {l : List Write} {m : Mem}
    (mine : own = true → allowed X.rd (a.eval X.base ρ).toNat n = true)
    (h : Holds X ρ st.next l m) (w : (scan own st n a k l).wp X Q ρ) :
    allowed X.rd (a.eval X.base ρ).toNat n = true ∧
      Gives X Q k st ρ (BitVec.ofNat 64 (m.read (a.eval X.base ρ).toNat n)) := by
  induction l generalizing m with
  | nil =>
    obtain ⟨c, w⟩ := w
    have c : allowed X.rd (a.eval X.base ρ).toNat n = true := c
    refine ⟨c, ?_⟩
    rw [Mem.read_allowed c h]
    refine Gives.fresh w rfl ?_
    rw [← pow256]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Mem.read_lt _ _ _)
  | cons c cs ih =>
    -- A write that does not meet the load.
    have skip (g : (a.eval X.base ρ).toNat + n ≤ (c.addr.eval X.base ρ).toNat ∨
        (c.addr.eval X.base ρ).toNat + c.n ≤ (a.eval X.base ρ).toNat)
        (w : (scan own st n a k cs).wp X Q ρ) :
        allowed X.rd (a.eval X.base ρ).toNat n = true ∧
          Gives X Q k st ρ (BitVec.ofNat 64 (m.read (a.eval X.base ρ).toNat n)) := by
      obtain ⟨m', hm, eq⟩ := h.before
      obtain ⟨al, gi⟩ := ih hm w
      refine ⟨al, ?_⟩
      rwa [Mem.read_congr fun i lt => eq _ ((allowed_iff.1 al).2 i lt) (by omega)]
    -- The bytes are of several writes, or not known.
    have other (w : (mixed own st k).wp X Q ρ) :
        allowed X.rd (a.eval X.base ρ).toNat n = true ∧
          Gives X Q k st ρ (BitVec.ofNat 64 (m.read (a.eval X.base ρ).toNat n)) := by
      unfold mixed at w
      cases o : own with
      | false => rw [o] at w; exact w.elim
      | true =>
        rw [o] at w
        exact ⟨mine o, _, _, _, w _ trivial, .set _ _ _,
          .full (Defs.set_same _ _ _).symm (Nat.lt_succ_self _)⟩
    unfold scan at w
    cases hr : relate a n c.addr c.n with
    | clash => simp only [hr] at w; exact other w
    | apart =>
      simp only [hr] at w
      exact skip (relate_apart X.base ρ hr) w
    | unknown =>
      simp only [hr] at w
      exact skip w.1 w.2
    | same =>
      simp only [hr] at w
      have e := relate_same X.base ρ hr
      obtain ⟨_, _, m', _, hw⟩ := h
      cases hv : c.sv with
      | none => simp only [hv] at w; exact other w
      | some v =>
        simp only [hv] at w hw
        obtain ⟨y, ok, co, al, eq⟩ := hw
        rw [← e] at al eq
        have rd {j : Nat} (le : j ≤ c.n) : m.read (a.eval X.base ρ).toNat j = y.toNat % 256^j := by
          rw [Mem.read_allowed (allowed_le al le) eq, Mem.read_write_prefix _ _ _ le]
        cases hn : Nat.beq n c.n with
        | true =>
          cases Nat.eq_of_beq_eq_true hn
          simp only [hn, Bool.cond_true] at w
          exact ⟨al, by rw [rd (Nat.le_refl _)]; exact Gives.pure w (ok.cell co)⟩
        | false =>
          simp only [hn, Bool.cond_false] at w
          cases hl : Nat.blt n c.n && Nat.ble c.n 8 with
          | true =>
            simp only [hl, Bool.cond_true] at w
            simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hl
            have le : n ≤ c.n := Nat.le_of_lt hl.1
            refine ⟨allowed_le al le, ?_⟩
            obtain ⟨ρ', i, u, w, g, ok, _⟩ := shorten_sound ok w
            have r : (Un.zext (8*n)).eval y = BitVec.ofNat 64 (y.toNat % 256^n) := by
              apply BitVec.eq_of_toNat_eq
              show ((y.setWidth (8*n)).setWidth 64).toNat = _
              rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, pow256]
            rw [r, ← rd le] at ok
            exact ⟨ρ', i, u, w, g, ok⟩
          | false =>
            simp only [hl, Bool.cond_false] at w
            cases hf : Nat.beq n 8 && Nat.beq c.n 4 with
            | false => simp only [hf, Bool.cond_false] at w; exact other w
            | true =>
              simp only [hf, Bool.cond_true] at w
              rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hf
              obtain ⟨rfl, four⟩ := hf
              have nd : v.tag ≠ .d := (co.resolve_left (by omega)).1
              have low : lo (BitVec.ofNat 64 (m.read (a.eval X.base ρ).toNat 8)) = lo y := by
                have r := rd (j := 4) (by omega)
                rw [Mem.read_prefix m _ (show 4 ≤ 8 by decide)] at r
                apply BitVec.eq_of_toNat_eq
                simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                omega
              have ok := ok.lower nd low
              cases ho : own with
              | true => rw [ho] at w; exact ⟨mine ho, .pure w ok⟩
              | false => rw [ho] at w; exact ⟨w.1, .pure w.2 ok⟩

theorem load_sound {a : SV} {k : Next} (h : Inv C E X st ρ s)
    (ok : a.Ok X.base ρ st.next x) (w : (load C n a st k).wp X Q ρ) :
    allowed s.rd x.toNat n = true ∧
      Gives X Q k st ρ (BitVec.ofNat 64 (s.mem.read x.toNat n)) := by
  have base := h.fixed.base
  have rom := h.chunk h.fixed.const
  unfold load at w
  cases t : a.tag with
  | word =>
    simp only [t] at w
    rw [ok.word t, h.rd]
    -- A load that goes through the writes.
    have go (w : (cond (Nat.ble n 8) (scan (C.inFrame a.val n) st n a.val k st.mem)
        (.fail 0)).wp X Q ρ) :
        allowed X.rd (a.val.eval X.base ρ).toNat n = true ∧
          Gives X Q k st ρ (BitVec.ofNat 64 (s.mem.read (a.val.eval X.base ρ).toNat n)) := by
      cases le : Nat.ble n 8 with
      | false => simp only [le, Bool.cond_false, Prog.wp] at w
      | true =>
        simp only [le, Bool.cond_true] at w
        exact scan_sound (fun f => (inFrame_sound f h.fixed.stack).2.2.1) h.mem w
    cases hv : a.val with
    | const c => simp only [hv] at w go; exact go w
    | node i => simp only [hv] at w go; exact go w
    | plus i o => simp only [hv] at w go; exact go w
    | image off =>
      simp only [hv] at w
      rw [Chunk.read_eq] at w
      cases r : Nat.ble C.rom.off off && Nat.ble (off+n) (C.rom.off+C.rom.size) with
      | false => simp only [r, Bool.cond_false, Prog.wp] at w
      | true =>
        simp only [r, Bool.cond_true] at w
        cases le : Nat.ble n 8 with
        | false => simp only [le, Bool.cond_false, Prog.wp] at w
        | true =>
          simp only [le, Bool.cond_true] at w
          simp only [Bool.and_eq_true, Nat.ble_eq] at r
          rw [Val.eval, base]
          by_cases z : n = 0
          · subst z
            refine ⟨allowed_zero (Nat.le_of_lt (BitVec.isLt _)), ?_⟩
            simp only [Nat.pow_zero, Nat.mod_one] at w
            exact Gives.pure w (num_ok _ _ _ _)
          · have size := rom.size
            have room := rom.room (by omega)
            have e : (BitVec.ofNat 64 off).toNat = off := by
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            obtain ⟨al, rd⟩ := rom.access (p := BitVec.ofNat 64 off) (n := n) (by omega) (by omega)
            refine ⟨al, ?_⟩
            rw [rd, e]
            exact Gives.pure w (num_ok _ _ _ _)
    | mix i off =>
      simp only [hv] at w
      cases le : Nat.ble n 8 with
      | false => simp only [le, Bool.cond_false, Prog.wp] at w
      | true =>
        simp only [le, Bool.cond_true] at w
        obtain ⟨⟨l, u⟩, w⟩ := w
        rw [h.fixed.rom] at l u
        obtain ⟨al, rd⟩ := rom.access l u
        rw [Val.eval, base, BitVec.add_assoc]
        refine ⟨al, ?_⟩
        rw [rd]
        refine Gives.fresh w ?_ ?_
        · rw [Node.eval, Chunk.get, h.fixed.rom]
          rfl
        · rw [Node.eval, Chunk.get, BitVec.toNat_ofNat, ← pow256]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (pow256_pos n))
  | d => simp only [t, Prog.wp] at w
  | half => simp only [t, Prog.wp] at w
  | s => simp only [t, Prog.wp] at w

/-! Stores -/

/-- A write to memory that may be written, as the first entry of the list. -/
theorem Inv.write (h : Inv C E X st ρ s) {a : Val} {v : SV} {y' : W64} (b : a.below st.next)
    (al : allowed X.wr (a.eval X.base ρ).toNat n = true) (ok : v.Ok X.base ρ st.next y')
    (e : y'.toNat % 256^n = y.toNat % 256^n)
    (c : n = 8 ∨ v.tag ≠ .d ∧ (v.tag = .word → v.bits ≤ 8*n) ∧ (v.tag ≠ .word → n = 4)) :
    Inv C E X { st with mem := ⟨a, n, some v⟩ :: st.mem } ρ
      { s with mem := s.mem.write (a.eval X.base ρ).toNat n y.toNat } :=
  { h with
    mem := ⟨b, allowed_room al, s.mem, h.mem, y', ok, c, allowed_mono al h.fixed.sub,
      fun z _ => congrFun (Mem.write_congr _ _ e.symm) z⟩
    same := fun z r w => by
      have o : ¬ ((a.eval X.base ρ).toNat ≤ z ∧ z < (a.eval X.base ρ).toNat + n) := fun g => by
        rw [allowed_at al g.1 g.2] at w
        cases w
      show s.mem.write _ _ _ z = _
      rw [Mem.write_out _ _ (by omega)]
      exact h.same z r w }

theorem store_sound {a v : SV} {k : St → Prog} (h : Inv C E X st ρ s)
    (oka : a.Ok X.base ρ st.next x) (okv : v.Ok X.base ρ st.next y)
    (w : (store C n a v st k).wp X Q ρ) :
    allowed s.wr x.toNat n = true ∧ ∃ ρ' st', (k st').wp X Q ρ' ∧ Grows ρ ρ' st.next st'.next ∧
      st'.regs = st.regs ∧ Inv C E X st' ρ' { s with mem := s.mem.write x.toNat n y.toNat } := by
  unfold store at w
  cases t : a.tag with
  | word =>
    simp only [t] at w
    cases le : Nat.ble n 8 with
    | false => simp only [le, Bool.cond_false, Prog.wp] at w
    | true =>
      simp only [le, Bool.cond_true] at w
      obtain ⟨ρ', m, u, w, g, y', ok, e, c⟩ := cut_sound okv (Nat.le_of_ble_eq_true le) w
      have h' := h.grow g
      have ea : a.val.eval X.base ρ' = x := by
        rw [Val.eval_grow X.base oka.below g, oka.word t]
      have fin : allowed X.wr x.toNat n = true ∧
          (k { st with next := m, mem := ⟨a.val, n, some u⟩ :: st.mem }).wp X Q ρ' := by
        cases f : C.inFrame a.val n with
        | true =>
          simp only [f, Bool.cond_true] at w
          exact ⟨ea ▸ (inFrame_sound f h'.fixed.stack).2.2.2, w⟩
        | false =>
          simp only [f, Bool.cond_false] at w
          exact ⟨ea ▸ w.1, w.2⟩
      have i := h'.write (y := y) (oka.below.grow g.1) (ea ▸ fin.1) ok e c
      rw [ea] at i
      exact ⟨h.wr ▸ fin.1, ρ', _, fin.2, g, rfl, i⟩
  | d => simp only [t, Prog.wp] at w
  | half => simp only [t, Prog.wp] at w
  | s => simp only [t, Prog.wp] at w

/-! Calls -/

/-- A callee may have changed the `f` bytes from `low` on. -/
theorem junk_sound {l : List Write} {m m' : Mem} {low : Val} {f : Nat} (h : Holds X ρ n l m)
    (b : low.below n) (room : (low.eval X.base ρ).toNat + f ≤ 2^64)
    (eq : ∀ a, X.rd a = true → (a < (low.eval X.base ρ).toNat ∨
      (low.eval X.base ρ).toNat + f ≤ a) → m' a = m a) :
    Holds X ρ n (⟨low, f, none⟩ :: l) m' := ⟨b, room, m, h, eq⟩

/-! Instructions -/

theorem insn_sound (h : Inv C E X st ρ s) {off : Nat} {i : Insn} (hi : C.insn off = some i)
    (pc : s.pc = E.base + BitVec.ofNat 64 off) : fetch C.dec E s = some i := by
  have code := h.chunk h.fixed.code
  have size := code.size
  cases text : C.text with
  | some t =>
    unfold Cfg.insn at hi
    rw [text] at hi
    dsimp only at hi
    cases lt : Nat.blt off (C.code.off + C.code.size) && Nat.blt off (2^64) with
    | false => rw [lt] at hi; cases hi
    | true =>
      rw [lt, Bool.cond_true] at hi
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at lt
      have ⟨top, small⟩ := lt
      have lt : off < E.size := Nat.lt_of_lt_of_le top size
      split at hi
      · rename_i i' e
        cases z : Nat.beq i'.size 0 with
        | false => rw [z] at hi; cases hi
        | true =>
          rw [z] at hi
          cases hi
          have z := Nat.eq_of_beq_eq_true z
          have eo : (s.pc - E.base).toNat = off := by
            rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by omega)
          unfold fetch
          simp only [eo, t.same, e, z, allowed_zero (Nat.le_of_lt s.pc.isLt), List.range_zero,
            List.all_nil, Bool.and_true, decide_eq_true (show off + 0 ≤ E.size by omega),
            Bool.cond_true]
      · cases hi
  | none =>
  rw [Cfg.insn_eq text] at hi
  cases r : Nat.ble C.code.off off && Nat.ble (off+16) (C.code.off+C.code.size) with
  | false => simp only [r, Bool.cond_false, reduceCtorEq] at hi
  | true =>
    simp only [r, Bool.cond_true] at hi
    simp only [Bool.and_eq_true, Nat.ble_eq] at r
    have room := code.room (by omega)
    have eo : (s.pc - E.base).toNat = off := by
      rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have ep : s.pc.toNat = E.base.toNat + off := by
      rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have ew : (window fun j => (s.mem (s.pc.toNat + j)).toNat) =
        window fun j => C.code.byte (off+j) := by
      funext j
      unfold window
      cases lt : Nat.blt j 16 with
      | false => rfl
      | true =>
        have : j < 16 := by simpa using lt
        simp only [Bool.cond_true]
        rw [ep, Nat.add_assoc, code.byte _ (by omega) (by omega)]
    unfold fetch
    simp only [eo, ew]
    cases d : C.dec (window fun j => C.code.byte (off+j)) off with
    | none => simp only [d, reduceCtorEq] at hi
    | some i' =>
      simp only [d] at hi
      cases z : Nat.ble i'.size 16 with
      | false => simp only [z, Bool.cond_false, reduceCtorEq] at hi
      | true =>
        simp only [z, Bool.cond_true, Option.some.injEq] at hi
        subst hi
        have z := Nat.le_of_ble_eq_true z
        have c : (decide (off + i'.size ≤ E.size) && allowed s.rd s.pc.toNat i'.size &&
            (List.range i'.size).all fun j => !s.wr (s.pc.toNat + j)) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, allowed_iff,
            List.all_eq_true, ep, h.rd, h.wr]
          refine ⟨⟨by omega, by omega, fun j lt => ?_⟩, fun j lt => ?_⟩
          · rw [Nat.add_assoc]
            exact code.rd _ (by omega) (by omega)
          · rw [List.mem_range] at lt
            rw [Nat.add_assoc, code.wr _ (by omega) (by omega)]
            rfl
        simp only [c, Bool.cond_true]

end AsIf.Machine.Sym
