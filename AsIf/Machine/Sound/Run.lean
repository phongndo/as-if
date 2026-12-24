import AsIf.Machine.Function
import AsIf.Machine.Transforms
import AsIf.Machine.Sound.Memory

/-!
Every execution of the machine follows the program that the symbolic executor writes: instructions,
branches, calls and ends.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

variable {X : HCtx} {Q : Post} {K K' : Heap} {C : Cfg} {E : Env} {st : St} {s : State}
  {ρ ρ' ρ'' : Defs} {n n' n'' : Nat} {x y : W64}

/-! Registers -/

theorem lo_half (a b : W64) : lo (half a b) = lo b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lo, half, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and]
  have h : ∀ i, i < 32 → (0xffffffff00000000#64).getLsbD i = false ∧
      (0xffffffff#64).getLsbD i = true := by decide +kernel
  simp [(h i hi).1, (h i hi).2]

theorem Inv.put {d : Nat} {v : Option SV} (i : Inv C E X K st ρ s)
    (ok : ∀ w, v = some w → w.Ok X.base ρ st.next x) :
    Inv C E X K (st.put d v) ρ (s.put d x) := {
  fixed := i.fixed
  regs := fun r w e => by
    show SV.Ok X.base ρ st.next w ((s.put d x).reg r)
    rcases Map.get_of_put e with ⟨h, e'⟩ | ⟨h, e'⟩
    · subst h
      simpa [State.put] using ok w e'
    · simpa [State.put, h] using i.regs r w e'
  mem := i.mem
  same := i.same
  heap := i.heap.congr rfl rfl rfl fun _ _ => rfl
  ctl := i.ctl
  next := i.next }

theorem State.put_self (s : State) (r : Nat) : s.put r (s.reg r) = s := by
  have : (fun q => cond (Nat.beq q r) (s.reg r) (s.reg q)) = s.reg := by
    funext q
    cases h : Nat.beq q r with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true h]; rfl
  simp only [State.put, this]

/-- The execution goes on in the same state of the machine, with more definitions. -/
def Stays (C : Cfg) (E : Env) (X : HCtx) (Q : Post) (K : Heap) (k : St → Prog) (st : St)
    (ρ : Defs) (s : State) : Prop :=
  ∃ ρ' st', (k st').wpH X Q K ρ' ∧ Inv C E X K st' ρ' s ∧ Grows ρ ρ' st.next st'.next

/-- A register gets a new definition: one of the words that the program goes on with is the word in
the register. -/
theorem renew_sound {r : Nat} {f : Option (Tag × Val)} {k : St → Prog} (i : Inv C E X K st ρ s)
    (fit : Fits X.base ρ f (s.reg r)) (h : (renew st r f k).wpH X Q K ρ) :
    Stays C E X Q K k st ρ s := by
  have g := Grows.set ρ st.next (s.reg r)
  have j := (i.grow g).put (d := r) (v := some ⟨.word, 64, .node st.next⟩) fun w e => by
    cases e
    exact SV.Ok.full (Defs.set_same _ _ _).symm (Nat.lt_succ_self _)
  rw [State.put_self] at j
  exact ⟨_, _, h _ fit, j, g⟩

theorem settleReg_sound {r : Nat} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (settleReg r st k).wpH X Q K ρ) : Stays C E X Q K k st ρ s := by
  unfold settleReg at h
  split at h
  · exact ⟨ρ, st, h, i, .refl⟩
  · exact renew_sound (f := none) i trivial h

theorem settle_sound {e : Exp} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (settle e st k).wpH X Q K ρ) : Stays C E X Q K k st ρ s := by
  induction e generalizing st ρ k with
  | reg r => exact settleReg_sound i h
  | const n => exact ⟨ρ, st, h, i, .refl⟩
  | image off => exact ⟨ρ, st, h, i, .refl⟩
  | un o a iha => exact iha i h
  | bi o a b iha ihb =>
    unfold settle at h
    cases z : cancels o a b with
    | true => rw [z] at h; exact ⟨ρ, st, h, i, .refl⟩
    | false =>
      rw [z] at h
      obtain ⟨ρ1, st1, h, i, g1⟩ := iha i h
      obtain ⟨ρ2, st2, h, i, g2⟩ := ihb i h
      exact ⟨ρ2, st2, h, i, g1.trans g2⟩
  | tr o a b c iha ihb ihc =>
    obtain ⟨ρ1, st1, h, i, g1⟩ := iha i h
    obtain ⟨ρ2, st2, h, i, g2⟩ := ihb i h
    obtain ⟨ρ3, st3, h, i, g3⟩ := ihc i h
    exact ⟨ρ3, st3, h, i, (g1.trans g2).trans g3⟩

theorem settleRegs_sound {k : St → Prog} : ∀ {rs : List Nat} {st : St} {ρ : Defs},
    Inv C E X K st ρ s → (settleRegs rs st k).wpH X Q K ρ → Stays C E X Q K k st ρ s
  | [], st, ρ, i, h => ⟨ρ, st, h, i, .refl⟩
  | _::_, _, _, i, h => by
    obtain ⟨_, _, h, i, g1⟩ := settleReg_sound i h
    obtain ⟨ρ2, st2, h, i, g2⟩ := settleRegs_sound i h
    exact ⟨ρ2, st2, h, i, g1.trans g2⟩

/-- The execution goes on in a related state, with a heap that may have changed. -/
def Goes (C : Cfg) (E : Env) (X : HCtx) (Q : Post) (k : St → Prog) (st : St)
    (ρ : Defs) (s s' : State) : Prop :=
  s'.pc = s.pc ∧ s'.tick = s.tick ∧ ∃ ρ' st' K, (k st').wpH X Q K ρ' ∧ Inv C E X K st' ρ' s' ∧
    Grows ρ ρ' st.next st'.next

theorem Goes.after {k : St → Prog} {st1 : St} {ρ1 : Defs} {s' : State}
    (g : Grows ρ ρ1 st.next st1.next) (h : Goes C E X Q k st1 ρ1 s s') :
    Goes C E X Q k st ρ s s' := by
  obtain ⟨p, t, ρ', st', K, h, i, g'⟩ := h
  exact ⟨p, t, ρ', st', K, h, i, g.trans g'⟩

theorem Goes.put {k : St → Prog} {d : Nat} (i : Inv C E X K st ρ s)
    (h : Gives X Q K (fun v st => k (st.put d (some v))) st ρ x) :
    Goes C E X Q k st ρ s (s.put d x) := by
  obtain ⟨ρ', n, v, hk, g, ok⟩ := h
  exact ⟨rfl, rfl, ρ', _, K, hk, (i.grow g).put fun w e => by cases e; exact ok, g⟩

theorem Inv.exp {k : Next} {e : Exp} (i : Inv C E X K st ρ s) (h : (exp e st k).wpH X Q K ρ) :
    Gives X Q K k st ρ (e.eval E s) :=
  exp_sound i.fixed.base i.regs h

theorem ofNat_ne {n : Nat} (h : Nat.beq (n % 2^64) 0 = false) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  rw [show n % 2^64 = 0 by simpa using this] at h
  cases h

theorem guard_sound {e : Exp} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (guard e st k).wpH X Q K ρ) : e.eval E s ≠ 0#64 ∧ ∃ ρ' st', (k st').wpH X Q K ρ' ∧
      Inv C E X K st' ρ' s ∧ Grows ρ ρ' st.next st'.next := by
  obtain ⟨ρ', n, ⟨t, b, v⟩, hk, g, ok⟩ := i.exp h
  cases t
  case word =>
    have e := ok.word rfl
    cases v
    case const m =>
      dsimp only at hk
      cases hz : Nat.beq (m % 2^64) 0
      · rw [hz] at hk
        exact ⟨e ▸ ofNat_ne hz, ρ', _, hk, i.grow g, g⟩
      · rw [hz] at hk
        exact hk.elim
    all_goals exact ⟨e ▸ hk.1, ρ', _, hk.2, i.grow g, g⟩
  all_goals exact hk.elim

/-- A NaN that becomes any NaN. -/
theorem blurred_sound {o : Kind} {t u : Tag} {j v : W64} (h : blurred o t = some u)
    (same : t.Same x v) : u.Same (pick o j x) v := by
  cases o <;> cases t <;> simp only [blurred, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals simp only [pick]
  all_goals first
    | exact same
    | cases z : isNaN64 x && isNaN64 j with
      | false =>
        first
          | exact .inl same
          | exact same
      | true =>
        rw [Bool.and_eq_true] at z
        refine .inr ⟨z.2, ?_⟩
        first
          | exact same.elim (fun e => e ▸ z.1) (·.2)
          | exact (show x = v from same) ▸ z.1
    | cases z : isNaN32 (lo x) && isNaN32 (lo j) with
      | false =>
        first
          | exact .inl (congrArg lo same)
          | exact .inl same
          | exact same
      | true =>
        rw [Bool.and_eq_true] at z
        refine .inr ⟨by rw [Bool.cond_true, lo_up]; exact z.2, ?_⟩
        first
          | exact same.elim (fun e => e ▸ z.1) (·.2)
          | exact (show lo x = lo v from same) ▸ z.1
          | exact (show x = v from same) ▸ z.1

/-- The first stack pointer has a known value modulo `unit`, so an address next to it is aligned. -/
theorem aligned_sound {a : SV} {m : Nat} (hm : C.mask m = true) (h : C.aligned m a = true)
    (al : (ρ C.sp).toNat % C.unit = C.mod) (ok : a.Ok X.base ρ n x) :
    x &&& BitVec.ofNat 64 m = 0#64 := by
  have key : ∀ o : Nat, (C.mod + o) % (m+1) = 0 →
      (ρ C.sp + BitVec.ofNat 64 o) &&& BitVec.ofNat 64 m = 0#64 := by
    intro o ho
    simp only [Cfg.mask, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hm
    obtain ⟨hm, d⟩ := hm
    have d := Nat.dvd_of_mod_eq_zero d
    have r : (ρ C.sp).toNat % (m+1) = C.mod % (m+1) := by rw [← al, Nat.mod_mod_of_dvd _ d]
    have t : ((ρ C.sp).toNat + o) % (m+1) = 0 := by rw [Nat.add_mod, r, ← Nat.add_mod]; exact ho
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hm with ((rfl | rfl) | rfl) | rfl
    · rw [show 15 % 2^64 = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rw [show 7 % 2^64 = 2^3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rw [show 3 % 2^64 = 2^2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rw [show 1 % 2^64 = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  obtain ⟨t, b, v⟩ := a
  cases t <;> try (simp only [Cfg.aligned] at h; cases h)
  have e := ok.word rfl
  cases v <;> simp only [Cfg.aligned, Val.place] at h <;> try cases h
  all_goals
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [e]
  · simpa [Val.eval] using key 0 h
  · exact key _ h

theorem clear_sound {a : SV} {m : Nat} (h : C.clear m a = true)
    (al : (ρ C.sp).toNat % C.unit = C.mod) (ok : a.Ok X.base ρ n x) :
    x &&& BitVec.ofNat 64 m = 0#64 := by
  have key : ∀ o : Nat, C.mask 15 = true → m < 16 → Nat.land ((C.mod + o) % 16) m = 0 →
      (ρ C.sp + BitVec.ofNat 64 o) &&& BitVec.ofNat 64 m = 0#64 := by
    intro o hm hn ho
    unfold Cfg.mask at hm
    have d : C.unit % 16 = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hm).2
    have r : (ρ C.sp).toNat % 16 = C.mod % 16 := by
      rw [← al, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero d)]
    have u : (ρ C.sp + BitVec.ofNat 64 o).toNat % 16 = (C.mod + o) % 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have z : (BitVec.ofNat 64 m).toNat = m := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, z]
    generalize (ρ C.sp + BitVec.ofNat 64 o).toNat = y at *
    have q : (y &&& m) % 2^4 = y % 2^4 &&& m % 2^4 := Nat.and_mod_two_pow ..
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hn),
      Nat.mod_eq_of_lt (show m < 2^4 from hn)] at q
    rw [q]
    exact (congrArg (Nat.land · m) u).trans ho
  obtain ⟨t, b, v⟩ := a
  cases t <;> try (simp only [Cfg.clear] at h; cases h)
  have e := ok.word rfl
  cases v <;> simp only [Cfg.clear, Val.place] at h <;> try cases h
  all_goals
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨hm, rfl⟩, hn⟩, h⟩ := h
    have hn : m < 16 := Nat.le_of_ble_eq_true hn
    rw [e]
  · simpa [Val.eval] using key 0 hm hn h
  · exact key _ hm hn h

theorem adds_sound {e : Exp} (i : Inv C E X K st ρ s) : (C.adds st e).eval E s = e.eval E s := by
  unfold Cfg.adds
  split
  · rename_i r n
    split
    · rename_i a g
      cases c : C.clear n a with
      | false => rfl
      | true => exact BitVec.add_eq_or_of_and_eq_zero _ _ (clear_sound c i.fixed.align (i.regs r a g))
    · rfl
  · rfl

theorem micro_sound {m : Micro} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (micro C m st k).wpH X Q K ρ) : ∃ s', m.exec E s = some s' ∧ Goes C E X Q k st ρ s s' := by
  unfold micro at h
  cases m with
  | set d e =>
    dsimp only at h
    cases z : C.lazy d && !st.knows e with
    | true =>
      rw [z] at h
      exact ⟨_, rfl, rfl, rfl, ρ, _, _, h, i.put (d := d) (fun _ e => nomatch e), .refl⟩
    | false =>
      rw [z] at h
      obtain ⟨ρ1, st1, h, i, g⟩ := settle_sound i h
      refine ⟨_, rfl, .after g ?_⟩
      dsimp only at h
      split at h
      · rename_i f m
        have m : C.moves e = some f := by
          cases c : C.float d with
          | false => rw [c] at m; cases m
          | true => rw [c] at m; exact m
        obtain ⟨ρ2, n, v, h, g2, ok⟩ := i.exp h
        obtain ⟨ρ3, n', w, h, g3, ok, _⟩ := shorten_sound ok h
        rw [← Cfg.moves_sound m] at ok
        exact ⟨rfl, rfl, ρ3, _, _, h, ((i.grow g2).grow g3).put (d := d) fun w e => by
          cases e; exact ok, g2.trans g3⟩
      · have g := i.exp h
        rw [adds_sound i] at g
        exact .put i g
  | low d e =>
    obtain ⟨ρ1, st1, h, i, g1⟩ := settle_sound i h
    refine ⟨_, rfl, .after g1 ⟨rfl, rfl, ?_⟩⟩
    obtain ⟨ρ2, n, v, h, g2, ok⟩ := i.exp h
    dsimp only at h
    cases t : decide (v.tag = .s) with
    | true =>
      rw [t] at h
      refine ⟨ρ2, _, _, h, (i.grow g2).put fun w e => ?_, g2⟩
      cases e
      refine ⟨?_, ok.bits, ok.below⟩
      have same := ok.same
      rw [of_decide_eq_true t] at same ⊢
      simp only [Tag.Same, lo_half]
      exact same
    | false =>
      rw [t, Bool.cond_false] at h
      obtain ⟨ρ3, m, w, h, g3, ok, same⟩ := take_sound ok h
      refine ⟨ρ3, _, _, h, ((i.grow g2).grow g3).put fun w e => ?_, g2.trans g3⟩
      cases e
      exact ⟨(lo_half _ _).trans same, ok.bits, ok.below⟩
  | load d n a =>
    obtain ⟨ρ1, st1, h, i, g1⟩ := settle_sound i h
    obtain ⟨ρ', m, v, hk, g, ok⟩ := i.exp h
    obtain ⟨al, ρ'', m', w, hk, g', ok'⟩ := load_sound (i.grow g) ok hk
    refine ⟨s.put d (BitVec.ofNat 64 (s.mem.read (a.eval E s).toNat n)), ?_, .after g1
      ⟨rfl, rfl, ρ'', _, _, hk, ((i.grow g).grow g').put fun w e => by cases e; exact ok',
        g.trans g'⟩⟩
    simp only [Micro.exec, al, Bool.cond_true]
  | store n a v =>
    obtain ⟨ρ1, st1, h, i, g1⟩ := settle_sound i h
    obtain ⟨ρ2, st2, h, i, g2⟩ := settle_sound i h
    obtain ⟨ρ', m, w, hk, g, ok⟩ := i.exp h
    have plain {u : Exp} (same : ∀ k, s.mem.write k n (u.eval E s).toNat =
          s.mem.write k n (v.eval E s).toNat)
        (hk : (exp u { st2 with next := m } fun v st => store C n w v st k).wpH X Q K ρ') :
        ∃ s', (Micro.store n a v).exec E s = some s' ∧ Goes C E X Q k st ρ s s' := by
      obtain ⟨ρ'', m', w', hk, g', ok'⟩ := (i.grow g).exp hk
      obtain ⟨al, r3, st3, K3, hk, g3, i3⟩ := store_sound ((i.grow g).grow g') (ok.grow g') ok' hk
      rw [same] at i3
      refine ⟨{ s with mem := s.mem.write (a.eval E s).toNat n (v.eval E s).toNat }, ?_,
        .after g1 (.after g2 ⟨rfl, rfl, r3, st3, K3, hk, i3, (g.trans g').trans g3⟩)⟩
      simp only [Micro.exec, al, Bool.cond_true]
    dsimp only at hk
    split at hk
    · rename_i u m
      cases c : Nat.beq n 4 with
      | false => rw [c] at m; cases m
      | true =>
        rw [c] at m
        cases Nat.eq_of_beq_eq_true c
        refine plain (fun k => Mem.write_congr _ _ ?_) hk
        rw [Cfg.moves_sound m, zext_toNat]
        exact (Nat.mod_mod _ _).symm
    · exact plain (fun _ => rfl) hk
  | junk d =>
    refine ⟨_, rfl, rfl, rfl, ρ, _, _, h, ?_, .refl⟩
    exact Inv.put (d := d) i fun _ e => nomatch e
  | blur o d =>
    dsimp only at h
    split at h
    · exact ⟨_, rfl, rfl, rfl, ρ, _, _, h, Inv.put (d := d) i (fun _ e => nomatch e), .refl⟩
    · rename_i v e
      split at h
      · rename_i t b
        have ok := i.regs d v e
        exact ⟨_, rfl, rfl, rfl, ρ, _, _, h, Inv.put (d := d) i (fun _ e => by
          cases e; exact ⟨blurred_sound b ok.same, ok.bits, ok.below⟩), .refl⟩
      · exact h.elim
  | guard e =>
    obtain ⟨ρ1, st1, h, i, g1⟩ := settle_sound i h
    have plain : ∀ {e : Exp}, (guard e st1 k).wpH X Q K ρ1 →
        ∃ s', (Micro.guard e).exec E s = some s' ∧ Goes C E X Q k st ρ s s' := by
      intro e h
      obtain ⟨ne, ρ2, st2, r⟩ := guard_sound i h
      refine ⟨s, ?_, .after g1 ⟨rfl, rfl, ρ2, st2, _, r⟩⟩
      simp only [Micro.exec]
      rw [show (e.eval E s == 0#64) = false by simpa using ne]
      rfl
    dsimp only at h
    split at h
    · rename_i a m _
      cases hm : C.mask m with
      | false => rw [hm] at h; exact plain h
      | true =>
      rw [hm] at h
      obtain ⟨ρ', n', v, hk, g, ok⟩ := i.exp h
      dsimp only at hk
      cases ha : C.aligned m v with
      | false =>
        rw [ha] at hk
        have g' : Grows ρ1 ρ' st1.next st1.next := ⟨Nat.le_refl _, g.2⟩
        obtain ⟨ne, r, st', hk, i', g''⟩ := guard_sound (i.grow g') hk
        refine ⟨s, ?_, .after g1 ⟨rfl, rfl, r, st', _, hk, i', g'.trans g''⟩⟩
        simp only [Micro.exec]
        rw [beq_eq_false_iff_ne.mpr ne]
        rfl
      | true =>
        rw [ha] at hk
        refine ⟨s, ?_, .after g1 ⟨rfl, rfl, ρ', _, _, hk, i.grow g, g⟩⟩
        have z := aligned_sound hm ha (i.grow g).fixed.align ok
        simp only [Micro.exec, Exp.eval, Bi.run, Bi.res, Bi.eval, pick]
        rw [z]
        rfl
    · exact plain h

theorem micros_sound {ms : List Micro} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (micros C ms st k).wpH X Q K ρ) :
    ∃ s', execAll E ms s = some s' ∧ Goes C E X Q k st ρ s s' := by
  induction ms generalizing st ρ s K with
  | nil => exact ⟨s, rfl, rfl, rfl, ρ, st, K, h, i, Grows.refl⟩
  | cons m ms ih =>
    obtain ⟨s1, e1, p1, t1, ρ1, st1, K1, h1, i1, g1⟩ := micro_sound i h
    obtain ⟨s2, e2, p2, t2, ρ2, st2, K2, h2, i2, g2⟩ := ih i1 h1
    refine ⟨s2, ?_, p2.trans p1, t2.trans t1, ρ2, st2, K2, h2, i2, g1.trans g2⟩
    simp only [execAll, e1, e2]

/-- The relation does not depend on the program counter and the number of steps. -/
theorem Inv.move (i : Inv C E X K st ρ s) (pc : W64) (n : Nat) :
    Inv C E X K st ρ { s with pc := pc, tick := n } :=
  { i with heap := i.heap.congr rfl rfl rfl fun _ _ => rfl }

/-! Ends -/

/-- The machine is at the end `e` of a program, with the heap `K`. -/
structure Ends (C : Cfg) (E : Env) (X : HCtx) (K : Heap) (e : Exit) (ρ : Defs) (t : State) :
    Prop where
  fixed : Fixed C E X ρ
  pc : t.pc = e.pc.eval X.base ρ
  regs : ∀ r v, (r, v) ∈ e.regs → ∃ n, v.Ok X.base ρ n (t.reg r)
  mem : ∃ n, Holds X ρ n e.mem t.mem
  same : ∀ a, X.rd a = true → X.wr a = false → t.mem a = X.mem a
  heap : K.In X.rest t
  ctl : t.ctl = X.ctl

/-- An execution that started with the `n` definitions `ρ` is over. -/
def Over (C : Cfg) (E : Env) (X : HCtx) (Q : Post) (Ab : State → Prop) (ρ : Defs)
    (n : Nat) (t : State) : Prop :=
  Ab t ∨ ∃ K e ρ' m, Q K e ρ' ∧ Grows ρ ρ' n m ∧ Ends C E X K e ρ' t

theorem Over.before {Ab : State → Prop} (h : Over C E X Q Ab ρ' n' s) (g : Grows ρ ρ' n n') :
    Over C E X Q Ab ρ n s :=
  h.imp id fun ⟨K, e, r, m, q, g', h⟩ => ⟨K, e, r, m, q, g.trans g', h⟩

theorem collect_mem : ∀ {rs : List Nat} {l : List (Nat × SV)}, collect st rs = some l →
    ∀ r v, (r, v) ∈ l → st.regs.get r = some v
  | [], l, h, r, v, m => by cases h; cases m
  | q::rs, l, h, r, v, m => by
    unfold collect at h
    split at h
    · rename_i w l' ew el
      cases h
      cases m with
      | head => exact ew
      | tail _ m => exact collect_mem el r v m
    · cases h

theorem finish_sound {Ab : State → Prop} {pc : Val} {rs : List Nat} (i : Inv C E X K st ρ s)
    (h : (finish st pc rs).wpH X Q K ρ) (e : s.pc = pc.eval X.base ρ) (b : pc.below st.next) :
    Over C E X Q Ab ρ st.next s := by
  obtain ⟨ρ1, st1, h, i, g⟩ := settleRegs_sound i h
  refine Over.before ?_ g
  rw [← Val.eval_grow X.base b g] at e
  dsimp only at h
  split at h
  · rename_i l hl
    exact .inr ⟨K, _, ρ1, st1.next, h, .refl, {
      fixed := i.fixed
      pc := e
      regs := fun r v m => ⟨_, i.regs r v (collect_mem hl r v m)⟩
      mem := ⟨_, i.mem⟩
      same := i.same
      heap := i.heap
      ctl := i.ctl }⟩
  · exact h.elim

/-! Calls -/

/-- The function at an address keeps its contract, with or without a heap. -/
def Keeps (A : Abi) (P : List Chunk) (E : Env) (Ab : State → Prop) (S : Specs) (start : W64)
    (c : Call) : Prop :=
  match c.heap with
  | true => Transforms A P E Ab start c (S.hpre c.id) (S.hpost c.id)
  | false => ∃ off, start = E.base + BitVec.ofNat 64 off ∧
      Implements A P E Ab off c (S.pre c.id) (S.fn c.id)

/-- What a program may assume about its environment: the chunks `P` are in memory, and the
functions that it calls keep their contracts. The address of an import is in its slot. -/
structure Links (C : Cfg) (E : Env) (X : HCtx) (P : List Chunk) (Ab : State → Prop) : Prop where
  loaded : ∀ c ∈ P, c.Loaded E X.rd X.wr X.mem
  calls : ∀ off c, C.calls off = some c →
    Keeps C.abi P E Ab X.specs (E.base + BitVec.ofNat 64 off) c
  imports : ∀ p ∈ C.imports, Keeps C.abi P E Ab X.specs
    (BitVec.ofNat 64 (X.mem.read (E.base + BitVec.ofNat 64 p.2.1).toNat 8)) p.2.2

theorem arguments_sound {k : List Val → St → Prog} :
    ∀ {rs : List (Nat × Tag)} {l : List Val} {st : St} {ρ : Defs}, Inv C E X K st ρ s →
      (arguments rs l st k).wpH X Q K ρ →
      ∃ ρ' st', ∃ vs : List Val, (k (l.reverse ++ vs) st').wpH X Q K ρ' ∧ Inv C E X K st' ρ' s ∧
        Grows ρ ρ' st.next st'.next ∧ Args s rs (vs.map (·.eval X.base ρ')) ∧
        ∀ v ∈ vs, v.below st'.next
  | [], l, st, ρ, i, h =>
    ⟨ρ, st, [], by simpa [arguments] using h, i, .refl, trivial, fun _ m => nomatch m⟩
  | (r, t)::rs, l, st, ρ, i, h => by
    unfold arguments at h
    obtain ⟨ρ1, st1, h, i, g1⟩ := settleReg_sound i h
    dsimp only at h
    split at h
    · rename_i v e
      obtain ⟨ρ2, m, w, h, g2, ok, same⟩ := take_sound (i.regs r v e) h
      obtain ⟨ρ3, st3, vs, h, i, g3, args, bl⟩ := arguments_sound (i.grow g2) h
      refine ⟨ρ3, st3, w.val :: vs, by simpa using h, i, (g1.trans g2).trans g3, ⟨?_, args⟩,
        fun u m => ?_⟩
      · show t.Same (s.reg r) (w.val.eval X.base ρ3)
        rw [Val.eval_grow X.base ok.below g3]
        exact same
      · cases m with
        | head => exact ok.below.grow g3.1
        | tail _ m => exact bl u m
    · exact h.elim

theorem evals_grow {l : List Val} (B : W64) (b : ∀ v ∈ l, v.below n) (g : Grows ρ ρ' n n') :
    l.map (·.eval B ρ') = l.map (·.eval B ρ) :=
  List.map_congr_left fun v m => Val.eval_grow B (b v m) g

theorem results_sound {k : St → Prog} {g : Nat} {args : List Val} {vals : List W64} :
    ∀ {rs : List (Nat × Tag × Nat)} {j : Nat} {st : St} {ρ : Defs}, Inv C E X K st ρ s →
      (∀ v ∈ args, v.below st.next) → args.map (·.eval X.base ρ) = vals →
      Results s (X.fn g · vals) j rs → (results g args j rs st k).wpH X Q K ρ →
      ∃ ρ' st', (k st').wpH X Q K ρ' ∧ Inv C E X K st' ρ' s ∧ Grows ρ ρ' st.next st'.next
  | [], _, st, ρ, i, _, _, _, h => ⟨ρ, st, h, i, Grows.refl⟩
  | (r, t, b)::rs, j, st, ρ, i, bl, e, ⟨same, lt, more⟩, h => by
    unfold results at h
    have ev : (Node.app g j args).eval X ρ = X.fn g j vals := by simp only [Node.eval, e]
    obtain ⟨ρ1, m, v, h, g1, ok⟩ := Gives.fresh (x := s.reg r) h (ev ▸ same) (ev ▸ lt)
    have i1 := (i.grow g1).put (d := r) (v := some v) fun w e => by cases e; exact ok
    rw [State.put_self] at i1
    obtain ⟨ρ2, st2, h, i2, g2⟩ := results_sound i1 (fun v m => (bl v m).grow g1.1)
      ((evals_grow X.base bl g1).trans e) more h
    exact ⟨ρ2, st2, h, i2, g1.trans g2⟩

theorem keepOnly_get {d : Nat} {old : Map SV} : ∀ {l : List Nat} {r : Nat} {v : SV},
    (keepOnly d old l).get r = some v → r ∈ l ∧ old.get r = some v
  | [], r, v, h => by simp only [keepOnly, Map.get_empty] at h; cases h
  | q::l, r, v, h => by
    unfold keepOnly at h
    rcases Map.get_of_put h with ⟨e, h⟩ | ⟨_, h⟩
    · exact ⟨e ▸ List.mem_cons_self, e ▸ h⟩
    · exact (keepOnly_get h).imp (List.mem_cons_of_mem _) id

/-- The second half of `call`: the callee returns to `r` with the stack pointer `sp'`. -/
def back (C : Cfg) (c : Call) (k : Nat → St → Prog) (sp : Val) (r : SV) (sp' : Val) (st : St) :
    Prog :=
  match r.tag, r.val with
  | .word, .image off =>
    let low := sp.shift (2^64 - c.frame % 2^64)
    cond (C.enters sp && (Nat.beq c.frame 0 || C.inFrame low c.frame) && C.lands off)
      (arguments c.args [] st fun args st =>
        let st' := { st with
          regs := (keepOnly C.depth st.regs c.keep).put C.sp (some ⟨.word, 64, sp'⟩)
          mem := cond (Nat.beq c.frame 0) st.mem (⟨low, c.frame, none⟩ :: st.mem) }
        cond c.heap
          (.heap c.id args st.next c.res.length (cond c.back
            (k off (arrived st.next c.res { st' with next := st.next + c.res.length })) .quit))
          (.need (.pre c.id args) (cond c.back (results c.id args 0 c.res st' (k off)) .quit)))
      (.fail 0)
  | _, _ => .fail 0

theorem call_eq (C : Cfg) (c : Call) (st : St) (k : Nat → St → Prog) : call C c st k =
    match st.regs.get C.sp with
    | none => .fail 0
    | some sp => match sp.tag with
      | .word => match C.link with
        | some l => match st.regs.get l with
          | some r => back C c k sp.val r sp.val st
          | none => .fail 0
        | none => load C 8 sp st fun r st => back C c k sp.val r (sp.val.shift 8) st
      | _ => .fail 0 := rfl

/-- After a call the machine is at a known offset, in a state that the executor describes. -/
def Back (C : Cfg) (E : Env) (X : HCtx) (Q : Post) (Ab : State → Prop)
    (k : Nat → St → Prog) (ρ : Defs) (n : Nat) (t : State) : Prop :=
  Ab t ∨ ∃ off st' ρ' K, t.pc = E.base + BitVec.ofNat 64 off ∧ (k off st').wpH X Q K ρ' ∧
    Inv C E X K st' ρ' t ∧ Grows ρ ρ' n st'.next

/-- The results of a function that changes the heap. -/
theorem arrived_sound {vs : List W64} : ∀ {rs : List (Nat × Tag × Nat)} {j : Nat} {st : St},
    Inv C E X K st ρ s → Results s (vs.getD · 0#64) j rs →
      (∀ k, j ≤ k → k < j + rs.length → ρ (n+k) = vs.getD k 0#64 ∧ n + k < st.next) →
      Inv C E X K (arrived (n+j) rs st) ρ s ∧ (arrived (n+j) rs st).next = st.next
  | [], _, _, i, _, _ => ⟨i, rfl⟩
  | (r, t, b)::rs, j, st, i, ⟨same, lt, more⟩, h => by
    rw [List.length_cons] at h
    have ⟨e, l⟩ := h j (Nat.le_refl j) (by omega)
    have i1 := i.put (d := r) (x := s.reg r) (v := some ⟨t, b, .node (n+j)⟩) fun w e' => by
      cases e'
      exact ⟨show t.Same (s.reg r) (ρ (n+j)) from e ▸ same,
        show (ρ (n+j)).toNat < 2^b from e ▸ lt, l⟩
    rw [State.put_self] at i1
    exact arrived_sound (j := j+1) (st := st.put r _) i1 more fun k a b => h k (by omega) (by omega)

/-- The contract of a callee, for the heap `K` of its caller. For a function without a heap this is
the heap after it too. -/
theorem Keeps.run {P : List Chunk} {Ab : State → Prop} {c : Call} {args : List W64}
    (h : Keeps C.abi P E Ab X.specs s.pc c) (ready : Ready C.abi P E c.frame (X.rest.of s))
    (ha : Args s c.args args) (i : K.In X.rest s)
    (pre : cond c.heap (X.hpre c.id args K) (X.pre c.id args)) :
    Reach C.dec E (fun t => Ab t ∨ ∃ vs K', Returned C.abi c (X.rest.of s) (X.rest.of t) ∧
      K'.In X.rest t ∧ vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
      match c.heap with
      | true => X.hpost c.id args K vs K'
      | false => vs = outcomes c (X.fn c.id) args ∧ K' = K) s := by
  unfold Keeps at h
  cases z : c.heap with
  | true => rw [z] at h pre; exact h s args _ K rfl ready ha i pre
  | false =>
    rw [z] at h pre
    obtain ⟨off, e, h⟩ := h
    exact h.transforms s args _ K e ready ha i pre

/-- The return address of a callee is one that the processor can go to. -/
theorem lands_sound {ρ : Defs} {off : Nat} (h : C.lands off = true) (f : Fixed C E X ρ) :
    C.abi.goes (E.base + BitVec.ofNat 64 off) := by
  unfold Cfg.lands at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : (E.base + BitVec.ofNat 64 off).toNat = (E.base.toNat + off) % 2^64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  constructor
  · show (E.base + BitVec.ofNat 64 off).toNat % C.step = 0
    have b := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero f.place))
    rw [e, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h3), Nat.add_mod, b, h1, Nat.zero_add,
      Nat.zero_mod]
  · intro t ht
    have ht : C.top = some t := ht
    rw [ht] at h4
    have := Nat.le_of_ble_eq_true h4
    have := f.code.size
    have := f.top t ht
    have := Nat.mod_le (E.base.toNat + off) (2^64)
    omega

theorem back_sound {P : List Chunk} {Ab : State → Prop} {c : Call}
    {k : Nat → St → Prog} {sp sp' : Val} {r : SV} (L : Links C E X P Ab)
    (hc : Keeps C.abi P E Ab X.specs s.pc c) (i : Inv C E X K st ρ s)
    (esp : s.reg C.sp = sp.eval X.base ρ) (bsp : sp'.below st.next) (blow : sp.below st.next)
    (esp' : C.abi.popped s = sp'.eval X.base ρ) (ok : r.Ok X.base ρ st.next (C.abi.back s))
    (al : C.link = none → C.enters sp = true → allowed X.rd (s.reg C.sp).toNat 8 = true)
    (h : (back C c k sp r sp' st).wpH X Q K ρ) :
    Reach C.dec E (Back C E X Q Ab k ρ st.next) s := by
  unfold back at h
  split at h
  case h_2 => exact h.elim
  rename_i to ht hv
  have eback : C.abi.back s = E.base + BitVec.ofNat 64 to := by
    rw [ok.word ht, hv, ← i.fixed.base]; rfl
  dsimp only at h
  cases hg : C.enters sp && (Nat.beq c.frame 0 ||
      C.inFrame (sp.shift (2^64 - c.frame % 2^64)) c.frame) && C.lands to with
  | false => rw [hg] at h; exact h.elim
  | true =>
  rw [hg, Bool.cond_true] at h
  obtain ⟨ρ1, st1, vs, h, i, g1, args, bl⟩ := arguments_sound i h
  rw [← Val.eval_grow X.base blow g1] at esp
  rw [← Val.eval_grow X.base bsp g1] at esp'
  have bsp := bsp.grow g1.1
  have blow := blow.grow g1.1
  simp only [List.reverse_nil, List.nil_append] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at hg
  obtain ⟨⟨ent, fr⟩, land⟩ := hg
  -- the frame of the callee
  have low : (sp.shift (2^64 - c.frame % 2^64)).eval X.base ρ1 =
      s.reg C.sp + BitVec.ofNat 64 (2^64 - c.frame % 2^64) := by rw [Val.shift_eval, ← esp]
  have lt := (s.reg C.sp).isLt
  have lt' := (ρ1 C.sp).isLt
  have frame : c.frame = 0 ∨ (c.frame ≤ (s.reg C.sp).toNat ∧
      (ρ1 C.sp).toNat - C.frame ≤ (s.reg C.sp).toNat - c.frame ∧
      (s.reg C.sp).toNat ≤ (ρ1 C.sp).toNat ∧
      ((sp.shift (2^64 - c.frame % 2^64)).eval X.base ρ1).toNat =
        (s.reg C.sp).toNat - c.frame) := by
    rw [Bool.or_eq_true] at fr
    rcases fr with z | f
    · exact .inl (Nat.eq_of_beq_eq_true z)
    · have ⟨a, b, _, _⟩ := inFrame_sound f i.fixed.stack
      rw [low, BitVec.toNat_add, BitVec.toNat_ofNat] at a b ⊢
      omega
  have inside : ∀ a, (s.reg C.sp).toNat - c.frame ≤ a → a < (s.reg C.sp).toNat →
      X.wr a = true := fun a l u => i.fixed.stack.wr a (by omega) (by omega)
  have ready : Ready C.abi P E c.frame (X.rest.of s) := {
    program := fun c m => (L.loaded c m).later i.same
    place := i.fixed.place
    top := i.fixed.top
    env := i.fixed.env
    mode := i.ctl ▸ i.fixed.mode
    align := by
      unfold Cfg.enters at ent
      split at ent
      · rename_i j o hp
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at ent
        have a := i.fixed.align
        have e := Val.eval_place X.base ρ1 hp
        show (s.reg C.sp).toNat % C.unit = C.mod
        rw [esp, e, ent.1.1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ent.2), Nat.add_mod, ent.1.2, Nat.add_zero,
          Nat.mod_mod, a]
      · cases ent
    room := by show c.frame ≤ (s.reg C.sp).toNat; omega
    stack := inside
    sub := i.fixed.sub
    back := fun e => al e ent
    goes := by
      show C.abi.goes (C.abi.back s)
      rw [eback]; exact lands_sound land i.fixed }
  -- the state after the return
  have landed : ∀ {t : State} {K' : Heap}, Returned C.abi c (X.rest.of s) (X.rest.of t) →
      K'.In X.rest t → Inv C E X K' { st1 with
        regs := (keepOnly C.depth st1.regs c.keep).put C.sp (some ⟨.word, 64, sp'⟩)
        mem := cond (Nat.beq c.frame 0) st1.mem
          (⟨sp.shift (2^64 - c.frame % 2^64), c.frame, none⟩ :: st1.mem) } ρ1 t := by
    intro t K' ret hK
    have same : ∀ a, X.rd a = true → (a < (s.reg C.sp).toNat - c.frame ∨
        (s.reg C.sp).toNat ≤ a) → t.mem a = s.mem a := ret.mem
    exact {
      fixed := i.fixed
      regs := fun r v e => by
        rcases Map.get_of_put e with ⟨h, e⟩ | ⟨_, e⟩
        · cases e
          subst h
          exact SV.Ok.full (Eq.trans ret.sp esp') bsp
        · have ⟨m, e⟩ := keepOnly_get e
          rw [show t.reg r = s.reg r from ret.keep r m]
          exact i.regs r v e
      mem := by
        cases z : Nat.beq c.frame 0 with
        | true =>
          have z := Nat.eq_of_beq_eq_true z
          exact i.mem.congr fun a r => same a r (by omega)
        | false =>
          have z : c.frame ≠ 0 := Nat.ne_of_beq_eq_false z
          refine junk_sound i.mem (Val.shift_below blow _) (by omega) fun a r o => ?_
          exact same a r (by omega)
      same := fun a r w => by
        refine (same a r ?_).trans (i.same a r w)
        by_cases l : (s.reg C.sp).toNat - c.frame ≤ a
        · by_cases u : a < (s.reg C.sp).toNat
          · rw [inside a l u] at w; cases w
          · omega
        · omega
      heap := hK
      ctl := Eq.trans ret.ctl i.ctl
      next := i.next }
  cases hh : c.heap with
  | true =>
    rw [hh, Bool.cond_true] at h
    obtain ⟨pre, h⟩ := h
    refine (hc.run ready args i.heap (by rw [hh]; exact pre)).mono fun t ht => ?_
    rcases ht with ab | ⟨us, K', ret, hK, len, res, post⟩
    · exact .inl ab
    rw [hh] at post
    rw [ret.back] at h
    have g := Grows.loop ρ1 st1.next us
    rw [len] at g
    have j := arrived_sound (n := st1.next) (vs := us) (j := 0) ((landed ret hK).grow g) res
      fun k _ lt => ⟨Defs.loop_at (by omega), show _ < st1.next + _ by omega⟩
    exact .inr ⟨to, _, _, K', Eq.trans ret.pc eback, h us K' len post, j.1,
      g1.trans ⟨Nat.le_trans g.1 (Nat.le_of_eq j.2.symm), g.2⟩⟩
  | false =>
    rw [hh, Bool.cond_false] at h
    obtain ⟨pre, h⟩ := h
    refine (hc.run ready args i.heap (by rw [hh]; exact pre)).mono fun t ht => ?_
    rcases ht with ab | ⟨us, K', ret, hK, len, res, post⟩
    · exact .inl ab
    rw [hh] at post
    obtain ⟨rfl, rfl⟩ := post
    rw [ret.back, Bool.cond_true] at h
    obtain ⟨ρ', st', h, i2, g⟩ := results_sound (landed ret hK) bl rfl
      (res.congr fun j _ lt => outcomes_getD (by omega)) h
    exact .inr ⟨to, st', ρ', _, Eq.trans ret.pc eback, h, i2, g1.trans g⟩

theorem Cfg.enters_place {sp : Val} (h : C.enters sp = true) : ∃ o, sp.place = some (C.sp, o) := by
  unfold Cfg.enters at h
  split at h
  · rename_i j o hp
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨o, h.1.1 ▸ hp⟩
  · cases h

theorem call_sound {P : List Chunk} {Ab : State → Prop} {c : Call}
    {k : Nat → St → Prog} (L : Links C E X P Ab) (hc : Keeps C.abi P E Ab X.specs s.pc c)
    (i : Inv C E X K st ρ s) (h : (call C c st k).wpH X Q K ρ) :
    Reach C.dec E (Back C E X Q Ab k ρ st.next) s := by
  rw [call_eq] at h
  split at h
  · exact h.elim
  rename_i sp hsp
  have ok := i.regs _ _ hsp
  split at h
  case h_2 => exact h.elim
  rename_i ht
  have esp := ok.word ht
  split at h
  · rename_i l hl
    split at h
    · rename_i r hr
      refine back_sound L hc i esp ok.below ok.below ?_ ?_ ?_ h
      · simp only [Abi.popped, Cfg.abi, hl]; exact esp
      · simp only [Abi.back, Cfg.abi, hl]; exact i.regs l r hr
      · rw [hl]; exact fun h => nomatch h
    · exact h.elim
  · rename_i hl
    have rest := fun o => load_rest (o := o) i ok h
    obtain ⟨_, ρ1, m, r, h, g, okr⟩ := load_sound i ok h
    have i1 := i.grow g
    have ok1 := ok.grow g
    refine (back_sound L hc i1 (ok1.word ht) (Val.shift_below ok1.below 8) ok1.below ?_ ?_
      (fun _ e => (Cfg.enters_place e).elim rest) h).mono fun t => ?_
    · simp only [Abi.popped, Cfg.abi, hl]
      rw [Val.shift_eval, ← ok1.word ht]
    · simp only [Abi.back, Cfg.abi, hl]; exact okr
    · exact Or.imp id fun ⟨o, st', r, K', e, h, i, g'⟩ => ⟨o, st', r, K', e, h, i, g.trans g'⟩

/-! Runs -/

/-- The word in the register is one of those that the program goes on with. -/
theorem loosenReg_sound {r : Nat} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (loosenReg r st k).wpH X Q K ρ) : Stays C E X Q K k st ρ s := by
  unfold loosenReg at h
  split at h
  · exact ⟨ρ, st, h, i, .refl⟩
  rename_i v e
  split at h
  · exact ⟨ρ, st, h, i, .refl⟩
  · exact renew_sound (f := some (v.tag, v.val)) i (i.regs r v e).same h

theorem loosenRegs_sound {k : St → Prog} : ∀ {rs : List Nat} {st : St} {ρ : Defs},
    Inv C E X K st ρ s → (loosenRegs rs st k).wpH X Q K ρ → Stays C E X Q K k st ρ s
  | [], st, ρ, i, h => ⟨ρ, st, h, i, .refl⟩
  | _::_, _, _, i, h => by
    obtain ⟨_, _, h, i, g1⟩ := loosenReg_sound i h
    obtain ⟨ρ2, st2, h, i, g2⟩ := loosenRegs_sound i h
    exact ⟨ρ2, st2, h, i, g1.trans g2⟩

theorem loosen_sound {off : Nat} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (loosen C off st k).wpH X Q K ρ) : Stays C E X Q K k st ρ s :=
  loosenRegs_sound i h

/-- A number that is no NaN is the word in the register. -/
theorem words_sound {rs : List Nat} {k : St → Prog} (i : Inv C E X K st ρ s)
    (h : (words rs st k).wpH X Q K ρ) : Stays C E X Q K k st ρ s := by
  induction rs generalizing st with
  | nil => exact ⟨ρ, st, h, i, .refl⟩
  | cons r rs ih =>
    unfold words at h
    split at h
    · rename_i v e
      cases z : decide (v.tag = .d) with
      | false => rw [z] at h; exact ih i h
      | true =>
        rw [z] at h
        have ok := i.regs r v e
        have same := ok.same
        rw [of_decide_eq_true z] at same
        have j := i.put (d := r) (v := some { v with tag := .word }) fun w e => by
          cases e
          exact ok.retag (t := .word) <|
            same.resolve_right fun n => Bool.false_ne_true (h.1.symm.trans n.2)
        rw [State.put_self] at j
        obtain ⟨ρ', st', h, i, g⟩ := ih j h.2
        exact ⟨ρ', st', h, i, g⟩
    · exact ih i h

theorem fork_sound {off : Nat} {c : Exp} {yes no : St → Prog} (i : Inv C E X K st ρ s)
    (h : (fork off c st yes no).wpH X Q K ρ) :
    c.eval E s ≠ 0#64 ∧ Stays C E X Q K yes st ρ s ∨
      c.eval E s = 0#64 ∧ Stays C E X Q K no st ρ s := by
  obtain ⟨ρ1, st1, h, i, g1⟩ := settle_sound i h
  obtain ⟨ρ2, m, ⟨t, b, v⟩, h, g2, ok⟩ := i.exp h
  have i := i.grow g2
  have g := g1.trans g2
  cases t
  case word =>
    have e := ok.word rfl
    have other (h : (Prog.test v (yes { st1 with next := m }) (no { st1 with next := m })).wpH X Q K
      ρ2) :
        c.eval E s ≠ 0#64 ∧ Stays C E X Q K yes st ρ s ∨
          c.eval E s = 0#64 ∧ Stays C E X Q K no st ρ s := by
      simp only [Prog.wpH] at h
      cases z : v.eval X.base ρ2 == 0#64 with
      | true => rw [z] at h; exact .inr ⟨e.trans (by simpa using z), ρ2, _, h, i, g⟩
      | false => rw [z] at h; exact .inl ⟨e ▸ by simpa using z, ρ2, _, h, i, g⟩
    cases v
    case const w =>
      dsimp only at h
      cases z : Nat.beq (w % 2^64) 0 with
      | true => rw [z] at h; exact .inr ⟨e.trans (ofNat_zero z), ρ2, _, h, i, g⟩
      | false => rw [z] at h; exact .inl ⟨e ▸ ofNat_ne z, ρ2, _, h, i, g⟩
    all_goals exact other h
  all_goals exact h.elim

theorem Exp.choice_eq {a c : Exp} {t e : Nat} (h : Exp.choice a = some (c, t, e)) :
    a = .tr .sel c (.image t) (.image e) := by
  unfold Exp.choice at h
  split at h
  · cases h; rfl
  · cases h

/-- What `run` does after a call that returns to the offset `off`, and what it does at the offset
`off` before the instruction there. -/
def after (C : Cfg) (n off : Nat) (st : St) : Prog :=
  match C.cut off with
  | some rs => finish st (.image off) rs
  | none => run C n off st
def go (C : Cfg) (n off : Nat) (st : St) : Prog :=
  match C.cut off with
  | some rs => finish st (.image off) rs
  | none => match C.calls off with
    | some c => call C c st (after C n)
    | none => run C n off st

theorem run_succ (C : Cfg) (n off : Nat) (st : St) : run C (n+1) off st =
    loosen C off st fun st => match C.insn off with
    | none => .fail off
    | some i => micros C i.body st fun st => match i.flow with
      | .next => go C n (off + i.size) st
      | .jump t => go C n t st
      | .branch c t => fork off c st (go C n t) (go C n (off + i.size))
      | .goto a => match Exp.choice a with
        | some (c, t, e) => fork off c st (go C n t) (go C n e)
        | none => settle a st fun st => exp a st fun v st => match v.tag, v.val with
          | .word, .image t => go C n t st
          | .word, .node i => match C.import? i with
            | some p => call C p.2.2 st (after C n)
            | none => words C.whole st fun st => finish st (.node i) C.obs
          | .word, x => finish st x C.obs
          | _, _ => .fail off := rfl

theorem run_sound {P : List Chunk} {Ab : State → Prop} (L : Links C E X P Ab) :
    ∀ {fuel off : Nat} {st : St} {ρ : Defs} {s : State} {K : Heap}, Inv C E X K st ρ s →
      s.pc = E.base + BitVec.ofNat 64 off → (run C fuel off st).wpH X Q K ρ →
      Reach C.dec E (Over C E X Q Ab ρ st.next) s
  | 0, _, _, _, _, _, _, _, h => h.elim
  | n+1, off, st, ρ, s, K, i, pc, h => by
    have img : ∀ {off : Nat} {ρ : Defs}, E.base + BitVec.ofNat 64 off =
        (Val.image off).eval X.base ρ := by rw [i.fixed.base]; exact rfl
    have called : ∀ {c : Call} {st : St} {ρ : Defs} {s : State} {K : Heap},
        Keeps C.abi P E Ab X.specs s.pc c → Inv C E X K st ρ s →
    (call C c st (after C n)).wpH X Q K ρ →
        Reach C.dec E (Over C E X Q Ab ρ st.next) s := by
      intro c st ρ s K hc i h
      refine (call_sound L hc i h).trans fun t ht => ?_
      rcases ht with ab | ⟨off, st', ρ', K', pc, h, i, g⟩
      · exact .done (.inl ab)
      · unfold after at h
        split at h
        · exact .done ((finish_sound i h (pc.trans img) trivial).before g)
        · exact (run_sound L i pc h).mono fun t o => o.before g
    have go : ∀ {off : Nat} {st : St} {ρ : Defs} {s : State} {K : Heap}, Inv C E X K st ρ s →
        s.pc = E.base + BitVec.ofNat 64 off → (go C n off st).wpH X Q K ρ →
        Reach C.dec E (Over C E X Q Ab ρ st.next) s := by
      intro off st ρ s K i pc h
      unfold Sym.go at h
      split at h
      · exact .done (finish_sound i h (pc.trans img) trivial)
      · split at h
        · rename_i c hc
          exact called (pc ▸ L.calls _ c hc) i h
        · exact run_sound L i pc h
    rw [run_succ] at h
    obtain ⟨ρ0, st0, h, i, g0⟩ := loosen_sound i h
    refine Reach.mono ?_ fun t o => Over.before o g0
    split at h
    · exact h.elim
    rename_i ins hi
    have hf := insn_sound i hi pc
    obtain ⟨s1, e1, p1, t1, ρ1, st1, K1, h, i1, g1⟩ := micros_sound i h
    have ex : ins.exec E s = some { s1 with
        pc := ins.flow.target E s1 ins.size, tick := s1.tick + 1 } := by
      simp only [Insn.exec, e1]
    refine .step (i.ctl ▸ i.fixed.mode) hf ex (Reach.mono ?_ fun t o => Over.before o g1)
    have next : s1.pc + BitVec.ofNat 64 ins.size = E.base + BitVec.ofNat 64 (off + ins.size) := by
      rw [p1, pc, BitVec.add_assoc, BitVec.ofNat_add]
    dsimp only at h
    cases hfl : ins.flow with
    | next => rw [hfl] at h; exact go (i1.move _ _) next h
    | jump t => rw [hfl] at h; exact go (i1.move _ _) rfl h
    | branch c t =>
      rw [hfl] at h
      rcases fork_sound i1 h with ⟨z, ρ2, st2, h, i2, g2⟩ | ⟨z, ρ2, st2, h, i2, g2⟩
      · refine Reach.mono (go (i2.move _ _) ?_ h) fun t o => Over.before o g2
        show cond (c.eval E s1 == 0#64) _ _ = _
        rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false]
      · refine Reach.mono (go (i2.move _ _) ?_ h) fun t o => Over.before o g2
        show cond (c.eval E s1 == 0#64) _ _ = _
        rw [z, ← next]
        rfl
    | goto a =>
      rw [hfl] at h
      dsimp only at h
      split at h
      · rename_i c t e ch
        cases Exp.choice_eq ch
        rcases fork_sound i1 h with ⟨z, ρ2, st2, h, i2, g2⟩ | ⟨z, ρ2, st2, h, i2, g2⟩
        · refine Reach.mono (go (i2.move _ _) ?_ h) fun t o => Over.before o g2
          show cond (c.eval E s1 == 0#64) _ _ = _
          rw [beq_eq_false_iff_ne.mpr z]
          rfl
        · refine Reach.mono (go (i2.move _ _) ?_ h) fun t o => Over.before o g2
          show cond (c.eval E s1 == 0#64) _ _ = _
          rw [z]
          rfl
      obtain ⟨ρ1', st1', h, i1, g1'⟩ := settle_sound i1 h
      refine Reach.mono ?_ fun t o => Over.before o g1'
      obtain ⟨ρ2, m, ⟨tg, b, v⟩, h, g2, ok⟩ := i1.exp h
      have i2 := i1.grow g2
      refine Reach.mono ?_ fun t o => Over.before o g2
      cases tg
      case word =>
        have ev := ok.word rfl
        cases v
        case image t => exact go (i2.move _ _) (ev.trans img.symm) h
        case node j =>
          dsimp only at h
          split at h
          · rename_i p hp
            have m := List.mem_of_find?_eq_some hp
            have e : p.1 = j := Nat.eq_of_beq_eq_true
              (List.find?_some (p := fun q : Nat × Nat × Call => Nat.beq q.1 j) hp)
            have sl := (i2.fixed.slots p m).val
            have k := L.imports p m
            rw [← sl, e] at k
            have k : Keeps C.abi P E Ab X.specs (a.eval E s1) p.2.2 := by
              rw [show a.eval E s1 = ρ2 j from ev]; exact k
            exact called k (i2.move _ _) h
          · obtain ⟨ρ3, st3, h, i3, g3⟩ := words_sound i2 h
            have ev := ev.trans (Val.eval_grow X.base ok.below g3).symm
            exact .done ((finish_sound (i3.move _ _) h ev (ok.below.grow g3.1)).before g3)
        all_goals exact .done (finish_sound (i2.move _ _) h ev ok.below)
      all_goals exact h.elim

end AsIf.Machine.Sym
