import AsIf.Machine.Sound.ValueOps

/-!
The value part of the executor is sound: an operand that may be used has the relation that the
operation needs, a simplified result is the result, and a new definition is related to the result of
the machine. `exp_sound` puts these together for the expressions of a decoder.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

variable {X : HCtx} {Q : Post} {K K' : Heap} {E : Env} {st : St} {s : State} {ρ : Defs} {n : Nat}
  {B : W64} {x y z : W64} {a b c : SV} {k : Next}

/-! Constants and offsets -/

theorem ofNat_mod (n : Nat) : BitVec.ofNat 64 (n % 2^64) = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod])

theorem ofNat_zero (h : Nat.beq (n % 2^64) 0 = true) : BitVec.ofNat 64 n = 0#64 := by
  rw [← ofNat_mod, Nat.eq_of_beq_eq_true h]

/-- Adding the complement of a number subtracts it. -/
theorem ofNat_neg (n : Nat) : BitVec.ofNat 64 (2^64 - n % 2^64) = -BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_neg, BitVec.toNat_ofNat])

theorem Val.shift_eval (B : W64) (ρ : Defs) (v : Val) (c : Nat) :
    (v.shift c).eval B ρ = v.eval B ρ + BitVec.ofNat 64 c := by
  cases v with
  | const m => simp only [Val.shift, Val.eval, ofNat_mod, BitVec.ofNat_add]
  | image o => simp only [Val.shift, Val.eval, ofNat_mod, BitVec.ofNat_add, BitVec.add_assoc]
  | node i =>
    unfold Val.shift
    cases e : Nat.beq (c % 2^64) 0
    · simp only [Bool.cond_false, Val.eval, ofNat_mod]
    · simp only [Bool.cond_true, Val.eval, ofNat_zero e, BitVec.add_zero]
  | plus i o =>
    simp only [Val.shift]
    cases e : Nat.beq ((o+c) % 2^64) 0
    · simp only [Bool.cond_false, Val.eval, ofNat_mod, BitVec.ofNat_add, BitVec.add_assoc]
    · simp only [Bool.cond_true, Val.eval, BitVec.add_assoc]
      rw [← BitVec.ofNat_add, ofNat_zero e, BitVec.add_zero]
  | mix i o =>
    simp only [Val.shift, Val.eval, ofNat_mod, BitVec.ofNat_add]
    ac_rfl

theorem Val.shift_below {v : Val} (h : v.below n) (c : Nat) : (v.shift c).below n := by
  cases v with
  | const m => trivial
  | image o => trivial
  | node i => unfold Val.shift; cases Nat.beq (c % 2^64) 0 <;> exact h
  | plus i o => simp only [Val.shift]; cases Nat.beq ((o+c) % 2^64) 0 <;> exact h
  | mix i o => exact h

theorem Val.sum_sound {u v w : Val} (h : u.sum v = some w) (hu : u.below n) (hv : v.below n) :
    w.eval B ρ = u.eval B ρ + v.eval B ρ ∧ w.below n := by
  unfold Val.sum at h
  split at h <;> cases h
  · exact ⟨by rw [Val.shift_eval, BitVec.add_comm]; rfl, Val.shift_below hv _⟩
  · exact ⟨Val.shift_eval .., Val.shift_below hu _⟩
  · exact ⟨rfl, hv⟩
  · refine ⟨?_, hv⟩
    simp only [Val.eval, ofNat_mod, BitVec.ofNat_add]
    ac_rfl
  · refine ⟨?_, hu⟩
    simp only [Val.eval]
    ac_rfl
  · refine ⟨?_, hu⟩
    simp only [Val.eval, ofNat_mod, BitVec.ofNat_add]
    ac_rfl

theorem Bi.fold_sound {o : Bi} {i j r : Nat} (h : Bi.fold o i j = some r) :
    o.eval (BitVec.ofNat 64 i) (BitVec.ofNat 64 j) = BitVec.ofNat 64 r := by
  have d : ∀ m : Nat, m % 2^64 % 64 = m % 64 := fun m => by omega
  cases o <;> cases h <;> apply BitVec.eq_of_toNat_eq
  · simp only [Bi.eval, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [Bi.eval, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [Bi.eval, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mod, ← Nat.mul_mod]
  · simp only [Bi.eval, BitVec.toNat_and, BitVec.toNat_ofNat]
    exact (Nat.and_mod_two_pow ..).symm
  · simp only [Bi.eval, BitVec.toNat_or, BitVec.toNat_ofNat]
    exact (Nat.or_mod_two_pow ..).symm
  · simp only [Bi.eval, BitVec.toNat_xor, BitVec.toNat_ofNat]
    exact (Nat.xor_mod_two_pow ..).symm
  · simp only [Bi.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_mod, d,
      Nat.shiftLeft_eq]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  · simp only [Bi.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, d,
      Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.mod_lt _ (by decide)))).symm
  · have e : (BitVec.ofNat 64 i == BitVec.ofNat 64 j) = Nat.beq (i % 2^64) (j % 2^64) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← BitVec.toNat_inj]
      rfl
    simp only [Bi.eval, e]
    cases Nat.beq (i % 2^64) (j % 2^64) <;> rfl
  · have e : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 j) =
        Nat.blt (i % 2^64) (j % 2^64) := by
      rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, Nat.blt_eq]
      rfl
    simp only [Bi.eval, e]
    cases Nat.blt (i % 2^64) (j % 2^64) <;> rfl

/-! Values that need no definition -/

theorem num_ok (B : W64) (ρ : Defs) (m i : Nat) : (num i).Ok B ρ m (BitVec.ofNat 64 i) :=
  ⟨rfl, ofNat_lt (lt_bitsOf i), trivial⟩

theorem SV.Ok.word (h : a.Ok B ρ n x) (t : a.tag = .word) : x = a.val.eval B ρ := by
  have := h.same
  rwa [t] at this

/-- Any 64-bit word is below `2^64`. -/
theorem SV.Ok.full {v : Val} (e : x = v.eval B ρ) (h : v.below n) :
    SV.Ok B ρ n ⟨.word, 64, v⟩ x :=
  ⟨e, BitVec.isLt _, h⟩

theorem ones : BitVec.ofNat 64 (2^64-1) = BitVec.allOnes 64 := by decide +kernel

/-- An operation with the constant zero that changes nothing. -/
theorem zero_cond {j : Nat} {u r : SV} (f : W64 → W64) (e : f 0#64 = x)
    (h : (cond (Nat.beq j 0) (some u) none) = some r) (hu : u.Ok B ρ n x) :
    r.Ok B ρ n (f (BitVec.ofNat 64 j)) := by
  cases g : Nat.beq j 0
  · rw [g] at h; cases h
  · rw [g] at h; cases h
    rw [Nat.eq_of_beq_eq_true g]
    exact e ▸ hu

/-- A conjunction with zero or with all bits. -/
theorem and_cond {j : Nat} {u r : SV} (h : (cond (Nat.beq j 0) (some (num 0))
    (cond (Nat.beq j (2^64-1)) (some u) none)) = some r) (hu : u.Ok B ρ n x) :
    r.Ok B ρ n (x &&& BitVec.ofNat 64 j) := by
  cases e : Nat.beq j 0
  · rw [e, Bool.cond_false] at h
    cases f : Nat.beq j (2^64-1)
    · rw [f] at h; cases h
    · rw [f] at h; cases h
      rw [Nat.eq_of_beq_eq_true f, ones, BitVec.and_allOnes]
      exact hu
  · rw [e, Bool.cond_true] at h
    cases h
    rw [Nat.eq_of_beq_eq_true e, BitVec.and_zero]
    exact num_ok B ρ n 0

theorem simpBi_sound {o : Bi} {r : SV} (h : simpBi o a b = some r) (ta : a.tag = .word)
    (tb : b.tag = .word) (ha : a.Ok B ρ n x) (hb : b.Ok B ρ n y) : r.Ok B ρ n (o.eval x y) := by
  have ex := ha.word ta
  have ey := hb.word tb
  unfold simpBi at h
  split at h
  · rename_i i j e f
    rw [e] at ex; rw [f] at ey
    split at h <;> cases h
    rename_i r g
    rw [ex, ey]
    exact (Bi.fold_sound g).symm ▸ num_ok B ρ n r
  · rename_i j e _
    rw [e] at ey
    simp only [Val.eval] at ey
    subst ey
    cases o with
    | add =>
      cases h
      exact .full (by rw [Val.shift_eval, ex]; rfl) (Val.shift_below ha.below _)
    | sub =>
      cases h
      refine .full ?_ (Val.shift_below ha.below _)
      rw [Val.shift_eval, ex, ofNat_neg, ← BitVec.sub_eq_add_neg]; rfl
    | and => exact and_cond h ha
    | or => exact zero_cond (x ||| ·) BitVec.or_zero h ha
    | xor => exact zero_cond (x ^^^ ·) BitVec.xor_zero h ha
    | shl => exact zero_cond (fun y => x <<< (y.toNat % 64)) (BitVec.shiftLeft_zero x) h ha
    | shr => exact zero_cond (fun y => x >>> (y.toNat % 64)) (BitVec.ushiftRight_zero x) h ha
    | sar => exact zero_cond (fun y => x.sshiftRight (y.toNat % 64)) BitVec.sshiftRight_zero h ha
    | _ => cases h
  · rename_i j e _
    rw [e] at ex
    simp only [Val.eval] at ex
    subst ex
    cases o with
    | add =>
      cases h
      refine .full ?_ (Val.shift_below hb.below _)
      rw [Val.shift_eval, ← ey]
      exact BitVec.add_comm _ _
    | and =>
      simp only [Bi.eval]
      rw [BitVec.and_comm]
      exact and_cond h hb
    | or => exact zero_cond (· ||| y) BitVec.zero_or h hb
    | xor => exact zero_cond (· ^^^ y) BitVec.zero_xor h hb
    | _ => cases h
  · cases e : decide (a.val = b.val)
    · rw [e, Bool.cond_false] at h
      cases o with
      | add =>
        dsimp only at h
        split at h <;> cases h
        rename_i v g
        obtain ⟨e, l⟩ := Val.sum_sound (B := B) (ρ := ρ) g ha.below hb.below
        exact .full (by rw [e, ex, ey]; rfl) l
      | _ => cases h
    · rw [e, Bool.cond_true] at h
      have xy : y = x := by rw [ex, ey, of_decide_eq_true e]
      rw [xy]
      cases o with
      | sub =>
        cases h
        exact (show Bi.sub.eval x x = 0#64 from BitVec.sub_self x) ▸ num_ok B ρ n 0
      | xor =>
        cases h
        exact (show Bi.xor.eval x x = 0#64 from BitVec.xor_self) ▸ num_ok B ρ n 0
      | and =>
        cases h
        exact (show Bi.and.eval x x = x from BitVec.and_self).symm ▸ ha
      | or =>
        cases h
        exact (show Bi.or.eval x x = x from BitVec.or_self).symm ▸ ha
      | _ => cases h

/-- No operation on numbers is simplified. -/
theorem simpBi_res {o : Bi} {r : SV} (h : simpBi o a b = some r) : o.res = .word := by
  cases o <;> first
    | rfl
    | exfalso
      unfold simpBi at h
      split at h
      · cases h
      · cases h
      · cases h
      · cases e : decide (a.val = b.val) <;> rw [e] at h <;> cases h

/-! The functions of the executor -/

theorem SV.Ok.retag {t : Tag} (h : a.Ok B ρ n x) (s : t.Same x (a.val.eval B ρ)) :
    SV.Ok B ρ n { a with tag := t } x := ⟨s, h.bits, h.below⟩

/-- The operand that the execution goes on with has the relation `t` to the register. The proof of
a condition is in `wp`, and a register that is any word is the word that it holds. -/
theorem take_sound {t : Tag} (ok : a.Ok X.base ρ st.next x) (h : (take t a st k).wpH X Q K ρ) :
    ∃ ρ' m a', (k a' { st with next := m }).wpH X Q K ρ' ∧ Grows ρ ρ' st.next m ∧
      a'.Ok X.base ρ' m x ∧ t.Same x (a'.val.eval X.base ρ') := by
  have e := ok.same
  have same (g : t.Same x (a.val.eval X.base ρ)) (h : (k a st).wpH X Q K ρ) :
      ∃ ρ' m a', (k a' { st with next := m }).wpH X Q K ρ' ∧ Grows ρ ρ' st.next m ∧
        a'.Ok X.base ρ' m x ∧ t.Same x (a'.val.eval X.base ρ') :=
    ⟨ρ, st.next, a, h, .refl, ok, g⟩
  have number {b : Bool} {p : Prop} (g : b = false) {q : Prop} (e : p ∨ q ∧ b = true) : p :=
    e.resolve_right fun r => Bool.false_ne_true (g.symm.trans r.2)
  unfold take at h
  split at h
  · rename_i f
    rw [f] at e
    exact same (.of_eq _ e) h
  · rename_i f
    exact same (f ▸ e) h
  · rename_i f
    exact same (f ▸ e) h
  · rename_i f
    rw [f] at e
    exact same (.inl e) h
  · rename_i f
    exact same (f ▸ e) h
  · rename_i f
    rw [f] at e
    have e := number h.1 e
    exact ⟨ρ, st.next, _, h.2, .refl, ok.retag (t := .word) e, .of_eq _ e⟩
  · rename_i f
    rw [f] at e
    have e := number h.1 e
    exact ⟨ρ, st.next, _, h.2, .refl, ok.retag (t := .half) e, e⟩
  · have v : x = (ρ.set st.next x) st.next := (Defs.set_same _ _ _).symm
    exact ⟨_, _, _, h x e, .set _ _ _, .full v (Nat.lt_succ_self _), .of_eq _ v⟩

/-- The remainders of a number for two powers of two can be taken in any order. -/
theorem mod_swap (m i j : Nat) : m % 2^i % 2^j = m % 2^j % 2^i := by
  have sub (h : i ≤ j) : m % 2^i % 2^j = m % 2^j % 2^i := by
    rw [Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 h)]
    exact Nat.mod_eq_of_lt (lt_pow (Nat.mod_lt _ (Nat.pow_pos (by decide))) h)
  have sup (h : j ≤ i) : m % 2^i % 2^j = m % 2^j % 2^i := by
    rw [Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 h)]
    exact (Nat.mod_eq_of_lt (lt_pow (Nat.mod_lt _ (Nat.pow_pos (by decide))) h)).symm
  exact (Nat.le_total i j).elim sub sup

theorem bitsOf_le {m i : Nat} (h : m < 2^i) : bitsOf m ≤ i := by
  unfold bitsOf
  cases e : Nat.beq m 0
  · exact (Nat.log2_lt (Nat.ne_of_beq_eq_false e)).mpr h
  · exact Nat.zero_le _

theorem min'_le (i j : Nat) : min' i j ≤ i := by
  unfold min'
  cases e : Nat.ble i j
  · by_cases le : i ≤ j
    · rw [Nat.ble_eq_true_of_le le] at e; cases e
    · exact Nat.le_of_lt (Nat.lt_of_not_le le)
  · exact Nat.le_refl _

/-- A zero extension, with what a store needs to know of the result. -/
theorem zext_sound {i : Nat} (ok : a.Ok X.base ρ st.next x)
    (h : (un (.zext i) a st k).wpH X Q K ρ) :
    ∃ ρ' m w, (k w { st with next := m }).wpH X Q K ρ' ∧ Grows ρ ρ' st.next m ∧
      w.Ok X.base ρ' m ((Un.zext i).eval x) ∧ w.tag = .word ∧ w.bits ≤ i := by
  have pos : 0 < 2^i := Nat.pow_pos (by decide)
  unfold un at h
  split at h
  · rename_i j g t e
    cases g
    have ex := ok.word t
    rw [e] at ex
    have eq : (Un.zext i).eval x = BitVec.ofNat 64 (j % 2^i) := by
      apply BitVec.eq_of_toNat_eq
      rw [zext_toNat, ex]
      exact mod_swap j 64 i
    exact ⟨ρ, st.next, _, h, .refl, eq ▸ num_ok _ _ _ _, rfl, bitsOf_le (Nat.mod_lt _ pos)⟩
  · rename_i g t _
    cases g
    have ex := ok.word t
    cases e : Nat.ble a.bits i
    · rw [e] at h
      obtain ⟨ρ', m, w, h, g, ok, t, b⟩ := fresh_sound (x := (Un.zext i).eval x) h
        (congrArg _ ex) (zext_lt ok.bits)
      exact ⟨ρ', m, w, h, g, ok, t, b ▸ min'_le _ _⟩
    · rw [e] at h
      have le := Nat.le_of_ble_eq_true e
      have eq : (Un.zext i).eval x = x := by
        apply BitVec.eq_of_toNat_eq
        rw [zext_toNat, ex]
        exact Nat.mod_eq_of_lt (lt_pow ok.bits le)
      exact ⟨ρ, st.next, a, h, .refl, eq.symm ▸ ok, t, le⟩
  iterate 6 (next g _ => cases g)
  · obtain ⟨ρ1, m1, a1, h, g1, ok, s⟩ := take_sound ok h
    obtain ⟨ρ', m, w, h, g, ok, t, b⟩ := fresh_sound (x := (Un.zext i).eval x) h
      (Un.eval_same s) (zext_lt ok.bits)
    exact ⟨ρ', m, w, h, g1.trans g, ok, t, b ▸ min'_le _ _⟩

/-- The absolute value of a low half is that half without its highest bit. -/
theorem sabs_and {x v : W64} (h : lo x = lo v) :
    up (fabsf (lo x)) = v &&& BitVec.ofNat 64 (2^31-1) := by
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have m (n : Nat) : n &&& 2147483647 = n % 2^31 := Nat.and_two_pow_sub_one_eq_mod n 31
  simp only [up, lo, fabsf, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 2147483647 % 2^32 = 2147483647 from rfl, m, m]
  omega

theorem un_sound {o : Un} (ok : a.Ok X.base ρ st.next x) (h : (un o a st k).wpH X Q K ρ) (t : Nat) :
    Gives X Q K k st ρ (o.run E t x) := by
  have gen (h : (take (cond (Un.low o) .half (.of o.arg)) a st fun a st =>
      fresh st (.un o a.val) (.of o.res) (Un.bits o a.bits) k).wpH X Q K ρ) :
      Gives X Q K k st ρ (o.run E t x) := by
    obtain ⟨ρ', m, a', h, g, ok, s⟩ := take_sound ok h
    exact .after g (.fresh h ((Un.run_same E t o x).trans (Un.eval_same s))
      (Un.bits_sound ok.bits o))
  have mask {v : W64} {i : Nat} : (v &&& BitVec.ofNat 64 (2^i-1)).toNat < 2^i := by
    rw [BitVec.toNat_and]
    refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
    rw [BitVec.toNat_ofNat]
    refine Nat.lt_of_le_of_lt (Nat.mod_le ..) ?_
    exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  have same := ok.same
  cases o with
  | zext i =>
    obtain ⟨ρ', m, w, h, gr, ok, _⟩ := zext_sound ok h
    exact ⟨ρ', m, w, h, gr, ok⟩
  | dabs =>
    obtain ⟨u, b, v⟩ := a
    cases u with
    | word => exact .fresh h (congrArg Math64.dabs same) (mask (i := 63))
    | _ => exact gen h
  | dneg =>
    obtain ⟨u, b, v⟩ := a
    cases u with
    | word => exact .fresh h (congrArg Math64.dneg same) (BitVec.isLt _)
    | _ => exact gen h
  | sabs =>
    obtain ⟨u, b, v⟩ := a
    cases u with
    | word => exact .fresh h (sabs_and (congrArg lo same)) (mask (i := 31))
    | half => exact .fresh h (sabs_and same) (mask (i := 31))
    | _ => exact gen h
  | sneg =>
    obtain ⟨u, b, v⟩ := a
    cases u with
    | word => exact .fresh h (congrArg (fun x => up (fneg (lo x))) same) (up_lt _)
    | half => exact .fresh h (congrArg (fun p => up (fneg p)) same) (up_lt _)
    | _ => exact gen h
  | _ => exact gen h

theorem SV.is_sound {i j : Nat} (h : a.is i j = true) (ok : a.Ok B ρ n x) (le : i ≤ 64) :
    x.toNat % 2^i = j := by
  unfold SV.is at h
  split at h
  · rename_i m t e
    rw [ok.word t, e, ← Nat.eq_of_beq_eq_true h]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)
  · cases h

theorem SV.is_word {j : Nat} (h : a.is 64 j = true) (ok : a.Ok B ρ n x) :
    x = BitVec.ofNat 64 j := by
  have e := is_sound h ok (Nat.le_refl _)
  rw [← e, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Bi.zeroR_sound {o : Bi} (h : Bi.zeroR o = true) (E : Env) (t : Nat) (x : W64) :
    o.run E t x 0#64 = x := by
  cases o <;> first
    | exact absurd h Bool.false_ne_true
    | exact BitVec.add_zero x
    | exact BitVec.sub_zero x
    | exact BitVec.or_zero
    | exact BitVec.xor_zero
    | exact BitVec.shiftLeft_zero x
    | exact BitVec.ushiftRight_zero x
    | exact BitVec.sshiftRight_zero

theorem Bi.zeroL_sound {o : Bi} (h : Bi.zeroL o = true) (E : Env) (t : Nat) (y : W64) :
    o.run E t 0#64 y = y := by
  cases o <;> first
    | exact absurd h Bool.false_ne_true
    | exact BitVec.zero_add y
    | exact BitVec.zero_or
    | exact BitVec.zero_xor

/-- An operation that changes the sign, with the operands in both orders. -/
theorem signs_sound {o : Bi} {g : Un} (h : signs o a b = some g) (E : Env) (t : Nat)
    (ha : a.Ok B ρ n x) (hb : b.Ok B ρ n y) :
    a.tag.Same (o.run E t x y) (g.eval (a.val.eval B ρ)) ∧ o.run E t x y = o.run E t y x := by
  have of {z : Bool} {u g : Un} (h : cond z (some u) none = some g) : z = true ∧ u = g := by
    cases z <;> cases h
    exact ⟨rfl, rfl⟩
  have low {i : Nat} (h : b.is 32 i = true) : lo y = BitVec.ofNat 32 i :=
    lo_eq (SV.is_sound h hb (by decide))
  have s := ha.same
  unfold signs at h
  split at h
  · rename_i t; obtain ⟨z, rfl⟩ := of h
    rw [t] at s ⊢
    rw [SV.is_word z hb]
    exact ⟨dneg_same s, BitVec.xor_comm _ _⟩
  · rename_i t; obtain ⟨z, rfl⟩ := of h
    rw [t] at s ⊢
    rw [SV.is_word z hb]
    exact ⟨dabs_same s, BitVec.and_comm _ _⟩
  · rename_i t; obtain ⟨z, rfl⟩ := of h
    rw [t] at s ⊢
    refine ⟨?_, BitVec.xor_comm _ _⟩
    show lo (x ^^^ y) = lo (up (fneg (lo _)))
    rw [lo_xor, lo_up, low z, show lo x = _ from s]; rfl
  · rename_i t; obtain ⟨z, rfl⟩ := of h
    rw [t] at s ⊢
    refine ⟨?_, BitVec.xor_comm _ _⟩
    show Same32 (lo (x ^^^ y)) (lo (up (fneg (lo _))))
    rw [lo_xor, lo_up, low z]
    exact fneg_same s
  · rename_i t; obtain ⟨z, rfl⟩ := of h
    rw [t] at s ⊢
    refine ⟨?_, BitVec.and_comm _ _⟩
    show lo (x &&& y) = lo (up (fabsf (lo _)))
    rw [lo_and, lo_up, low z, show lo x = _ from s]; rfl
  · rename_i t; obtain ⟨z, rfl⟩ := of h
    rw [t] at s ⊢
    refine ⟨?_, BitVec.and_comm _ _⟩
    show Same32 (lo (x &&& y)) (lo (up (fabsf (lo _))))
    rw [lo_and, lo_up, low z]
    exact fabsf_same s
  · cases h

theorem plainBi_sound {o : Bi} (ha : a.Ok X.base ρ st.next x) (hb : b.Ok X.base ρ st.next y)
    (h : (plainBi o a b st k).wpH X Q K ρ) (t : Nat) : Gives X Q K k st ρ (o.run E t x y) := by
  obtain ⟨ρ1, m1, a1, h, g1, ha1, f⟩ := take_sound ha h
  obtain ⟨ρ2, m2, b1, h, g2, hb1, g⟩ := take_sound (hb.grow g1) h
  have ha2 := ha1.grow g2
  rw [← Val.eval_grow X.base ha1.below g2] at f
  exact .after g1 (.after g2 (.fresh h ((Bi.run_same E t o x y).trans (Bi.eval_same f g))
    (Bi.bits_sound ha2.bits hb1.bits o)))

theorem bi_sound {o : Bi} (ha : a.Ok X.base ρ st.next x) (hb : b.Ok X.base ρ st.next y)
    (h : (bi o a b st k).wpH X Q K ρ) (t : Nat) : Gives X Q K k st ρ (o.run E t x y) := by
  unfold bi at h
  split at h
  · rename_i ta tb
    split at h
    · rename_i r e
      have ok := simpBi_sound e ta tb ha hb
      have run : o.run E t x y = o.eval x y := by
        unfold Bi.run
        rw [simpBi_res e]
        rfl
      exact .pure h (run ▸ ok)
    · exact plainBi_sound ha hb h t
  · cases z : Bi.zeroR o && b.is 64 0 with
    | true =>
      rw [z] at h
      rw [Bool.and_eq_true] at z
      rw [SV.is_word z.2 hb]
      exact .pure h ((Bi.zeroR_sound z.1 E t x).symm ▸ ha)
    | false =>
    rw [z, Bool.cond_false] at h
    cases z : Bi.zeroL o && a.is 64 0 with
    | true =>
      rw [z] at h
      rw [Bool.and_eq_true] at z
      rw [SV.is_word z.2 ha]
      exact .pure h ((Bi.zeroL_sound z.1 E t y).symm ▸ hb)
    | false =>
    rw [z, Bool.cond_false] at h
    split at h
    · rename_i g e
      exact .fresh h (signs_sound e E t ha hb).1 (Un.bits_sound (BitVec.isLt _) g)
    · rename_i g _ e
      obtain ⟨s, c⟩ := signs_sound e E t hb ha
      exact .fresh h (c ▸ s) (Un.bits_sound (BitVec.isLt _) g)
    · exact plainBi_sound ha hb h t

/-- Both operands have the joined relation. -/
theorem Tag.join_same {t u w : Tag} (h : t.join u = some w) {x v : W64} :
    (t.Same x v → w.Same x v) ∧ (u.Same x v → w.Same x v) := by
  cases t <;> cases u <;> cases h <;> first
    | exact ⟨id, id⟩
    | exact ⟨.of_eq _, id⟩
    | exact ⟨id, .of_eq _⟩
    | exact ⟨.inl, id⟩
    | exact ⟨id, .inl⟩

/-- One of two values with a common relation. -/
theorem sel_sound {t : Tag} {v : Val} (ev : x = v.eval X.base ρ)
    (hb : b.Ok X.base ρ st.next y) (hc : c.Ok X.base ρ st.next z)
    (sb : t.Same y (b.val.eval X.base ρ)) (sc : t.Same z (c.val.eval X.base ρ))
    (h : (fresh st (.tr .sel v b.val c.val) t (max' b.bits c.bits) k).wpH X Q K ρ) :
    Gives X Q K k st ρ (cond (x == 0#64) z y) := by
  refine .fresh h ?_ ?_
  · simp only [Node.eval, Tr.eval, ← ev]
    cases x == 0#64
    · exact sb
    · exact sc
  · simp only [Node.eval, Tr.eval]
    cases v.eval X.base ρ == 0#64
    · exact lt_pow hb.bits max'_le.1
    · exact lt_pow hc.bits max'_le.2

theorem foldTr_sound {o : Tr} {n : Nat} (h : foldTr o a b c = some n) (ha : a.Ok B ρ m x)
    (hb : b.Ok B ρ m y) (hc : c.Ok B ρ m z) : o.eval x y z = BitVec.ofNat 64 n := by
  unfold foldTr at h
  split at h
  · cases h
    rw [ha.word rfl, hb.word rfl, hc.word rfl]
    rfl
  · cases h

theorem tr_sound {o : Tr} (ha : a.Ok X.base ρ st.next x) (hb : b.Ok X.base ρ st.next y)
    (hc : c.Ok X.base ρ st.next z) (h : (tr o a b c st k).wpH X Q K ρ) (t : Nat) :
    Gives X Q K k st ρ (o.run E t x y z) := by
  have new {i : SV → Nat} (h : (take (.of o.arg) a st fun a st => take (.of o.arg) b st fun b st =>
      take (.of o.arg) c st fun c st =>
        fresh st (.tr o a.val b.val c.val) (.of o.res) (i c) k).wpH X Q K ρ)
      (lt : ∀ {u v : W64} {ρ : Defs} {c : SV}, (c.val.eval X.base ρ).toNat < 2^c.bits →
        (o.eval u v (c.val.eval X.base ρ)).toNat < 2^i c) :
      Gives X Q K k st ρ (o.run E t x y z) := by
    obtain ⟨ρ1, m1, a1, h, g1, ha1, f⟩ := take_sound ha h
    obtain ⟨ρ2, m2, b1, h, g2, hb1, g⟩ := take_sound (hb.grow g1) h
    obtain ⟨ρ3, m3, c1, h, g3, hc1, e⟩ := take_sound (hc.grow (g1.trans g2)) h
    rw [← Val.eval_grow X.base ha1.below (g2.trans g3)] at f
    rw [← Val.eval_grow X.base hb1.below g3] at g
    exact .after g1 (.after g2 (.after g3 (.fresh h
      ((Tr.run_same E t o x y z).trans (Tr.eval_same f g e)) (lt hc1.bits))))
  have fold {p : Prog} (g : p.wpH X Q K ρ → Gives X Q K k st ρ (o.run E t x y z))
      (h : (match foldTr o a b c with | some n => k (num n) st | none => p).wpH X Q K ρ) :
      Gives X Q K k st ρ (o.run E t x y z) := by
    split at h
    · rename_i n e
      have : o.run E t x y z = BitVec.ofNat 64 n := by
        rw [← foldTr_sound e ha hb hc]
        unfold foldTr at e
        split at e
        · rfl
        · cases e
      rw [this]
      exact .pure h (num_ok ..)
    · exact g h
  cases o with
  | sel =>
    show Gives X Q K k st ρ (cond (x == 0#64) z y)
    unfold tr at h
    dsimp only at h
    obtain ⟨ρ1, m1, a1, h, g1, ha1, f⟩ := take_sound ha h
    refine .after g1 ?_
    have hb := hb.grow g1
    have hc := hc.grow g1
    have f : x = a1.val.eval X.base ρ1 := f
    split at h
    · rename_i j e
      rw [e] at f
      have f : x = BitVec.ofNat 64 j := f
      cases g : Nat.beq (j % 2^64) 0
      · rw [g] at h
        have ne : (x == 0#64) = false := by
          refine beq_eq_false_iff_ne.mpr fun q => Nat.ne_of_beq_eq_false g ?_
          exact congrArg BitVec.toNat (f.symm.trans q)
        rw [ne]
        exact .pure h hb
      · rw [g] at h
        rw [f, ofNat_zero g]
        exact .pure h hc
    · split at h
      · rename_i w j
        exact sel_sound (st := { st with next := m1 }) f hb hc ((Tag.join_same j).1 hb.same)
          ((Tag.join_same j).2 hc.same) h
      · obtain ⟨ρ2, m2, b1, h, g2, hb1, sb⟩ := take_sound hb h
        obtain ⟨ρ3, m3, c1, h, g3, hc1, sc⟩ := take_sound (hc.grow g2) h
        rw [← Val.eval_grow X.base ha1.below (g2.trans g3)] at f
        rw [← Val.eval_grow X.base hb1.below g3] at sb
        exact .after g2 (.after g3 (sel_sound f (hb1.grow g3) hc1 sb sc h))
  | carry => exact fold (fun h => new h carry_lt) h
  | borrow => exact fold (fun h => new h fun _ => bit64_lt _) h
  | quot => exact fold (fun h => new h fun _ => BitVec.isLt _) h
  | rem => exact fold (fun h => new h fun _ => BitVec.isLt _) h
  | dfma => exact fold (fun h => new h fun _ => BitVec.isLt _) h
  | sfma => exact fold (fun h => new h fun _ => up_lt _) h

theorem Exp.twin_eq : ∀ {d e : Exp}, Exp.twin d e = true → d = e
  | .reg _, .reg _, h => congrArg _ (Nat.eq_of_beq_eq_true h)
  | .un (.zext _) (.reg _), .un (.zext _) (.reg _), h => by
    simp only [Exp.twin, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, h.2]

theorem cancels_sound {o : Bi} {d e : Exp} (h : cancels o d e = true) :
    (Exp.bi o d e).eval E s = 0#64 := by
  unfold cancels at h
  split at h
  · rw [Exp.twin_eq h]; exact BitVec.xor_self
  · rw [Exp.twin_eq h]; exact BitVec.sub_self _
  · cases h

theorem exp_sound {e : Exp} (base : X.base = E.base)
    (regs : ∀ r v, st.regs.get r = some v → v.Ok X.base ρ st.next (s.reg r))
    (h : (exp e st k).wpH X Q K ρ) : Gives X Q K k st ρ (e.eval E s) := by
  have grow {st : St} {ρ ρ' : Defs} {m : Nat} (g : Grows ρ ρ' st.next m)
      (regs : ∀ r v, st.regs.get r = some v → v.Ok X.base ρ st.next (s.reg r)) :
      ∀ r v, { st with next := m }.regs.get r = some v →
        v.Ok X.base ρ' { st with next := m }.next (s.reg r) :=
    fun r v e => (regs r v e).grow g
  induction e generalizing st ρ k with
  | reg r =>
    unfold exp at h
    split at h
    · rename_i v e
      exact .pure h (regs r v e)
    · exact h.elim
  | const i =>
    have ok := num_ok X.base ρ st.next (i % 2^64)
    rw [ofNat_mod] at ok
    exact .pure h ok
  | image off => exact .pure h (.full (by rw [base]; rfl) trivial)
  | un o a iha =>
    obtain ⟨ρ₁, m₁, v, h, g, hv⟩ := iha regs h
    exact .after g (un_sound hv h _)
  | bi o a b iha ihb =>
    unfold exp at h
    cases z : cancels o a b with
    | true =>
      rw [z] at h
      rw [cancels_sound z]
      exact .pure h (num_ok _ _ _ _)
    | false =>
      rw [z] at h
      obtain ⟨ρ₁, m₁, v, h, g, hv⟩ := iha regs h
      obtain ⟨ρ₂, m₂, w, h, g', hw⟩ := ihb (grow g regs) h
      exact .after g (.after g' (bi_sound (hv.grow g') hw h _))
  | tr o a b c iha ihb ihc =>
    obtain ⟨ρ₁, m₁, v, h, g, hv⟩ := iha regs h
    obtain ⟨ρ₂, m₂, w, h, g', hw⟩ := ihb (grow g regs) h
    obtain ⟨ρ₃, m₃, u, h, g'', hu⟩ := ihc (grow g' (grow g regs)) h
    exact .after g (.after g' (.after g'' (tr_sound (hv.grow (g'.trans g'')) (hw.grow g'') hu h _)))

/-- A register with the same low half as `y`, if the executor knows it as `v`. -/
theorem SV.Ok.lower {v : SV} (h : v.Ok B ρ n y) (nd : v.tag ≠ .d) (e : lo z = lo y) :
    (cond v.part v { v with tag := .half }).Ok B ρ n z := by
  have s := h.same
  obtain ⟨t, i, v⟩ := v
  cases t
  · exact ⟨e.trans (congrArg lo s), h.bits, h.below⟩
  · exact absurd rfl nd
  · exact ⟨e.trans s, h.bits, h.below⟩
  · refine ⟨?_, h.bits, h.below⟩
    simp only [SV.part, Bool.cond_true, Tag.Same] at s ⊢
    rwa [e]

/-- The `i` low bytes of a value. -/
theorem shorten_sound {v : SV} {i : Nat} (ok : v.Ok X.base ρ st.next y)
    (h : (shorten i v st k).wpH X Q K ρ) :
    ∃ ρ' m w, (k w { st with next := m }).wpH X Q K ρ' ∧ Grows ρ ρ' st.next m ∧
      w.Ok X.base ρ' m ((Un.zext (8*i)).eval y) ∧
      w.tag ≠ .d ∧ (w.tag = .word → w.bits ≤ 8*i) ∧ (w.tag ≠ .word → i = 4) := by
  unfold shorten at h
  cases e : Nat.beq i 4 && v.part with
  | false =>
    rw [e] at h
    obtain ⟨ρ', m, w, h, g, ok, t, b⟩ := zext_sound ok h
    exact ⟨ρ', m, w, h, g, ok, by rw [t]; exact Tag.noConfusion, fun _ => b, fun q => (q t).elim⟩
  | true =>
    rw [e] at h
    rw [Bool.and_eq_true] at e
    cases Nat.eq_of_beq_eq_true e.1
    have nd : v.tag ≠ .d := fun f => by simp only [SV.part, f] at e; exact Bool.false_ne_true e.2
    have nw : v.tag ≠ .word := fun f => by
      simp only [SV.part, f] at e; exact Bool.false_ne_true e.2
    have low : lo ((Un.zext (8*4)).eval y) = lo y := by
      apply BitVec.eq_of_toNat_eq
      simp only [lo, BitVec.toNat_setWidth, Un.eval]
      omega
    have ok := ok.lower nd low
    rw [e.2] at ok
    exact ⟨ρ, st.next, v, h, .refl, ok, nd, fun q => (nw q).elim, fun _ => rfl⟩

/-- The operand of a move of the low half. -/
theorem Cfg.moves_sound {C : Cfg} : ∀ {e f : Exp}, C.moves e = some f →
    e.eval E s = (Un.zext (8*4)).eval (f.eval E s)
  | .un (.zext w) (.reg r), f, h => by
    unfold Cfg.moves at h
    cases c : Nat.beq w 32 && C.float r with
    | false => rw [c] at h; cases h
    | true =>
      rw [c] at h
      rw [Bool.and_eq_true] at c
      cases Nat.eq_of_beq_eq_true c.1
      cases h
      rfl
  | .tr .sel c a b, f, h => by
    unfold Cfg.moves at h
    split at h
    · rename_i a' b' ea eb
      cases h
      show cond (c.eval E s == 0#64) (b.eval E s) (a.eval E s) =
        (Un.zext (8*4)).eval (cond (c.eval E s == 0#64) (b'.eval E s) (a'.eval E s))
      rw [moves_sound ea, moves_sound eb]
      cases c.eval E s == 0#64 <;> rfl
    · cases h

/-- What a store of `n` bytes keeps of a value has the same `n` low bytes. -/
theorem cut_sound {v : SV} (ok : v.Ok X.base ρ st.next y) (_ : n ≤ 8)
    (h : (cut n v st k).wpH X Q K ρ) :
    ∃ ρ' m w, (k w { st with next := m }).wpH X Q K ρ' ∧ Grows ρ ρ' st.next m ∧
      ∃ y', w.Ok X.base ρ' m y' ∧ y'.toNat % 256^n = y.toNat % 256^n ∧
        (n = 8 ∨ w.tag ≠ .d ∧ (w.tag = .word → w.bits ≤ 8*n) ∧ (w.tag ≠ .word → n = 4)) := by
  unfold cut at h
  cases e : Nat.beq n 8
  · rw [e] at h
    obtain ⟨ρ', m, w, h, g, ok, c⟩ := shorten_sound ok h
    refine ⟨ρ', m, w, h, g, _, ok, ?_, .inr c⟩
    rw [zext_toNat, Nat.pow_mul]
    exact Nat.mod_mod _ _
  · rw [e] at h
    exact ⟨ρ, st.next, v, h, .refl, y, ok, rfl, .inl (Nat.eq_of_beq_eq_true e)⟩

end AsIf.Machine.Sym
