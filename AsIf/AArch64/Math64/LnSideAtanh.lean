import AsIf.Machine.Math64.LnSideAtanh
import AsIf.AArch64.Calls64

/-!
The bytes of `asif_m64_two_atanh` in the Mach-O image for Apple silicon.

The loop over the terms starts at `0x5984`, and the copy in it at `0x59dc`.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace TwoAtanh

open AsIf.Machine.TwoAtanh

set_option maxRecDepth 100000

abbrev spec : HCallee := TwoAtanh.callee Calls64.asif_m64_two_atanh

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Copy.callee Calls64.asif_m64_copy,
  MulLimb.callee Calls64.asif_m64_mul_limb, DivLimb.callee Calls64.asif_m64_div_limb,
  Add.callee Calls64.asif_m64_add, Mul.callee Calls64.asif_m64_mul]

/-- The registers of the caller. -/
def saved : List (Nat × Val) := [(2^64-96, .node 28), (2^64-88, .node 27), (2^64-80, .node 26),
  (2^64-72, .node 25), (2^64-64, .node 24), (2^64-56, .node 23), (2^64-48, .node 22),
  (2^64-40, .node 21), (2^64-32, .node 20), (2^64-24, .node 19), (2^64-16, .node 29),
  (2^64-8, .node 30)]

/-- The registers that both loops do not change. -/
def kept : List (Nat × Val) :=
  [(19, .node 4), (20, .node 3), (21, .node 0), (28, .const 1), (31, .plus 31 (2^64-96))] ++
    [29, 48, 50, 52, 54, 56, 58, 60, 62].map fun r => (r, .node r)

/-- The next term: `j`, `t`, `u`, the high half of `p`, `p` and `w`. -/
def outer : Head where
  vars := [(26, .word, 64), (22, .word, 64), (24, .word, 64), (27, .word, 64), (25, .word, 64),
    (23, .word, 64)]
  regs := kept
  saved := saved

/-- The next limb of the copy: the two addresses and the number of limbs come first. -/
def inner : Head where
  vars := [(8, .word, 64), (9, .word, 64), (10, .word, 64), (26, .word, 64), (22, .word, 64),
    (24, .word, 64), (27, .word, 64), (25, .word, 64), (23, .word, 64)]
  regs := kept
  saved := saved

def heads : Heads := [(0x5984, outer), (0x59dc, inner)]
def cfg : Cfg := A64.hcfg [] callees spec.call heads.cut

machine_literal first := cfg.prog spec.call.args 200
machine_literal term := run cfg 200 0x5984 (outer.state cfg)
machine_literal limb := run cfg 200 0x59dc (inner.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [r, a, b, terms, n] =>
    match vs with
    | [j, t, u, q, p, w] => Some t w u p ∧ q.toNat = p.toNat + 8*(n.toNat-2) ∧
        j.toNat < terms.toNat ∧ Outer h r a b n t w u p j.toNat K
    | [y, x, c, j, t, u, q, p, w] => Some t w u p ∧ q.toNat = p.toNat + 8*(n.toNat-2) ∧
        j.toNat < terms.toNat ∧ ∃ i : W64, y = q + 8#64*i ∧ x = t + 8#64*i ∧
          c = n + 0xfffffffffffffffe#64 - i ∧ i.toNat < n.toNat-2 ∧
            Inner h r a b n t w u p j.toNat i.toNat K
    | _ => False
  | _ => False

/-- The terms and the limbs that are left. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat × Nat :=
  let terms := (args.getD 3 0).toNat
  let n := (args.getD 4 0).toNat
  match vs with
  | [j, _, _, _, _, _] => (terms - j.toNat, n)
  | [_, _, c, j, _, _, _, _, _] => (terms - j.toNat, c.toNat)
  | _ => (0, 0)

theorem limb_wp (X : HCtx) (h K : Heap) (r a b terms n ret : W64) (regs : Defs) (vs : List W64)
    (e : X.specs = HeapCalls.specs [] callees) (hl : vs.length = inner.size)
    (pre : TwoAtanh.pre [r, a, b, terms, n] h) (inv : Inv [r, a, b, terms, n] h 0x59dc vs K) :
    limb.wpH X (MeetsH cfg heads X.base spec.call (TwoAtanh.post [r, a, b, terms, n] h)
      fun off us K' => Inv [r, a, b, terms, n] h off us K' ∧ Prod.Lex (· < ·) (· < ·)
        (left [r, a, b, terms, n] h off us K') (left [r, a, b, terms, n] h 0x59dc vs K)) K
      ((Defs.start regs ret spec.call.args [r, a, b, terms, n]).loop 128 vs) := by
  match vs, hl with
  | [y, x, c, j, t, u, q, p, w], _ => ?_
  obtain ⟨⟨t0, w0, u0, p0⟩, hq, hj, i, rfl, rfl, rfl, hi, v⟩ := inv
  obtain ⟨-, h3, hn, -, -⟩ := pre
  have ⟨rt, rp⟩ := v.room
  have ⟨x, rd, wr, next⟩ := v.step hi
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold limb
  dsimp only [spec, TwoAtanh.callee, Calls64.asif_m64_two_atanh, A64.call]
  repeat wp_step
  refine Prog.peek_at (p.toNat + 8*(i.toNat + (n.toNat-2))) ?_ rd.1 fun y hy => ?_
  · wp_vals
    rw [Limb.mul_at (by omega)]
    omega
  have hy := hy.trans rd.2
  subst hy
  repeat wp_step
  refine Prog.put_at (t.toNat + 8*i.toNat) y ?_ ?_ wr ?_
  · wp_vals
    exact Limb.mul_at (by omega)
  · rfl
  repeat wp_step
  have two := minus_two (n := n) (by omega)
  have s : (i + 1#64).toNat = i.toNat + 1 := Limb.succ (n := n) (by omega)
  have s' : (j + 1#64).toNat = j.toNat + 1 := Limb.succ hj
  wp_branch
  all_goals rename_i z
  · unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    unfold inner saved
    slot_ends
    wp_prune
    wp_inline
    have ne : n.toNat - 2 ≠ i.toNat + 1 := fun e =>
      Limb.arm_more.1 z (BitVec.eq_of_toNat_eq (by rw [two, s, e]))
    refine ⟨⟨⟨t0, w0, u0, p0⟩, hq, hj, i + 1#64, Limb.mul_next .., Limb.mul_next ..,
      Limb.sub_next .., by omega, by rw [s]; exact next⟩, .right _ ?_⟩
    rw [Limb.sub_next]
    show (n + 0xfffffffffffffffe#64 - (i + 1#64)).toNat < (n + 0xfffffffffffffffe#64 - i).toNat
    rw [BitVec.toNat_sub, BitVec.toNat_sub, two, s]
    omega
  · have e' : i.toNat + 1 = n.toNat - 2 := by
      wp_vals
      rw [← two, Limb.arm_last.1 z, s]
    rw [e'] at next
    have v := next.last
    clear next
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · have e' : j.toNat + 1 = terms.toNat := by
        wp_vals
        rw [← LnSide.eq_iff.1 z', s']
      unfold Outer at v
      dsimp only [arrays] at v
      repeat wp_step
      ln_call e v := Free.on v 1 rfl t0
      ln_call e v := Free.on v 1 rfl w0
      ln_call e v := Free.on v 1 rfl u0
      ln_call e v := Free.on v 1 rfl p0
      subst hQ
      exact MeetsH.back rfl ⟨[], rfl, trivial, done e' v⟩
    · unfold Prog.wpH
      subst hQ
      refine MeetsH.head rfl rfl ?_
      unfold outer saved
      slot_ends
      wp_prune
      wp_inline
      have ne : j.toNat + 1 ≠ terms.toNat := fun e =>
        LnSide.ne_iff.1 z' (BitVec.eq_of_toNat_eq (by rw [s', e]))
      refine ⟨⟨⟨t0, w0, u0, p0⟩, hq, by omega, by rw [s']; exact v⟩, .left _ _ ?_⟩
      show terms.toNat - (j + 1#64).toNat < terms.toNat - j.toNat
      omega

theorem term_wp (X : HCtx) (h K : Heap) (r a b terms n ret : W64) (regs : Defs) (vs : List W64)
    (e : X.specs = HeapCalls.specs [] callees) (hl : vs.length = outer.size)
    (pre : TwoAtanh.pre [r, a, b, terms, n] h) (inv : Inv [r, a, b, terms, n] h 0x5984 vs K) :
    term.wpH X (MeetsH cfg heads X.base spec.call (TwoAtanh.post [r, a, b, terms, n] h)
      fun off us K' => Inv [r, a, b, terms, n] h off us K' ∧ Prod.Lex (· < ·) (· < ·)
        (left [r, a, b, terms, n] h off us K') (left [r, a, b, terms, n] h 0x5984 vs K)) K
      ((Defs.start regs ret spec.call.args [r, a, b, terms, n]).loop 128 vs) := by
  match vs, hl with
  | [j, t, u, q, p, w], _ => ?_
  obtain ⟨⟨t0, w0, u0, p0⟩, hq, hj, v⟩ := inv
  obtain ⟨-, h3, hn, ht, -⟩ := pre
  have ⟨l1, l2, l3, l4⟩ := lengths (a := a) (b := b)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat)) j.toNat
  have two := minus_two (n := n) (by omega)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold term
  dsimp only [spec, TwoAtanh.callee, Calls64.asif_m64_two_atanh, A64.call]
  unfold Outer at v
  dsimp only [arrays] at v
  repeat wp_step
  ln_call e v := Copy.on v 3 rfl l1 (v.source 1 rfl (by decide) l4)
  rename_i d' hd' d hd
  have hd : d = odd j.toNat := by rw [hd, hd', odd_or]
  ln_call e v _c _q := DivLimb.on v 3 rfl (by rw [Defined.copy_length, l1])
    (hd ▸ odd_ne (by omega))
  ln_call e v _c _q := Add.on v 0 rfl l2 (v.source 3 rfl (by decide) (by
    rw [Defined.div_limb_length, Defined.copy_length, l1]))
  ln_call e v := Mul.on v 4 rfl (by rw [two, l3]) (v.front 1 rfl (by decide) (by
    show _ ≤ List.length _
    rw [two, l4]; omega)) (v.front 2 rfl (by decide) (by
    show _ ≤ List.length _
    rw [two, square_length]; omega))
  rw [hd] at v
  have v := Outer.inner (by omega) h3 two v
  wp_branch
  all_goals rename_i z
  · exfalso
    wp_vals
    have := congrArg BitVec.toNat (LnSide.eq_iff.1 z)
    rw [two] at this
    change _ = 0 at this
    omega
  · repeat wp_step
    unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    unfold inner saved
    slot_ends
    wp_prune
    wp_inline
    refine ⟨⟨⟨t0, w0, u0, p0⟩, hq, hj, 0#64, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm,
      (BitVec.sub_zero _).symm, ?_, v⟩, .right _ ?_⟩
    · show 0 < _
      omega
    · show (n + 0xfffffffffffffffe#64).toNat < n.toNat
      omega

theorem first_wp (X : HCtx) (K : Heap) (r a b terms n ret : W64) (regs : Defs)
    (e : X.specs = HeapCalls.specs [] callees) (pre : TwoAtanh.pre [r, a, b, terms, n] K) :
    first.wpH X (MeetsH cfg heads X.base spec.call (TwoAtanh.post [r, a, b, terms, n] K)
      (Inv [r, a, b, terms, n] K)) K (Defs.start regs ret spec.call.args [r, a, b, terms, n]) := by
  obtain ⟨ar, h3, hn, ht, hb⟩ := pre
  have two := minus_two (n := n) (by omega)
  have n0 : 0 < n.toNat := by omega
  have v := (Blocks.start K).borrow ar n0 (by simp)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  dsimp only [spec, TwoAtanh.callee, Calls64.asif_m64_two_atanh, A64.call]
  repeat wp_step
  ln_call e v t t0 := Limbs.on v rfl n0
  ln_call e v w w0 := Limbs.on v rfl n0
  ln_call e v u u0 := Limbs.on v rfl n0
  rename_i m hm
  have hm : m.toNat = 2*(n.toNat-2) := by
    rw [hm, Limb.shl_one, BitVec.toNat_add, two]
    omega
  ln_call e v p p0 := Limbs.on v hm (by omega : 0 < 2*(n.toNat-2))
  have ⟨rt, rw, rp⟩ := room v
  rw [Blocks.limbs_len] at rt rw rp
  have ⟨al, v'⟩ := v.store 1 rfl (j := n.toNat-2) (by
    show _ < List.length _
    rw [Blocks.limbs_len]; omega) (2#64*a)
  clear v
  refine Prog.put_at (t.toNat + 8*(n.toNat-2)) (2#64*a) ?_ ?_ al ?_
  · wp_vals
    rw [Limb.shl_at (by omega), two]
  · wp_vals
    rw [Limb.shl_one]
    exact (BitVec.two_mul (x := a)).symm
  ln_list v'
  repeat wp_step
  ln_call e v' _c _q := DivLimb.on v' 1 rfl (by ln_len) hb
  have ⟨al, v⟩ := v'.store 2 rfl (j := n.toNat-2) (by
    show _ < List.length _
    rw [Blocks.limbs_len]; omega) a
  clear v'
  refine Prog.put_at (w.toNat + 8*(n.toNat-2)) a ?_ ?_ al ?_
  · wp_vals
    rw [Limb.shl_at (by omega), two]
  · rfl
  ln_list v
  repeat wp_step
  ln_call e v _c _q := DivLimb.on v 2 rfl (by ln_len) hb
  ln_call e v _c _q := MulLimb.on v 2 rfl (by ln_len)
  ln_call e v _c _q := DivLimb.on v 2 rfl (by ln_len) hb
  wp_branch
  all_goals rename_i z
  · wp_vals
    have z := LnSide.eq_iff.1 z
    repeat wp_step
    ln_call e v := Free.on v 1 rfl t0
    ln_call e v := Free.on v 1 rfl w0
    ln_call e v := Free.on v 1 rfl u0
    ln_call e v := Free.on v 1 rfl p0
    subst hQ
    exact MeetsH.back rfl ⟨[], rfl, trivial, done (j := 0) (z ▸ rfl) v⟩
  · wp_vals
    have z := Limb.zero_not.1 z
    repeat wp_step
    unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    unfold outer saved
    slot_ends
    wp_prune
    wp_inline
    refine ⟨⟨t0, w0, u0, p0⟩, ?_, z, v⟩
    rw [Limb.shl_at (by omega), two]

end TwoAtanh

/-- The machine code of `asif_m64_two_atanh` is right, if the functions that it calls are. -/
theorem TwoAtanh.right {E : Env} {Ab : State → Prop} (h : ∀ d ∈ TwoAtanh.callees, A64.HFn E Ab d) :
    A64.HFn E Ab TwoAtanh.spec := by
  refine A64.hfn_cut (l := []) (H := TwoAtanh.heads)
    (q := fun off => cond (Nat.beq off 0x5984) TwoAtanh.term TwoAtanh.limb)
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf TwoAtanh.Inv TwoAtanh.left TwoAtanh.first.eq
    (by decide +kernel) ?_ rfl (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨TwoAtanh.term.eq, by decide +kernel⟩
    · cases List.mem_singleton.1 hd
      exact ⟨TwoAtanh.limb.eq, by decide +kernel⟩
  · intro X K args regs ret _ e hl P
    match args, hl with
    | [r, a, b, terms, n], _ => exact TwoAtanh.first_wp X K r a b terms n ret regs e P
  · intro X h K args regs ret _ e hl P d hd vs hv inv
    match args, hl with
    | [r, a, b, terms, n], _ =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact TwoAtanh.term_wp X h K r a b terms n ret regs vs e hv P inv
      · cases List.mem_singleton.1 hd
        exact TwoAtanh.limb_wp X h K r a b terms n ret regs vs e hv P inv

end AsIf.AArch64.Machine64
