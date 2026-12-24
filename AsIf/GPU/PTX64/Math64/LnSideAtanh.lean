import AsIf.GPU.PTX64.Math64.LnSide
import AsIf.Machine.Math64.LnSideAtanh

/-!
The PTX text of `asif_m64_two_atanh` keeps the contract of the CPU functions, if the functions that
it calls do. The loop over the terms starts at the statement 77, and the copy in it at 116.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

namespace TwoAtanh

/-- The registers that both loops do not change: `n - 2`, `r`, `terms`, `n`, the stack and the
return address. -/
abbrev kept : List (Nat × Val) := [(64, .node 64), (132, .plus 32 (2^64-2)), (140, .node 0),
  (144, .node 24), (148, .node 32), (475, .node 65)]

/-- The next term: `j`, `t`, `u`, the high half of `p`, `p`, `w` and whether `n` is 2. -/
abbrev outer : Head where
  vars := [(212, .word, 64), (156, .word, 64), (168, .word, 64), (136, .word, 64),
    (176, .word, 64), (164, .word, 64), (138, .word, 64)]
  regs := kept

/-- The next limb of the copy: the two addresses and the number of limbs come first. -/
abbrev inner : Head where
  vars := [(224, .word, 64), (216, .word, 64), (220, .word, 64), (212, .word, 64),
    (156, .word, 64), (168, .word, 64), (136, .word, 64), (176, .word, 64), (164, .word, 64),
    (138, .word, 64)]
  regs := kept

end TwoAtanh

ptx_heap_lift asif_m64_two_atanh [(77, TwoAtanh.outer), (116, TwoAtanh.inner)]

namespace TwoAtanh

open Progs.asif_m64_two_atanh AsIf.Machine.TwoAtanh

abbrev spec : HSpec := HSpecs.asif_m64_two_atanh
abbrev call : Call := Lib.asif_m64_two_atanh.hcall spec

/-- What `two_atanh` calls, in the order of the text. -/
abbrev cfgCallees : List HCallee := [Lib.asif_m64_limbs.hcallee HSpecs.asif_m64_limbs,
  Lib.asif_m64_div_limb.hcallee HSpecs.asif_m64_div_limb,
  Lib.asif_m64_mul_limb.hcallee HSpecs.asif_m64_mul_limb,
  Lib.asif_m64_copy.hcallee HSpecs.asif_m64_copy, Lib.asif_m64_add.hcallee HSpecs.asif_m64_add,
  Lib.asif_m64_mul.hcallee HSpecs.asif_m64_mul, Lib.asif_m64_free.hcallee HSpecs.asif_m64_free]

/-- The own arrays are not at 0, and their addresses are multiples of 8. -/
def Own (t w u p : W64) : Prop :=
  Some t w u p ∧ t.toNat % 8 = 0 ∧ w.toNat % 8 = 0 ∧ u.toNat % 8 = 0 ∧ p.toNat % 8 = 0

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [r, a, b, terms, n] =>
    match vs with
    | [j, t, u, q, p, w, g] => Own t w u p ∧ q.toNat = p.toNat + 8*(n.toNat-2) ∧ g = 0#64 ∧
        j.toNat < terms.toNat ∧ Outer h r a b n t w u p j.toNat K
    | [y, x, c, j, t, u, q, p, w, g] => Own t w u p ∧ q.toNat = p.toNat + 8*(n.toNat-2) ∧
        g = 0#64 ∧ j.toNat < terms.toNat ∧ ∃ i : W64, y = q + 8#64*i ∧ x = t + 8#64*i ∧
          c = n + 0xfffffffffffffffe#64 - i ∧ i.toNat < n.toNat-2 ∧
            Inner h r a b n t w u p j.toNat i.toNat K
    | _ => False
  | _ => False

/-- The limbs that are left to copy, with the terms that are left. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let terms := (args.getD 3 0).toNat
  let n := (args.getD 4 0).toNat
  match vs with
  | [j, _, _, _, _, _, _] => (terms - j.toNat)*(n+1) + n
  | [_, _, c, j, _, _, _, _, _, _] => (terms - j.toNat)*(n+1) + c.toNat
  | _ => 0

/-- One term less. -/
theorem fewer {x y n c : Nat} (h : y < x) : y*(n+1) + n < x*(n+1) + c := by
  have := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

/-- The address of the high half of the product. -/
theorem high_at {n p : W64} (h3 : 3 ≤ n.toNat) (hn : n.toNat < 2^60)
    (room : p.toNat + 8*(2*(n.toNat-2)) ≤ 2^64) :
    (p + Bi.shl.eval n 3#64 + 0xfffffffffffffff0#64).toNat = p.toNat + 8*(n.toNat-2) := by
  have e : (Bi.shl.eval n 3#64).toNat = n.toNat * 2^3 % 2^64 := by
    show (n <<< (3 % 64)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have c : (0xfffffffffffffff0#64 : W64).toNat = 2^64 - 16 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, e, c]
  omega

theorem limb_wp (X : HCtx) (h K : Heap) (r a b terms n ret : W64) (regs : Defs) (vs : List W64)
    (e : X.specs = HeapCalls.specs (callees Lib.asif_m64_two_atanh.keep 0 [])
      (hcallees Lib.asif_m64_two_atanh.keep 0 cfgCallees)) (hl : vs.length = inner.size)
    (pre : TwoAtanh.pre [r, a, b, terms, n] h) (inv : Inv [r, a, b, terms, n] h 116 vs K) :
    body2.wpH X (MeetsH cfg heads X.base call (TwoAtanh.post [r, a, b, terms, n] h)
      fun off us K' => Inv [r, a, b, terms, n] h off us K' ∧
        left [r, a, b, terms, n] h off us K' < left [r, a, b, terms, n] h 116 vs K) K
      ((Defs.start regs ret spec.args [r, a, b, terms, n]).loop 128 vs) := by
  match vs, hl with
  | [y, x, c, j, t, u, q, p, w, g], _ => ?_
  obtain ⟨⟨⟨t0, w0, u0, p0⟩, t8, w8, u8, p8⟩, hq, rfl, hj, i, rfl, rfl, rfl, hi, v⟩ := inv
  obtain ⟨-, h3, hn, -, -⟩ := pre
  have ⟨rt, rp⟩ := v.room
  have ⟨x, rd, wr, next⟩ := v.step hi
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body2
  dsimp only [spec, HSpecs.asif_m64_two_atanh, HSpec.on, Calls64.asif_m64_two_atanh, Spec.of]
  ptx_gate (at_limb (a := q) (by omega) i)
  refine Prog.peek_at (p.toNat + 8*(i.toNat + (n.toNat-2))) ?_ rd.1 fun y hy => ?_
  · wp_vals
    rw [Limb.mul_at (by omega)]
    omega
  have hy := hy.trans rd.2
  subst hy
  ptx_gate (at_limb t8 i)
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
  · have e' : i.toNat + 1 = n.toNat - 2 := by
      wp_vals
      have z := LnSide.eq_iff.1 z
      rw [Limb.sub_next] at z
      have z := congrArg BitVec.toNat z
      rw [BitVec.toNat_sub, two, s] at z
      have : (0#64 : W64).toNat = 0 := rfl
      omega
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
      ptx_call e v := Free.on v 1 rfl t0
      ptx_call e v := Free.on v 1 rfl w0
      ptx_call e v := Free.on v 1 rfl u0
      ptx_call e v := Free.on v 1 rfl p0
      subst hQ
      exact MeetsH.back rfl ⟨[], rfl, trivial, done e' v⟩
    · unfold Prog.wpH
      subst hQ
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      have ne : j.toNat + 1 ≠ terms.toNat := fun e =>
        LnSide.ne_iff.1 z' (BitVec.eq_of_toNat_eq (by rw [s', e]))
      exact ⟨⟨⟨⟨t0, w0, u0, p0⟩, t8, w8, u8, p8⟩, hq, rfl, by omega, by rw [s']; exact v⟩,
        fewer (by rw [s']; show terms.toNat - _ < terms.toNat - _; omega)⟩
  · unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    have ne : n.toNat - 2 ≠ i.toNat + 1 := fun e => by
      refine LnSide.ne_iff.1 z ?_
      rw [Limb.sub_next]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, two, s, e]
      have : (0#64 : W64).toNat = 0 := rfl
      omega
    refine ⟨⟨⟨⟨t0, w0, u0, p0⟩, t8, w8, u8, p8⟩, hq, rfl, hj, i + 1#64, Limb.mul_next ..,
      Limb.mul_next .., Limb.sub_next .., by omega, by rw [s]; exact next⟩,
      Nat.add_lt_add_left ?_ _⟩
    rw [Limb.sub_next, BitVec.toNat_sub, BitVec.toNat_sub, two, s]
    omega

theorem term_wp (X : HCtx) (h K : Heap) (r a b terms n ret : W64) (regs : Defs) (vs : List W64)
    (e : X.specs = HeapCalls.specs (callees Lib.asif_m64_two_atanh.keep 0 [])
      (hcallees Lib.asif_m64_two_atanh.keep 0 cfgCallees)) (hl : vs.length = outer.size)
    (r8 : r.toNat % 8 = 0)
    (pre : TwoAtanh.pre [r, a, b, terms, n] h) (inv : Inv [r, a, b, terms, n] h 77 vs K) :
    body1.wpH X (MeetsH cfg heads X.base call (TwoAtanh.post [r, a, b, terms, n] h)
      fun off us K' => Inv [r, a, b, terms, n] h off us K' ∧
        left [r, a, b, terms, n] h off us K' < left [r, a, b, terms, n] h 77 vs K) K
      ((Defs.start regs ret spec.args [r, a, b, terms, n]).loop 128 vs) := by
  match vs, hl with
  | [j, t, u, q, p, w, g], _ => ?_
  obtain ⟨⟨⟨t0, w0, u0, p0⟩, al⟩, hq, rfl, hj, v⟩ := inv
  obtain ⟨-, h3, hn, ht, -⟩ := pre
  have ⟨l1, l2, l3, l4⟩ := lengths (a := a) (b := b)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat)) j.toNat
  have two := minus_two (n := n) (by omega)
  -- They come after the lengths, so that `eights` finds them first.
  have r8 := r8
  obtain ⟨t8, w8, u8, p8⟩ := al
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body1
  dsimp only [spec, HSpecs.asif_m64_two_atanh, HSpec.on, Calls64.asif_m64_two_atanh, Spec.of]
  unfold Outer at v
  dsimp only [arrays] at v
  repeat wp_step
  ptx_call e v := Copy.on v 3 rfl l1 (v.source 1 rfl (by decide) l4)
  rename_i d' hd' d hd
  have hd : d = odd j.toNat := by
    rw [hd, hd', ← odd_or]
    exact BitVec.or_comm ..
  have dn : d ≠ 0#64 := by
    rw [hd]
    exact odd_ne (by omega)
  ptx_call e [⟨-, v⟩] := DivLimb.on v 3 rfl (by rw [Defined.copy_length, l1]) dn
  ptx_call e [⟨-, v⟩] := Add.on v 0 rfl l2 (v.source 3 rfl (by decide) (by
    rw [Defined.div_limb_length, Defined.copy_length, l1]))
  ptx_call e v := Mul.on v 4 rfl (by rw [two, l3]) (v.front 1 rfl (by decide) (by
    show _ ≤ List.length _
    rw [two, l4]; omega)) (v.front 2 rfl (by decide) (by
    show _ ≤ List.length _
    rw [two, square_length]; omega))
  rw [hd] at v
  have next := Outer.inner (by omega) h3 two v
  clear v
  wp_branch
  all_goals rename_i z
  · exfalso
    wp_vals
    cases z
  · repeat wp_step
    unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨⟨⟨t0, w0, u0, p0⟩, t8, w8, u8, p8⟩, hq, rfl, hj, 0#64, (BitVec.add_zero _).symm,
      (BitVec.add_zero _).symm, (BitVec.sub_zero _).symm, ?_, next⟩, Nat.add_lt_add_left ?_ _⟩
    · show 0 < _
      omega
    · show (n + 0xfffffffffffffffe#64).toNat < n.toNat
      omega

theorem first_wp (X : HCtx) (K : Heap) (r a b terms n ret : W64) (regs : Defs)
    (e : X.specs = HeapCalls.specs (callees Lib.asif_m64_two_atanh.keep 0 [])
      (hcallees Lib.asif_m64_two_atanh.keep 0 cfgCallees))
    (pre : TwoAtanh.pre [r, a, b, terms, n] K) :
    first.wpH X (MeetsH cfg heads X.base call (TwoAtanh.post [r, a, b, terms, n] K)
      (Inv [r, a, b, terms, n] K)) K (Defs.start regs ret spec.args [r, a, b, terms, n]) := by
  obtain ⟨ar, h3, hn, ht, hb⟩ := pre
  have two := minus_two (n := n) (by omega)
  have n0 : 0 < n.toNat := by omega
  have v := (Blocks.start K).borrow ar n0 (by simp)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  dsimp only [spec, HSpecs.asif_m64_two_atanh, HSpec.on, Calls64.asif_m64_two_atanh, Spec.of]
  repeat wp_step
  ptx_new e v t t0 t8 := limbs_on v n0
  ptx_new e v w w0 w8 := limbs_on v n0
  ptx_new e v u u0 u8 := limbs_on v n0
  rename_i m hm
  have hm : m.toNat = 2*(n.toNat-2) := by
    rw [hm, Limb.shl_one, BitVec.toNat_add, two]
    omega
  refine Prog.call1 e rfl [m] ?_ (limbs_on v (by omega)) fun p K' g => ?_
  · simp only [List.map_cons, List.map_nil]
    wp_defs
  obtain ⟨p0, p8, v⟩ := g
  ln_list v
  rw [hm] at v
  have ⟨rt, rw, rp⟩ := room v
  rw [Blocks.limbs_len] at rt rw rp
  have ⟨al, v'⟩ := v.store 1 rfl (j := n.toNat-2) (by
    show _ < List.length _
    rw [Blocks.limbs_len]; omega) (2#64*a)
  clear v
  have at_ {x : W64} (h : x.toNat + 8*n.toNat ≤ 2^64) :
      (Bi.add.eval x (Bi.shl.eval n 3#64) + 0xfffffffffffffff0#64).toNat =
        x.toNat + 8*(n.toNat-2) := LnSide.second_at (t := x) h3 h
  ptx_gate (by rw [at_ rt]; omega)
  refine Prog.put_at (t.toNat + 8*(n.toNat-2)) (2#64*a) ?_ ?_ al ?_
  · wp_vals
    exact at_ rt
  · wp_vals
    rw [Limb.shl_one]
    exact (BitVec.two_mul (x := a)).symm
  ln_list v'
  repeat wp_step
  ptx_call e [⟨-, v⟩] := DivLimb.on v' 1 rfl (by ln_len) hb
  clear v'
  have ⟨al, v'⟩ := v.store 2 rfl (j := n.toNat-2) (by
    show _ < List.length _
    rw [Blocks.limbs_len]; omega) a
  clear v
  ptx_gate (by rw [at_ rw]; omega)
  refine Prog.put_at (w.toNat + 8*(n.toNat-2)) a ?_ ?_ al ?_
  · wp_vals
    exact at_ rw
  · rfl
  ln_list v'
  repeat wp_step
  ptx_call e [⟨-, v⟩] := DivLimb.on v' 2 rfl (by ln_len) hb
  ptx_call e [⟨-, v⟩] := MulLimb.on v 2 rfl (by ln_len)
  ptx_call e [⟨-, v⟩] := DivLimb.on v 2 rfl (by ln_len) hb
  wp_branch
  all_goals rename_i z
  · wp_vals
    have z := LnSide.eq_iff.1 z
    repeat wp_step
    ptx_call e v := Free.on v 1 rfl t0
    ptx_call e v := Free.on v 1 rfl w0
    ptx_call e v := Free.on v 1 rfl u0
    ptx_call e v := Free.on v 1 rfl p0
    subst hQ
    exact MeetsH.back rfl ⟨[], rfl, trivial, done (j := 0) (z ▸ rfl) v⟩
  · wp_vals
    have z := LnSide.ne_iff.1 z
    repeat wp_step
    unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨⟨t0, w0, u0, p0⟩, t8, w8, u8, p8⟩, ?_, ?_, ?_, v⟩
    · rw [show Bi.add.eval (Bi.shl.eval n 3#64) p = p + Bi.shl.eval n 3#64 from
        BitVec.add_comm ..]
      exact high_at h3 (by omega) rp
    · refine LnTerm.eq_other fun e => ?_
      have e := congrArg BitVec.toNat e
      rw [two] at e
      have : (0#64 : W64).toNat = 0 := rfl
      omega
    · show 0 < _
      exact Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)

/-- The text of `asif_m64_two_atanh` keeps its contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (div_limb : HFulfils W Lib.asif_m64_div_limb HSpecs.asif_m64_div_limb)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (copy : HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (mul : HFulfils W Lib.asif_m64_mul HSpecs.asif_m64_mul)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_two_atanh HSpecs.asif_m64_two_atanh := by
  ptx_heap_start asif_m64_two_atanh [] Inv left
  · intro X K args regs ret _ _ e hl p
    match args, hl with
    | [r, a, b, terms, n], _ => exact first_wp X K r a b terms n ret regs e p.1
  · intro X h K args regs ret _ _ e hl p d hd vs hv inv
    match args, hl with
    | [r, a, b, terms, n], _ =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact term_wp X h K r a b terms n ret regs vs e hv p.2.1 p.1 inv
      · cases List.mem_singleton.1 hd
        exact limb_wp X h K r a b terms n ret regs vs e hv p.1 inv

end TwoAtanh

end AsIf.GPU.PTX64.Machine64
