import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_sub` keeps the contract `Sub`**: for two arrays that do not meet, it
takes one from the other, returns the borrow, and changes nothing else.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

set_option maxRecDepth 100000

-- The two addresses, the number of steps to do and the borrow.
ptx_heap_lift asif_m64_sub [(0x9, {
    vars := [(160, .word, 64), (164, .word, 64), (168, .word, 64), (172, .word, 64)]
    regs := [(64, .node 64), (132, .const 0), (475, .node 65)] })]

namespace Sub

open Progs.asif_m64_sub

abbrev spec : HSpec := HSpecs.asif_m64_sub
abbrev call : Call := Lib.asif_m64_sub.hcall spec

theorem borrow_bit (x z : W64) : Tr.borrow.eval x z 0#64 = bit64 (BitVec.ult x z) := rfl

/-- `add.cc`, `addc.cc`, `sub.cc`, `subc.cc` and `and`. -/
theorem borrow (x y b : W64) : Bi.and.eval (Bi.sub.eval (Bi.sub.eval 0#64 (Tr.carry.eval b y 0#64))
      (Tr.borrow.eval x (Bi.add.eval b y) 0#64)) 1#64 =
    (difference x y b >>> 64).setWidth 64 &&& 1#64 := by
  rw [difference_high, LimbLoops.carry_bit, borrow_bit]
  show Bi.and.eval (Bi.sub.eval _ (bit64 (BitVec.ult x (b + y)))) _ = _
  cases decide (2^64 ≤ b.toNat + y.toNat) <;> cases BitVec.ult x (b + y) <;> rfl

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, n], [d, e, m, b] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧
      e = a + 8#64 * i ∧ m = n - i ∧
      b = (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i.toNat).2 ∧
      K = h.fill 8 r.toNat
        (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i.toNat).1
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r a n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Sub.post [r, a, n] h) (Inv [r, a, n] h)) h
      (Defs.start regs ret spec.args [r, a, n]) := by
  have s := sub_fills (a := h.words 8 a.toNat n.toNat)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold first
  repeat wp_step
  wp_branch
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[0], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    have e : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
    exact ⟨rfl, s.start⟩
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero a).symm,
      (BitVec.sub_zero n).symm, rfl, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a n ret d e m b : W64) (regs : Defs)
    (p : spec.pre [r, a, n] h) (inv : Inv [r, a, n] h 9 [d, e, m, b] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Sub.post [r, a, n] h) fun off us K' =>
        Inv [r, a, n] h off us K' ∧
          left [r, a, n] h off us K' < left [r, a, n] h 9 [d, e, m, b] K) K
      ((Defs.start regs ret spec.args [r, a, n]).loop 128 [d, e, m, b]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl, rfl⟩ := inv
  obtain ⟨⟨pr, pa, o⟩, r8, a8, -⟩ := p
  have s := sub_fills (a := h.words 8 a.toNat n.toNat)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body1
  ptx_gate (at_limb r8 i)
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ (pr.read.get lt) fun x hx => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  rw [s.same pr lt] at hx
  ptx_gate (at_limb a8 i)
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ (pa.get lt) fun y hy => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pa lt)
  rw [s.other o lt] at hy
  ptx_gate (at_limb r8 i)
  refine Prog.put_at (r.toNat + 8*i.toNat)
    ((difference x y (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat)
      i.toNat).2).setWidth 64)
    ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · wp_vals
    exact (difference_low _ _ _).symm
  rw [s.store lt (by rw [hx, hy])]
  have next : (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) (i.toNat + 1)).2 =
      (difference x y (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i.toNat).2
        >>> 64).setWidth 64 &&& 1#64 := by
    rw [hx, hy]; rfl
  clear hx hy
  repeat wp_step
  wp_branch
  · rename_i z
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact sub_post (last lt (x86_end.1 z)) ((borrow _ _ _).trans next.symm) rfl
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨i + 1#64, more lt (x86_on.1 z), Limb.mul_next r i, Limb.mul_next a i,
      Limb.sub_next n i, (borrow _ _ _).trans (next.symm.trans (by rw [Limb.succ (n := n) lt])),
      by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩

end Sub

/-- **The PTX text of `asif_m64_sub` is right.** -/
theorem sub {W : World} : HFulfils W Lib.asif_m64_sub HSpecs.asif_m64_sub := by
  ptx_heap_start asif_m64_sub [] Sub.Inv Sub.left
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, a, n], _ => exact Sub.first_wp X K r a n ret regs
  · intro X h K args regs ret _ _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, n], _, [d, e, m, b], _ => exact Sub.body_wp X h K r a n ret d e m b regs p inv

end AsIf.GPU.PTX64.Machine64
