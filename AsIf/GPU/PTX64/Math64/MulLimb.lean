import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_mul_limb` keeps the contract `MulLimb`**: it multiplies the limbs of
an array by `c`, returns the carry, and changes nothing else.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

set_option maxRecDepth 100000

-- The address, the number of steps to do and the carry.
ptx_heap_lift asif_m64_mul_limb [(0x8, {
    vars := [(152, .word, 64), (156, .word, 64), (160, .word, 64)]
    regs := [(64, .node 64), (132, .node 16), (475, .node 65)] })]

namespace MulLimb

open Progs.asif_m64_mul_limb

abbrev spec : HSpec := HSpecs.asif_m64_mul_limb
abbrev call : Call := Lib.asif_m64_mul_limb.hcall spec

/-- `mul.hi`, `add.cc` and `addc`. -/
theorem carry (x c k : W64) : Bi.add.eval (Bi.mulhu.eval x c)
      (Tr.carry.eval (Bi.mul.eval x c) k 0#64) = (product x c k >>> 64).setWidth 64 := by
  rw [product_comm, product_high]

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, c], [d, m, k] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧ m = n - i ∧
      k = (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2 ∧
      K = h.fill 8 r.toNat (scaled (h.words 8 r.toNat n.toNat) c i.toNat).1
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r n c ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (MulLimb.post [r, n, c] h) (Inv [r, n, c] h)) h
      (Defs.start regs ret spec.args [r, n, c]) := by
  have s := mul_limb_fills (c := c)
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
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.sub_zero n).symm,
      rfl, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r n c ret d m k : W64) (regs : Defs)
    (p : spec.pre [r, n, c] h) (inv : Inv [r, n, c] h 8 [d, m, k] K) :
    body1.wpH X (MeetsH cfg heads X.base call (MulLimb.post [r, n, c] h) fun off us K' =>
        Inv [r, n, c] h off us K' ∧
          left [r, n, c] h off us K' < left [r, n, c] h 8 [d, m, k] K) K
      ((Defs.start regs ret spec.args [r, n, c]).loop 128 [d, m, k]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl⟩ := inv
  obtain ⟨p, r8, -⟩ := p
  have pr : h.Array 8 r.toNat n.toNat true := p
  have s := mul_limb_fills (c := c)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body1
  ptx_gate (at_limb r8 i)
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ (pr.read.get lt) fun x hx => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  rw [s.same pr lt] at hx
  ptx_gate (at_limb r8 i)
  refine Prog.put_at (r.toNat + 8*i.toNat)
    ((product x c (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2).setWidth 64)
    ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · wp_vals
    exact (product_low c _ _).symm.trans (by rw [product_comm])
  rw [s.store lt (by rw [hx])]
  have next : (scaled (h.words 8 r.toNat n.toNat) c (i.toNat + 1)).2 =
      (product x c (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2 >>> 64).setWidth 64 := by
    rw [hx]; rfl
  clear hx
  repeat wp_step
  wp_branch
  · rename_i z
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact mul_limb_post (last lt (x86_end.1 z)) ((carry _ _ _).trans next.symm) rfl
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨i + 1#64, more lt (x86_on.1 z), Limb.mul_next r i, Limb.sub_next n i,
      (carry _ _ _).trans (next.symm.trans (by rw [Limb.succ (n := n) lt])),
      by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩

end MulLimb

/-- **The PTX text of `asif_m64_mul_limb` is right.** -/
theorem mul_limb {W : World} : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb := by
  ptx_heap_start asif_m64_mul_limb [] MulLimb.Inv MulLimb.left
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, n, c], _ => exact MulLimb.first_wp X K r n c ret regs
  · intro X h K args regs ret _ _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, n, c], _, [d, m, k], _ => exact MulLimb.body_wp X h K r n c ret d m k regs p inv

end AsIf.GPU.PTX64.Machine64
