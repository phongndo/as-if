import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_whole` keeps the contract `Whole`**: it writes zeros to an array and
`c` to its last limb, and changes nothing else.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

set_option maxRecDepth 100000

-- The address and the number of steps to do.
ptx_heap_lift asif_m64_whole [(0x8, {
    vars := [(152, .word, 64), (156, .word, 64)]
    regs := [(64, .node 64), (132, .node 0), (136, .node 8), (140, .node 16),
      (475, .node 65)] })]

namespace Whole

open Progs.asif_m64_whole

abbrev spec : HSpec := HSpecs.asif_m64_whole
abbrev call : Call := Lib.asif_m64_whole.hcall spec

/-- The address of the last limb. -/
theorem end8 {r : W64} (h : r.toNat % 8 = 0) (n : W64) :
    (Bi.add.eval r (Bi.shl.eval n 3#64) + 18446744073709551608#64).toNat % 8 = 0 :=
  aligned_add (k := 3) (aligned_add (k := 3) h (aligned_shl (n := 3) rfl)) rfl

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, _, n], [d, m] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧ m = n - i ∧
      K = h.fill 8 r.toNat (zeros (h.words 8 r.toNat n.toNat) i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r c n ret : W64) (regs : Defs)
    (p : Whole.pre [r, c, n] h) :
    first.wpH X (MeetsH cfg heads X.base call (Whole.post [r, c, n] h) (Inv [r, c, n] h)) h
      (Defs.start regs ret spec.args [r, c, n]) := by
  have s := whole_fills
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold first
  repeat wp_step
  wp_branch
  · exfalso
    have e : n = 0#64 := by
      rename_i z
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
    exact absurd p.2 (Nat.lt_irrefl 0)
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.sub_zero n).symm, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r c n ret d m : W64) (regs : Defs)
    (p : spec.pre [r, c, n] h) (inv : Inv [r, c, n] h 8 [d, m] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Whole.post [r, c, n] h) fun off us K' =>
        Inv [r, c, n] h off us K' ∧
          left [r, c, n] h off us K' < left [r, c, n] h 8 [d, m] K) K
      ((Defs.start regs ret spec.args [r, c, n]).loop 128 [d, m]) := by
  obtain ⟨i, lt, rfl, rfl, rfl⟩ := inv
  obtain ⟨⟨pr, pos⟩, r8, -⟩ := p
  have s := whole_fills
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body1
  ptx_gate (at_limb r8 i)
  refine Prog.put_at (r.toNat + 8*i.toNat) 0#64 ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · rfl
  rw [s.store lt rfl]
  repeat wp_step
  wp_branch
  · rename_i z
    have e := last lt (x86_end.1 (by wp_vals; exact z))
    ptx_gate (end8 r8 n)
    refine Prog.put_at (r.toNat + 8*(n.toNat - 1)) c ?_ rfl (pr.get (by omega)) ?_
    · wp_vals
      exact end_at pr.room pos
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [Limb.store_same (s.len _) (by omega), whole_run, e]
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨i + 1#64, more lt (x86_on.1 z), Limb.mul_next r i, Limb.sub_next n i,
      by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩

end Whole

/-- **The PTX text of `asif_m64_whole` is right.** -/
theorem whole {W : World} : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole := by
  ptx_heap_start asif_m64_whole [] Whole.Inv Whole.left
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [r, c, n], _ => exact Whole.first_wp X K r c n ret regs p.1
  · intro X h K args regs ret _ _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, c, n], _, [d, m], _ => exact Whole.body_wp X h K r c n ret d m regs p inv

end AsIf.GPU.PTX64.Machine64
