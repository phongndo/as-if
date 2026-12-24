import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_copy` keeps the contract `Copy`**: for two arrays that do not meet, it
copies the limbs of one to the other and changes nothing else.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

set_option maxRecDepth 100000

-- The two addresses and the number of steps to do.
ptx_heap_lift asif_m64_copy [(0x6, {
    vars := [(136, .word, 64), (140, .word, 64), (144, .word, 64)]
    regs := [(64, .node 64), (475, .node 65)] })]

namespace Copy

open Progs.asif_m64_copy

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, n], [e, d, m] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧
      e = a + 8#64 * i ∧ m = n - i ∧ K = h.fill 8 r.toNat
        (copied (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

abbrev spec : HSpec := HSpecs.asif_m64_copy
abbrev call : Call := Lib.asif_m64_copy.hcall spec

theorem first_wp (X : HCtx) (h : Heap) (r a n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Copy.post [r, a, n] h) (Inv [r, a, n] h)) h
      (Defs.start regs ret spec.args [r, a, n]) := by
  have s := copy_fills (a := h.words 8 a.toNat n.toNat)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold first
  repeat wp_step
  wp_branch
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    have e : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
    exact s.start
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero a).symm,
      (BitVec.sub_zero n).symm, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a n ret d e m : W64) (regs : Defs)
    (p : spec.pre [r, a, n] h) (inv : Inv [r, a, n] h 6 [e, d, m] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Copy.post [r, a, n] h) fun off us K' =>
        Inv [r, a, n] h off us K' ∧
          left [r, a, n] h off us K' < left [r, a, n] h 6 [e, d, m] K) K
      ((Defs.start regs ret spec.args [r, a, n]).loop 128 [e, d, m]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl⟩ := inv
  obtain ⟨⟨pr, pa, o⟩, r8, a8, -⟩ := p
  have s := copy_fills (a := h.words 8 a.toNat n.toNat)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body1
  ptx_gate (at_limb a8 i)
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ (pa.get lt) fun x hx => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pa lt)
  ptx_gate (at_limb r8 i)
  refine Prog.put_at (r.toNat + 8*i.toNat) x ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · rfl
  rw [s.store lt (hx.trans (s.other o lt))]
  clear hx
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    wp_vals
    rw [copy_run, last lt (x86_end.1 z)]
  · refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨i + 1#64, more lt (x86_on.1 z), Limb.mul_next r i, Limb.mul_next a i,
      Limb.sub_next n i, by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩

end Copy

/-- **The PTX text of `asif_m64_copy` is right.** -/
theorem copy {W : World} : HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy := by
  ptx_heap_start asif_m64_copy [] Copy.Inv Copy.left
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, a, n], _ => exact Copy.first_wp X K r a n ret regs
  · intro X h K args regs ret _ _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, n], _, [e, d, m], _ => exact Copy.body_wp X h K r a n ret d e m regs p inv

end AsIf.GPU.PTX64.Machine64
