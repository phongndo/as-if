import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_part` keeps the contract `Part`**: it copies `n` limbs of one array,
from limb `low` on, to another one that they do not meet, and changes nothing else.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

set_option maxRecDepth 100000

-- The two addresses and the number of steps to do.
ptx_heap_lift asif_m64_part [(0x9, {
    vars := [(148, .word, 64), (152, .word, 64), (156, .word, 64)]
    regs := [(64, .node 64), (475, .node 65)] })]

namespace Part

open Progs.asif_m64_part

abbrev spec : HSpec := HSpecs.asif_m64_part
abbrev call : Call := Lib.asif_m64_part.hcall spec

theorem origin8 {a : W64} (h : a.toNat % 8 = 0) (low : W64) : (origin a low).toNat % 8 = 0 :=
  aligned_add (k := 3) h (aligned_shl (n := 3) rfl)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, low, n], [e, d, m] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧
      e = origin a low + 8#64 * i ∧ m = n - i ∧ K = h.fill 8 r.toNat
        (LimbLoops.taken (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat (low.toNat + n.toNat))
          low.toNat i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r a low n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Part.post [r, a, low, n] h) (Inv [r, a, low, n] h)) h
      (Defs.start regs ret spec.args [r, a, low, n]) := by
  have s := part_fills (low := low.toNat)
    (a := h.words 8 a.toNat (low.toNat + n.toNat))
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
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero _).symm,
      (BitVec.sub_zero n).symm, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a low n ret e d m : W64) (regs : Defs)
    (p : spec.pre [r, a, low, n] h) (inv : Inv [r, a, low, n] h 9 [e, d, m] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Part.post [r, a, low, n] h) fun off us K' =>
        Inv [r, a, low, n] h off us K' ∧
          left [r, a, low, n] h off us K' < left [r, a, low, n] h 9 [e, d, m] K) K
      ((Defs.start regs ret spec.args [r, a, low, n]).loop 128 [e, d, m]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl⟩ := inv
  obtain ⟨⟨pr, pa, o⟩, r8, a8, -⟩ := p
  have s := part_fills (low := low.toNat)
    (a := h.words 8 a.toNat (low.toNat + n.toNat))
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  have la := Nat.add_lt_add_left lt low.toNat
  unfold body1
  ptx_gate (at_limb (origin8 a8 low) i)
  refine Prog.peek_at (a.toNat + 8*(low.toNat + i.toNat)) ?_ (pa.get la) fun x hx => ?_
  · wp_vals
    exact part_at pa.room la
  ptx_gate (at_limb r8 i)
  refine Prog.put_at (r.toNat + 8*i.toNat) x ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · rfl
  rw [s.store lt (hx.trans (s.other o la))]
  clear hx
  repeat wp_step
  wp_branch
  · rename_i z
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    wp_vals
    rw [part_run, last lt (x86_end.1 z)]
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨i + 1#64, more lt (x86_on.1 z), Limb.mul_next r i, Limb.mul_next _ i,
      Limb.sub_next n i, by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩

end Part

/-- **The PTX text of `asif_m64_part` is right.** -/
theorem part {W : World} : HFulfils W Lib.asif_m64_part HSpecs.asif_m64_part := by
  ptx_heap_start asif_m64_part [] Part.Inv Part.left
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, a, low, n], _ => exact Part.first_wp X K r a low n ret regs
  · intro X h K args regs ret _ _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, low, n], _, [e, d, m], _ => exact Part.body_wp X h K r a low n ret e d m regs p inv

end AsIf.GPU.PTX64.Machine64
