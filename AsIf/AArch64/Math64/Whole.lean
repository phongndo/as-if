import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_whole` in the AArch64 image keep the contract `Whole`: the code writes zeros
and then `c` to the last limb. The array has a limb, and may end at the end of the address space.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Whole

set_option maxRecDepth 100000

abbrev call : Call := (Whole.callee Calls64.asif_m64_whole).call

/-- The registers at the loop: the address of the next limb in `x8` and the number of steps to do in
`x9`. -/
def head : Head where
  vars := [(8, .word, 64), (9, .word, 64)]
  regs := [(0, .node 0), (1, .node 1), (2, .node 2), (30, .node 30), (31, .node 31)] ++
    A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x251c, head)]
abbrev cfg : Cfg := A64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x251c (head.state cfg)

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
      (Defs.start regs ret [(0, .word), (1, .word), (2, .word)] [r, c, n]) := by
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
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.sub_zero n).symm, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r c n ret d m : W64) (regs : Defs)
    (p : Whole.pre [r, c, n] h) (inv : Inv [r, c, n] h 0x251c [d, m] K) :
    body.wpH X (MeetsH cfg heads X.base call (Whole.post [r, c, n] h) fun off us K' =>
        Inv [r, c, n] h off us K' ∧
          left [r, c, n] h off us K' < left [r, c, n] h 0x251c [d, m] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word)] [r, c, n]).loop 128 [d, m]) := by
  obtain ⟨i, lt, rfl, rfl, rfl⟩ := inv
  obtain ⟨pr, pos⟩ := p
  have s := whole_fills
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat) (0#64) ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · rfl
  rw [s.store lt rfl]
  repeat wp_step
  wp_branch
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨i + 1#64, more lt (Limb.arm_more.1 z), Limb.mul_next r i, Limb.sub_next n i,
      by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩
  · rename_i z
    have e := last lt (Limb.arm_last.1 (by wp_vals; exact z))
    repeat wp_step
    refine Prog.put_at (r.toNat + 8*(n.toNat - 1)) c ?_ rfl (pr.get (by omega)) ?_
    · wp_vals
      exact end_at pr.room pos
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [Limb.store_same (s.len _) (by omega), whole_run, e]

end Whole

/-- **The machine code of `asif_m64_whole` is right.** -/
theorem whole (E : Env) (Ab : State → Prop) :
    A64.HFn E Ab (Machine.Whole.callee Calls64.asif_m64_whole) := by
  refine A64.hfn_cut (l := []) (hs := []) (H := Whole.heads) (q := fun _ => Whole.body)
    Nat.lt_wfRel.wf Whole.Inv Whole.left Whole.first.eq (by decide +kernel) ?_ rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨Whole.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [r, c, n], _ => exact Whole.first_wp X K r c n ret regs p
  · intro X h K args regs ret _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, c, n], _, [d, m], _ =>
      exact Whole.body_wp X h K r c n ret d m regs p inv
