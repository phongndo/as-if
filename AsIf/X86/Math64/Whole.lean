import AsIf.X86.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_whole` in the x86-64 image keep the contract `Whole`: the code writes zeros
and then `c` to the last limb. The array has a limb, and may end at the end of the address space.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Whole

set_option maxRecDepth 100000

abbrev call : Call := (Whole.callee Calls64.asif_m64_whole).call

/-- The registers at the loop: the index in `rax`. -/
def head : Head where
  vars := [(0, .word, 64)]
  regs := [(2, .node 2), (6, .node 6), (7, .node 7), (4, .node 4)] ++
    X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x1767, head)]
abbrev cfg : Cfg := X64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x1767 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, _, n], [i] => i.toNat < n.toNat ∧
      K = h.fill 8 r.toNat (zeros (h.words 8 r.toNat n.toNat) i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 2 0).toNat - (vs.getD 0 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r c n ret : W64) (regs : Defs)
    (p : Whole.pre [r, c, n] h) :
    first.wpH X (MeetsH cfg heads X.base call (Whole.post [r, c, n] h) (Inv [r, c, n] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word)] [r, c, n]) := by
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
    exact ⟨Limb.zero_not.1 z, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r c n ret i : W64) (regs : Defs)
    (p : Whole.pre [r, c, n] h) (inv : Inv [r, c, n] h 0x1767 [i] K) :
    body.wpH X (MeetsH cfg heads X.base call (Whole.post [r, c, n] h) fun off us K' =>
        Inv [r, c, n] h off us K' ∧
          left [r, c, n] h off us K' < left [r, c, n] h 0x1767 [i] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word)] [r, c, n]).loop 128 [i]) := by
  obtain ⟨lt, rfl⟩ := inv
  obtain ⟨pr, pos⟩ := p
  have s := whole_fills
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat) (0#64) ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit pr lt)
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
    exact ⟨⟨more lt (Limb.x86_more.1 z), by rw [Limb.succ (n := n) lt]⟩, left_up lt⟩
  · rename_i z
    have e := last lt (Limb.x86_last.1 (by wp_vals; exact z))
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
    X64.HFn E Ab (Machine.Whole.callee Calls64.asif_m64_whole) := by
  refine X64.hfn_cut (l := []) (hs := []) (H := Whole.heads) (q := fun _ => Whole.body)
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
    | [r, c, n], _, [i], _ =>
      exact Whole.body_wp X h K r c n ret i regs p inv
