import AsIf.X86.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_sub` in the x86-64 image keep the contract `Sub`: for two arrays that do
not meet, the code subtracts one number from the other and returns the borrow.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Sub

set_option maxRecDepth 100000

abbrev call : Call := (Sub.callee Calls64.asif_m64_sub).call

/-- The registers at the loop: the index in `rcx` and the borrow in `rax`. -/
def head : Head where
  vars := [(1, .word, 64), (0, .word, 64)]
  regs := [(2, .node 2), (6, .node 6), (7, .node 7), (4, .node 4)] ++
    X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x1649, head)]
abbrev cfg : Cfg := X64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x1649 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, n], [i, b] => i.toNat < n.toNat ∧
      b = (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i.toNat).2 ∧
      K = h.fill 8 r.toNat
        (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i.toNat).1
  | _, _ => False

/-- The number of steps to do. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 2 0).toNat - (vs.getD 0 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r a n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Sub.post [r, a, n] h) (Inv [r, a, n] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word)] [r, a, n]) := by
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
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨Limb.zero_not.1 z, rfl, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a n ret i b : W64) (regs : Defs)
    (p : Sub.pre [r, a, n] h) (inv : Inv [r, a, n] h 0x1649 [i, b] K) :
    body.wpH X (MeetsH cfg heads X.base call (Sub.post [r, a, n] h) fun off us K' =>
        Inv [r, a, n] h off us K' ∧
          left [r, a, n] h off us K' < left [r, a, n] h 0x1649 [i, b] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word)] [r, a, n]).loop 128 [i, b]) := by
  obtain ⟨lt, rfl, rfl⟩ := inv
  obtain ⟨pr, pa, o⟩ := p
  have s := sub_fills (a := h.words 8 a.toNat n.toNat)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  repeat wp_step
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ (pa.get lt) fun y hy => ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit pa lt)
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ (pr.read.get lt) fun x hx => ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit pr lt)
  rw [s.other o lt] at hy
  rw [s.same pr lt] at hx
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat)
    ((difference x y (lowered (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat)
      i.toNat).2).setWidth 64)
    ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit pr lt)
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
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨more lt (Limb.x86_more.1 z), (x86_borrow _ _ _).trans
      (next.symm.trans (by rw [Limb.succ (n := n) lt])), by rw [Limb.succ (n := n) lt]⟩, left_up lt⟩
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact sub_post (last lt (Limb.x86_last.1 z)) ((x86_borrow _ _ _).trans next.symm) rfl

end Sub

/-- **The machine code of `asif_m64_sub` is right.** -/
theorem sub (E : Env) (Ab : State → Prop) :
    X64.HFn E Ab (Machine.Sub.callee Calls64.asif_m64_sub) := by
  refine X64.hfn_cut (l := []) (hs := []) (H := Sub.heads) (q := fun _ => Sub.body)
    Nat.lt_wfRel.wf Sub.Inv Sub.left Sub.first.eq (by decide +kernel) ?_ rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨Sub.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl _
    match args, hl with
    | [r, a, n], _ => exact Sub.first_wp X K r a n ret regs
  · intro X h K args regs ret _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, n], _, [i, b], _ =>
      exact Sub.body_wp X h K r a n ret i b regs p inv
