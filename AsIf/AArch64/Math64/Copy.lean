import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_copy` in the AArch64 image keep the contract `Copy`: for two arrays that do
not meet, the code copies the limbs of one to the other and changes nothing else.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Copy

set_option maxRecDepth 100000

abbrev call : Call := (Copy.callee Calls64.asif_m64_copy).call

/-- The registers at the loop: the addresses of the next limbs in `x0` and `x1`, and the number of
steps to do in `x2`. -/
def head : Head where
  vars := [(0, .word, 64), (1, .word, 64), (2, .word, 64)]
  regs := [(30, .node 30), (31, .node 31)] ++
    A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x2308, head)]
abbrev cfg : Cfg := A64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x2308 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, n], [d, e, m] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧
      e = a + 8#64 * i ∧ m = n - i ∧ K = h.fill 8 r.toNat
        (copied (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r a n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Copy.post [r, a, n] h) (Inv [r, a, n] h)) h
      (Defs.start regs ret [(0, .word), (1, .word), (2, .word)] [r, a, n]) := by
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
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero a).symm,
      (BitVec.sub_zero n).symm, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a n ret d e m : W64) (regs : Defs)
    (p : Copy.pre [r, a, n] h) (inv : Inv [r, a, n] h 0x2308 [d, e, m] K) :
    body.wpH X (MeetsH cfg heads X.base call (Copy.post [r, a, n] h) fun off us K' =>
        Inv [r, a, n] h off us K' ∧
          left [r, a, n] h off us K' < left [r, a, n] h 0x2308 [d, e, m] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word)] [r, a, n]).loop 128
        [d, e, m]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl⟩ := inv
  obtain ⟨pr, pa, o⟩ := p
  have s := copy_fills (a := h.words 8 a.toNat n.toNat)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  repeat wp_step
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ (pa.get lt) fun x hx => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pa lt)
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat) (x) ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · rfl
  rw [s.store lt (hx.trans (s.other o lt))]
  clear hx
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
    exact ⟨⟨i + 1#64, more lt (Limb.arm_more.1 z), Limb.mul_next r i, Limb.mul_next a i,
      Limb.sub_next n i, by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    wp_vals
    rw [copy_run, last lt (Limb.arm_last.1 z)]

end Copy

/-- **The machine code of `asif_m64_copy` is right.** -/
theorem copy (E : Env) (Ab : State → Prop) :
    A64.HFn E Ab (Machine.Copy.callee Calls64.asif_m64_copy) := by
  refine A64.hfn_cut (l := []) (hs := []) (H := Copy.heads) (q := fun _ => Copy.body)
    Nat.lt_wfRel.wf Copy.Inv Copy.left Copy.first.eq (by decide +kernel) ?_ rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨Copy.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl _
    match args, hl with
    | [r, a, n], _ => exact Copy.first_wp X K r a n ret regs
  · intro X h K args regs ret _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, n], _, [d, e, m], _ =>
      exact Copy.body_wp X h K r a n ret d e m regs p inv
