import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_part` in the AArch64 image keep the contract `Part`: for two arrays that do
not meet, the code copies `n` limbs of `a` from limb `low` on, and changes nothing else.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Part

set_option maxRecDepth 100000

abbrev call : Call := (Part.callee Calls64.asif_m64_part).call

/-- The registers at the loop: the addresses of the next limbs in `x0` and `x8`, and the number of
steps to do in `x3`. -/
def head : Head where
  vars := [(0, .word, 64), (8, .word, 64), (3, .word, 64)]
  regs := [(30, .node 30), (31, .node 31)] ++
    A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x24fc, head)]
abbrev cfg : Cfg := A64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x24fc (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, low, n], [d, e, m] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧
      e = origin a low + 8#64 * i ∧ m = n - i ∧ K = h.fill 8 r.toNat
        (taken (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat (low.toNat + n.toNat))
          low.toNat i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r a low n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Part.post [r, a, low, n] h) (Inv [r, a, low, n] h)) h
      (Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word)] [r, a, low, n]) := by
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
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero _).symm,
      (BitVec.sub_zero n).symm, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a low n ret d e m : W64) (regs : Defs)
    (p : Part.pre [r, a, low, n] h) (inv : Inv [r, a, low, n] h 0x24fc [d, e, m] K) :
    body.wpH X (MeetsH cfg heads X.base call (Part.post [r, a, low, n] h) fun off us K' =>
        Inv [r, a, low, n] h off us K' ∧
          left [r, a, low, n] h off us K' < left [r, a, low, n] h 0x24fc [d, e, m] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word)] [r, a, low, n]).loop
        128 [d, e, m]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl⟩ := inv
  obtain ⟨pr, pa, o⟩ := p
  have s := part_fills (low := low.toNat)
    (a := h.words 8 a.toNat (low.toNat + n.toNat))
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  have la := Nat.add_lt_add_left lt low.toNat
  repeat wp_step
  refine Prog.peek_at (a.toNat + 8*(low.toNat + i.toNat)) ?_ (pa.get la) fun x hx => ?_
  · wp_vals
    exact part_at pa.room la
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat) (x) ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · rfl
  rw [s.store lt (hx.trans (s.other o la))]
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
    exact ⟨⟨i + 1#64, more lt (Limb.arm_more.1 z), Limb.mul_next r i, Limb.mul_next _ i,
      Limb.sub_next n i, by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    wp_vals
    rw [part_run, last lt (Limb.arm_last.1 z)]

end Part

/-- **The machine code of `asif_m64_part` is right.** -/
theorem part (E : Env) (Ab : State → Prop) :
    A64.HFn E Ab (Machine.Part.callee Calls64.asif_m64_part) := by
  refine A64.hfn_cut (l := []) (hs := []) (H := Part.heads) (q := fun _ => Part.body)
    Nat.lt_wfRel.wf Part.Inv Part.left Part.first.eq (by decide +kernel) ?_ rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨Part.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl _
    match args, hl with
    | [r, a, low, n], _ => exact Part.first_wp X K r a low n ret regs
  · intro X h K args regs ret _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, low, n], _, [d, e, m], _ =>
      exact Part.body_wp X h K r a low n ret d e m regs p inv
