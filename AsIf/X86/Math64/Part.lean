import AsIf.X86.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_part` in the x86-64 image keep the contract `Part`: for two arrays that do
not meet, the code copies `n` limbs of `a` from limb `low` on, and changes nothing else.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Part

set_option maxRecDepth 100000

abbrev call : Call := (Part.callee Calls64.asif_m64_part).call

/-- The registers at the loop: the index in `rdx` and the address of limb `low` in `rax`. -/
def head : Head where
  vars := [(2, .word, 64), (0, .word, 64)]
  regs := [(1, .node 1), (7, .node 7), (4, .node 4)] ++
    X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x174b, head)]
abbrev cfg : Cfg := X64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x174b (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, low, n], [i, q] => i.toNat < n.toNat ∧ q = origin a low ∧ K = h.fill 8 r.toNat
      (taken (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat (low.toNat + n.toNat))
        low.toNat i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 3 0).toNat - (vs.getD 0 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r a low n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Part.post [r, a, low, n] h) (Inv [r, a, low, n] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)] [r, a, low, n]) := by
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
    exact ⟨Limb.zero_not.1 z, rfl, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a low n ret i q : W64) (regs : Defs)
    (p : Part.pre [r, a, low, n] h) (inv : Inv [r, a, low, n] h 0x174b [i, q] K) :
    body.wpH X (MeetsH cfg heads X.base call (Part.post [r, a, low, n] h) fun off us K' =>
        Inv [r, a, low, n] h off us K' ∧
          left [r, a, low, n] h off us K' < left [r, a, low, n] h 0x174b [i, q] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)] [r, a, low, n]).loop
        128 [i, q]) := by
  obtain ⟨lt, rfl, rfl⟩ := inv
  obtain ⟨pr, pa, o⟩ := p
  have s := part_fills (low := low.toNat)
    (a := h.words 8 a.toNat (low.toNat + n.toNat))
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  have la := Nat.add_lt_add_left lt low.toNat
  repeat wp_step
  refine Prog.peek_at (a.toNat + 8*(low.toNat + i.toNat)) ?_ (pa.get la) fun x hx => ?_
  · wp_vals
    exact (congrArg (fun x => (origin a low + x).toNat) (shl_three i)).trans (part_at pa.room la)
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat) (x) ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit pr lt)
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
    exact ⟨⟨more lt (Limb.x86_more.1 z), rfl, by rw [Limb.succ (n := n) lt]⟩, left_up lt⟩
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    wp_vals
    rw [part_run, last lt (Limb.x86_last.1 z)]

end Part

/-- **The machine code of `asif_m64_part` is right.** -/
theorem part (E : Env) (Ab : State → Prop) :
    X64.HFn E Ab (Machine.Part.callee Calls64.asif_m64_part) := by
  refine X64.hfn_cut (l := []) (hs := []) (H := Part.heads) (q := fun _ => Part.body)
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
    | [r, a, low, n], _, [i, q], _ =>
      exact Part.body_wp X h K r a low n ret i q regs p inv
