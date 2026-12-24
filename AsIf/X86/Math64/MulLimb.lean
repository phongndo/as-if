import AsIf.X86.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_mul_limb` in the x86-64 image keep the contract `MulLimb`: the code
multiplies the number in `r` by `c`, limb by limb, and returns the carry.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace MulLimb

set_option maxRecDepth 100000

abbrev call : Call := (MulLimb.callee Calls64.asif_m64_mul_limb).call

/-- The registers at the loop: the index in `rcx` and the carry in `r8`. -/
def head : Head where
  vars := [(1, .word, 64), (8, .word, 64)]
  regs := [(2, .node 2), (6, .node 6), (7, .node 7), (4, .node 4)] ++
    X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x158a, head)]
abbrev cfg : Cfg := X64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x158a (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, c], [i, k] => i.toNat < n.toNat ∧ k = (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2 ∧
      K = h.fill 8 r.toNat (scaled (h.words 8 r.toNat n.toNat) c i.toNat).1
  | _, _ => False

/-- The number of steps to do. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 1 0).toNat - (vs.getD 0 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r n c ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (MulLimb.post [r, n, c] h) (Inv [r, n, c] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word)] [r, n, c]) := by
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
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨Limb.zero_not.1 z, rfl, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r n c ret i k : W64) (regs : Defs)
    (p : MulLimb.pre [r, n, c] h) (inv : Inv [r, n, c] h 0x158a [i, k] K) :
    body.wpH X (MeetsH cfg heads X.base call (MulLimb.post [r, n, c] h) fun off us K' =>
        Inv [r, n, c] h off us K' ∧
          left [r, n, c] h off us K' < left [r, n, c] h 0x158a [i, k] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word)] [r, n, c]).loop 128 [i, k]) := by
  obtain ⟨lt, rfl, rfl⟩ := inv
  have pr : h.Array 8 r.toNat n.toNat true := p
  have s := mul_limb_fills (c := c)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ (pr.read.get lt) fun x hx => ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit pr lt)
  rw [s.same pr lt] at hx
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat)
    ((product x c (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2).setWidth 64)
    ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit pr lt)
  · wp_vals
    exact (product_low _ _ _).symm
  rw [s.store lt (by rw [hx])]
  have next : (scaled (h.words 8 r.toNat n.toNat) c (i.toNat + 1)).2 =
      (product x c (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2 >>> 64).setWidth 64 := by
    rw [hx]; rfl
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
    exact ⟨⟨more lt (Limb.x86_more.1 z), (product_high _ _ _).symm.trans
      (next.symm.trans (by rw [Limb.succ (n := n) lt])), by rw [Limb.succ (n := n) lt]⟩, left_up lt⟩
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact mul_limb_post (last lt (Limb.x86_last.1 z))
      ((product_high _ _ _).symm.trans next.symm) rfl

end MulLimb

/-- **The machine code of `asif_m64_mul_limb` is right.** -/
theorem mul_limb (E : Env) (Ab : State → Prop) :
    X64.HFn E Ab (Machine.MulLimb.callee Calls64.asif_m64_mul_limb) := by
  refine X64.hfn_cut (l := []) (hs := []) (H := MulLimb.heads) (q := fun _ => MulLimb.body)
    Nat.lt_wfRel.wf MulLimb.Inv MulLimb.left MulLimb.first.eq (by decide +kernel) ?_ rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨MulLimb.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl _
    match args, hl with
    | [r, n, c], _ => exact MulLimb.first_wp X K r n c ret regs
  · intro X h K args regs ret _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, n, c], _, [i, k], _ =>
      exact MulLimb.body_wp X h K r n c ret i k regs p inv
