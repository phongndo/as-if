import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_mul_limb` in the AArch64 image keep the contract `MulLimb`: the code
multiplies the number in `r` by `c`, limb by limb, and returns the carry.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace MulLimb

set_option maxRecDepth 100000

abbrev call : Call := (MulLimb.callee Calls64.asif_m64_mul_limb).call

/-- The registers at the loop: the address of the next limb in `x0`, the number of steps to do in
`x1` and the carry in `x8`. -/
def head : Head where
  vars := [(0, .word, 64), (1, .word, 64), (8, .word, 64)]
  regs := [(2, .node 2), (30, .node 30), (31, .node 31)] ++
    A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x2324, head)]
abbrev cfg : Cfg := A64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x2324 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, c], [d, m, k] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧ m = n - i ∧
      k = (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2 ∧
      K = h.fill 8 r.toNat (scaled (h.words 8 r.toNat n.toNat) c i.toNat).1
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r n c ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (MulLimb.post [r, n, c] h) (Inv [r, n, c] h)) h
      (Defs.start regs ret [(0, .word), (1, .word), (2, .word)] [r, n, c]) := by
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
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.sub_zero n).symm,
      rfl, s.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r n c ret d m k : W64) (regs : Defs)
    (p : MulLimb.pre [r, n, c] h) (inv : Inv [r, n, c] h 0x2324 [d, m, k] K) :
    body.wpH X (MeetsH cfg heads X.base call (MulLimb.post [r, n, c] h) fun off us K' =>
        Inv [r, n, c] h off us K' ∧
          left [r, n, c] h off us K' < left [r, n, c] h 0x2324 [d, m, k] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word)] [r, n, c]).loop 128
        [d, m, k]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl⟩ := inv
  have pr : h.Array 8 r.toNat n.toNat true := p
  have s := mul_limb_fills (c := c)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ (pr.read.get lt) fun x hx => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  rw [s.same pr lt] at hx
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat)
    ((product x c (scaled (h.words 8 r.toNat n.toNat) c i.toNat).2).setWidth 64)
    ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · wp_vals
    exact (product_low c _ _).symm.trans (by rw [product_comm])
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
    exact ⟨⟨i + 1#64, more lt (Limb.arm_more.1 z), Limb.mul_next r i, Limb.sub_next n i,
      (arm_carry _ _ _).symm.trans
        (next.symm.trans (by rw [Limb.succ (n := n) lt])),
      by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact mul_limb_post (last lt (Limb.arm_last.1 z)) ((arm_carry _ _ _).symm.trans next.symm) rfl

end MulLimb

/-- **The machine code of `asif_m64_mul_limb` is right.** -/
theorem mul_limb (E : Env) (Ab : State → Prop) :
    A64.HFn E Ab (Machine.MulLimb.callee Calls64.asif_m64_mul_limb) := by
  refine A64.hfn_cut (l := []) (hs := []) (H := MulLimb.heads) (q := fun _ => MulLimb.body)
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
    | [r, n, c], _, [d, m, k], _ =>
      exact MulLimb.body_wp X h K r n c ret d m k regs p inv
