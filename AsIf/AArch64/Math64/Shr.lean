import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.LimbLoops

/-!
The bytes of `asif_m64_shr` in the AArch64 image keep the contract `Shr`: the code shifts the number
in `r` down by any 32-bit amount. A step reads limbs above the one that it writes, or takes zeros
after the end of the array.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Shr

set_option maxRecDepth 100000

abbrev call : Call := (Shr.callee Calls64.asif_m64_shr).call

/-- The registers at the loop: the address of the next limb in `x0`, the number of the limb to read
in `x8`, the number of steps to do in `x12`, the amount in `w9`, eight times the number of whole
limbs in the shift in `x10`, and the complement of the amount in `w11`. -/
def head : Head where
  vars := [(0, .word, 64), (8, .word, 64), (12, .word, 64), (9, .word, 64), (10, .word, 64),
    (11, .word, 64)]
  regs := [(1, .node 1), (30, .node 30), (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x2450, head)]
abbrev cfg : Cfg := A64.hcfg [] [] call heads.cut

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x2450 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, s], [d, t, m, c, q, w] => ∃ i : W64, i.toNat < n.toNat ∧ d = r + 8#64 * i ∧
      t = skipped s + i ∧ m = n - i ∧ c = Un.eval (.zext 32) s ∧ q = Bi.shl.eval (skipped s) 3#64 ∧
      w = Bi.xor.eval (Un.eval (.zext 32) s) 4294967295#64 ∧
      K = h.fill 8 r.toNat (shifted (h.words 8 r.toNat n.toNat) n.toNat (lo s) i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r n s ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Shr.post [r, n, s] h) (Inv [r, n, s] h)) h
      (Defs.start regs ret [(0, .word), (1, .word), (2, .half)] [r, n, s]) := by
  have f := shr_fills (s := lo s)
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
    exact f.start
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, Limb.zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero _).symm,
      (BitVec.sub_zero n).symm, rfl, rfl, rfl, f.start⟩

theorem body_wp (X : HCtx) (h K : Heap) (r n s ret d t m c q w : W64) (regs : Defs)
    (p : Shr.pre [r, n, s] h) (inv : Inv [r, n, s] h 0x2450 [d, t, m, c, q, w] K) :
    body.wpH X (MeetsH cfg heads X.base call (Shr.post [r, n, s] h) fun off us K' =>
        Inv [r, n, s] h off us K' ∧
          left [r, n, s] h off us K' < left [r, n, s] h 0x2450 [d, t, m, c, q, w] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .half)] [r, n, s]).loop 128
        [d, t, m, c, q, w]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := inv
  have pr : h.Array 8 r.toNat n.toNat true := p
  have f := shr_fills (s := lo s)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  have ⟨t0, t1⟩ := skip_nat (s := s) pr.room lt
  unfold body
  repeat wp_step
  wp_branch
  -- The first limb is after the end, and so is the second.
  case' refine_1 =>
    rename_i z
    have out : ¬ i.toNat + (udiv (lo s) 64#32).toNat < n.toNat := by
      wp_vals
      rw [← t0]
      exact x86_above.1 z
    repeat wp_step
    wp_branch
    case' refine_1 =>
      rename_i z'
      refine absurd ?_ out
      wp_vals
      refine Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq t1.symm) (arm_below.1 z'))
    have hv := arm_joined (s := s) (limb_out (r := h.words 8 r.toNat n.toNat) out).symm
      (limb_out (r := h.words 8 r.toNat n.toNat) fun g => out (Nat.lt_of_succ_lt g)).symm
  case' refine_2 =>
    rename_i z
    have in0 : i.toNat + (udiv (lo s) 64#32).toNat < n.toNat := by
      wp_vals
      rw [← t0]
      exact x86_below.1 z
    repeat wp_step
    refine Prog.peek_at (r.toNat + 8*(i.toNat + (udiv (lo s) 64#32).toNat)) ?_ (pr.read.get in0)
      fun x hx => ?_
    · wp_vals
      exact skip_at pr.room in0
    rw [f.load pr (Nat.le_add_right _ _) in0, ← limb_in in0] at hx
    repeat wp_step
    wp_branch
    case' refine_1 =>
      rename_i z'
      have in1 : i.toNat + (udiv (lo s) 64#32).toNat + 1 < n.toNat := by
        wp_vals
        rw [← t1]
        exact arm_below.1 z'
      repeat wp_step
      refine Prog.peek_at (r.toNat + 8*(i.toNat + (udiv (lo s) 64#32).toNat + 1)) ?_
        (pr.read.get in1) fun y hy => ?_
      · wp_vals
        exact skip_next pr.room in1
      rw [f.load pr (Nat.le_succ_of_le (Nat.le_add_right _ _)) in1, ← limb_in in1] at hy
      have hv := arm_joined (s := s) hx hy
    case' refine_2 =>
      rename_i z'
      have out : ¬ i.toNat + (udiv (lo s) 64#32).toNat + 1 < n.toNat := by
        wp_vals
        rw [← t1]
        exact arm_above.1 z'
      have hv := arm_joined (s := s) hx (limb_out (r := h.words 8 r.toNat n.toNat) out).symm
  -- The store and the end are the same in all cases.
  all_goals
    repeat wp_step
    refine Prog.put_at (r.toNat + 8*i.toNat)
      (shrWord (h.words 8 r.toNat n.toNat) n.toNat (lo s) i.toNat) ?_ ?_ (pr.get lt) ?_
    · wp_vals
      exact Limb.mul_at (Limb.limit pr lt)
    · wp_vals
      exact hv
    rw [f.store lt rfl]
    clear hv
    repeat wp_step
    wp_branch
    · unfold Prog.wpH
      rename_i u
      refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
      wp_vals
      rw [shr_run, last lt (arm_end.1 u)]
    · rename_i u
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨i + 1#64, more lt (arm_on.1 u), Limb.mul_next r i, BitVec.add_assoc _ i 1#64,
      Limb.sub_next n i, rfl, rfl, rfl, by rw [Limb.succ (n := n) lt]⟩, left_down lt⟩

end Shr

/-- **The machine code of `asif_m64_shr` is right.** -/
theorem shr (E : Env) (Ab : State → Prop) :
    A64.HFn E Ab (Machine.Shr.callee Calls64.asif_m64_shr) := by
  refine A64.hfn_cut (l := []) (hs := []) (H := Shr.heads) (q := fun _ => Shr.body)
    Nat.lt_wfRel.wf Shr.Inv Shr.left Shr.first.eq (by decide +kernel) ?_ rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨Shr.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl _
    match args, hl with
    | [r, n, s], _ => exact Shr.first_wp X K r n s ret regs
  · intro X h K args regs ret _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, n, s], _, [d, t, m, c, q, w], _ =>
      exact Shr.body_wp X h K r n s ret d t m c q w regs p inv

end AsIf.AArch64.Machine64
