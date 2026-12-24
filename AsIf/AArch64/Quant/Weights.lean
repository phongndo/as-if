import AsIf.AArch64.Quant.Image
import AsIf.Machine.Quant.Checks

/-!
The bytes of `as_if_q4_weights_ok` in the AArch64 image test the scales of a row of Q4 blocks.
-/

namespace AsIf.AArch64.Quant

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Quant AsIf.Math64 AsIf.QuantScale

namespace Weights

set_option maxRecDepth 100000

def contract : HCallee := callee
  (A64.call ImageQuant.as_if_q4_weights_ok.offset [(0, .word), (1, .word)] [(0, .half, 32)]) 20 Weight

/-- The registers at the loop: the address of the next block in `x8`, the number of blocks to do in
`x1`, and the result so far in `w0`. -/
def head : Head where
  vars := [(8, .word, 64), (1, .word, 64), (0, .word, 64)]
  regs := [(9, .const 0x4000ffff), (30, .node 30), (31, .node 31)] ++
    A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x3f58, head)]
abbrev prog : Cfg := cfg contract.call heads

machine_literal first := prog.prog contract.call.args 50
machine_literal body := run prog 50 0x3f58 (head.state prog)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [p, n], [d, m, v] => ∃ i, At Weight 20#64 h p n v d m i K
  | _, _ => False

/-- The number of blocks to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (p n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH prog heads X.base contract.call (contract.post [p, n] h) (Inv [p, n] h)) h
      (Defs.start regs ret contract.call.args [p, n]) := by
  unfold first
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.back rfl ⟨[1#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
    have e : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
    exact Checked.start
  · refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, .first (Limb.zero_not.1 z)⟩

theorem body_wp (X : HCtx) (h K : Heap) (p n ret d m v : W64) (regs : Defs)
    (a : h.Array 20 p.toNat n.toNat false) (inv : Inv [p, n] h 0x3f58 [d, m, v] K) :
    body.wpH X (MeetsH prog heads X.base contract.call (contract.post [p, n] h) fun off us K' =>
        Inv [p, n] h off us K' ∧
          left [p, n] h off us K' < left [p, n] h 0x3f58 [d, m, v] K) K
      ((Defs.start regs ret contract.call.args [p, n]).loop 128 [d, m, v]) := by
  obtain ⟨i, s⟩ := inv
  obtain ⟨lt, c, rfl, rfl, rfl⟩ := id s
  have r := block_at (c := 20#64) a (by decide) lt
  unfold body
  repeat wp_step
  refine Prog.peek_at (p.toNat + 20*i.toNat) ?_ r.2 fun x hx => ?_
  · wp_vals
    exact r.1
  have ⟨e, l⟩ := load hx
  have c := arm_weight c e l
  clear hx
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have t := s.next (Limb.arm_more.1 z) c
    exact ⟨⟨_, t.1⟩, t.2⟩
  · refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
    all_goals wp_vals
    · exact c.small
    · exact s.last (Limb.arm_last.1 z) c

end Weights

/-- **The machine code of `as_if_q4_weights_ok` for AArch64 is right**: it returns 1 if all scales of
the row pass the check `Weight`, and 0 otherwise. The row must be readable. -/
theorem weights_ok (E : Env) : Fn E Weights.contract := by
  refine fn_cut (H := Weights.heads) (q := fun _ => Weights.body) Weights.Inv Weights.left
    Weights.first.eq (by decide +kernel) ?_ ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨Weights.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ hl _
    match args, hl with
    | [p, n], _ => exact Weights.first_wp X K p n ret regs
  · intro X h K args regs ret hl a d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [p, n], _, [d, m, v], _ => exact Weights.body_wp X h K p n ret d m v regs a inv

end AsIf.AArch64.Quant
