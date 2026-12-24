import AsIf.X86.Quant.Image
import AsIf.Machine.Quant.Checks

/-!
The bytes of `as_if_q4_scales_ok` in the x86-64 image test the scales of a row of Q8 blocks.
-/

namespace AsIf.X86.Quant

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Quant AsIf.Math64 AsIf.QuantScale

namespace Scales

set_option maxRecDepth 100000

def contract : HCallee := callee
  (X64.call ImageQuant.as_if_q4_scales_ok.offset [(7, .word), (6, .word)] [(0, .half, 32)]) 40 Activation

/-- The registers at the loop: the address of the next block in `rdi`, and the number of blocks to do
in `rsi`. -/
def head : Head where
  vars := [(7, .word, 64), (6, .word, 64)]
  regs := (4, .node 4) :: X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x1034, head)]
abbrev prog : Cfg := cfg contract.call heads

machine_literal first := prog.prog contract.call.args 50
machine_literal body := run prog 50 0x1034 (head.state prog)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [p, n], [d, m] => ∃ i, At Activation 40#64 h p n 1#64 d m i K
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
  · refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    refine ⟨0#64, .first ?_⟩
    exact Nat.pos_of_ne_zero fun g => Limb.x86_more.1 z (BitVec.eq_of_toNat_eq g)
  · refine MeetsH.back rfl ⟨[1#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
    have e : n = 0#64 := by
      wp_vals
      exact Limb.x86_last.1 z
    subst e
    exact Checked.start

theorem body_wp (X : HCtx) (h K : Heap) (p n ret d m : W64) (regs : Defs)
    (a : h.Array 40 p.toNat n.toNat false) (inv : Inv [p, n] h 0x1034 [d, m] K) :
    body.wpH X (MeetsH prog heads X.base contract.call (contract.post [p, n] h) fun off us K' =>
        Inv [p, n] h off us K' ∧
          left [p, n] h off us K' < left [p, n] h 0x1034 [d, m] K) K
      ((Defs.start regs ret contract.call.args [p, n]).loop 128 [d, m]) := by
  obtain ⟨i, s⟩ := inv
  obtain ⟨lt, c, rfl, rfl, rfl⟩ := id s
  have r := block_at (c := 40#64) a (by decide) lt
  unfold body
  repeat wp_step
  refine Prog.peek_at (p.toNat + 40*i.toNat) ?_ r.2 fun x hx => ?_
  · wp_vals
    exact r.1
  have ⟨e, l⟩ := load hx
  clear hx
  -- both ends of a step
  have pass (ok : Activation x.toNat) : Checked Activation K 40 p.toNat (i.toNat+1) 1#64 :=
    c.pass (e ▸ ok : Activation (K.mem.read (p.toNat + 40*i.toNat) 4))
  have fail (no : ¬ Activation x.toNat) : Checked Activation K 40 p.toNat n.toNat 0#64 :=
    Checked.stop (i := i.toNat) (e ▸ no : ¬ Activation (K.mem.read (p.toNat + 40*i.toNat) 4)) lt
  rw [activation_iff] at pass fail
  repeat wp_step
  show ∀ b, Fits X.base _ none b → Prog.wpH _ _ _ _ _
  intro y f
  clear f
  repeat wp_step
  show ∀ b, Fits X.base _ none b → Prog.wpH _ _ _ _ _
  intro z f
  clear f
  repeat wp_step
  wp_branch
  · -- the word of -0
    rename_i t
    replace t : x.toNat = 0x80000000 := by
      wp_vals
      exact (x86_minus_zero l).1 t
    have ok := pass (.inr (.inl t))
    repeat wp_step
    wp_branch
    all_goals
      unfold Prog.wpH
      rename_i u
    · refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
      exact s.last (by
        wp_vals
        exact count_zero.1 (Limb.zero_iff.1 u)) ok
    · refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have t := s.next (fun g => Limb.zero_ne.1 u (count_zero.2 g)) ok
      exact ⟨⟨_, t.1⟩, t.2⟩
  · rename_i t0
    replace t0 : ¬ x.toNat = 0x80000000 := by
      wp_vals
      rw [← x86_minus_zero l, t0]; decide
    repeat wp_step
    wp_branch
    · rename_i t
      replace t : x.toNat ≤ 0x77800000 ∧ x.toNat &&& 0x007fffff = 0 := by
        wp_vals
        exact (x86_normal y z).1 t
      have ok := pass (.inl t)
      repeat wp_step
      wp_branch
      all_goals
        unfold Prog.wpH
        rename_i u
      · refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
        exact s.last (by
          wp_vals
          exact count_zero.1 (Limb.zero_iff.1 u)) ok
      · refine MeetsH.head rfl rfl ?_
        unfold head
        wp_ends
        wp_prune
        wp_inline
        have t := s.next (fun g => Limb.zero_ne.1 u (count_zero.2 g)) ok
        exact ⟨⟨_, t.1⟩, t.2⟩
    · rename_i t1
      replace t1 : ¬ (x.toNat ≤ 0x77800000 ∧ x.toNat &&& 0x007fffff = 0) := by
        wp_vals
        rw [← x86_normal y z, t1]; decide
      repeat wp_step
      wp_branch
      · rename_i t2
        replace t2 : 0x7fffff < x.toNat := by
          wp_vals
          exact x86_above.1 t2
        unfold Prog.wpH
        refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
        exact fail (by omega)
      · rename_i t2
        replace t2 : ¬ 0x7fffff < x.toNat := by
          wp_vals
          rw [← x86_above, t2]; decide
        have pos : x.toNat ≠ 0 := by
          intro g
          exact t1 ⟨by omega, by rw [g]; rfl⟩
        repeat wp_step
        wp_branch
        · rename_i t3
          replace t3 : x.toNat &&& (x.toNat - 1) = 0 := by
            wp_vals
            exact (power_iff' l pos).1 (Limb.zero_iff.1 t3)
          have ok := pass (.inr (.inr ⟨by omega, t3⟩))
          repeat wp_step
          wp_branch
          all_goals
            unfold Prog.wpH
            rename_i u
          · refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
            exact s.last (by
              wp_vals
              exact count_zero.1 (Limb.zero_iff.1 u)) ok
          · refine MeetsH.head rfl rfl ?_
            unfold head
            wp_ends
            wp_prune
            wp_inline
            have t := s.next (fun g => Limb.zero_ne.1 u (count_zero.2 g)) ok
            exact ⟨⟨_, t.1⟩, t.2⟩
        · rename_i t3
          replace t3 : ¬ x.toNat &&& (x.toNat - 1) = 0 := by
            wp_vals
            exact fun g => Limb.zero_ne.1 t3 ((power_iff' l pos).2 g)
          unfold Prog.wpH
          refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
          exact fail fun
            | .inl g => t1 g
            | .inr (.inl g) => t0 g
            | .inr (.inr g) => t3 g.2

end Scales

/-- **The machine code of `as_if_q4_scales_ok` for x86-64 is right**: it returns 1 if all scales of
the row pass the check `Activation`, and 0 otherwise. The row must be readable. -/
theorem scales_ok (E : Env) : Fn E Scales.contract := by
  refine fn_cut (H := Scales.heads) (q := fun _ => Scales.body) Scales.Inv Scales.left
    Scales.first.eq (by decide +kernel) ?_ ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨Scales.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ hl _
    match args, hl with
    | [p, n], _ => exact Scales.first_wp X K p n ret regs
  · intro X h K args regs ret hl a d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [p, n], _, [d, m], _ => exact Scales.body_wp X h K p n ret d m regs a inv

end AsIf.X86.Quant
