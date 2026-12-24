import AsIf.X86.Popcount
import AsIf.X86.Quant.Image
import AsIf.Machine.Quant.Checks

/-!
The bytes of `as_if_q4_scales_ok` in the x86-64 image test the scales of a row of Q8 blocks.
The last test is that at most one bit of the word is 1, with POPCNT.
-/

namespace AsIf.X86.Quant

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Quant AsIf.Math64 AsIf.QuantScale

/-! ## The number of bits 1 of a power of two -/

theorem ones_none : ∀ n x : Nat, x < 2^n → (Micro.Popcount.ones n x = 0 ↔ x = 0) := by
  intro n x l
  unfold Micro.Popcount.ones
  rw [List.countP_eq_zero]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.zero_testBit]
    by_cases g : i < n
    · exact Bool.eq_false_iff.2 (h i (List.mem_range.2 g))
    · refine Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l ?_)
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · rintro rfl i -
    simp

theorem ones_half (n x : Nat) :
    Micro.Popcount.ones (n+1) x = x % 2 + Micro.Popcount.ones n (x / 2) := by
  unfold Micro.Popcount.ones
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map, Nat.add_comm]
  congr 1
  · rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  · exact congrArg (List.countP · _) (funext fun i => Nat.testBit_succ x i)

/-- At most one bit is 1 exactly for 0 and the powers of two. -/
theorem ones_power :
    ∀ n x : Nat, x < 2^n → (Micro.Popcount.ones n x ≤ 1 ↔ x &&& (x - 1) = 0) := by
  intro n
  induction n with
  | zero =>
    intro x l
    obtain rfl : x = 0 := by simpa using l
    exact ⟨fun _ => by simp, fun _ => by decide⟩
  | succ n ih =>
    intro x l
    rw [Nat.pow_succ] at l
    have half : x / 2 < 2^n := by omega
    have a := ones_half n x
    have d : (x &&& (x - 1)) / 2 = x / 2 &&& (x - 1) / 2 := by
      simpa using Nat.and_div_two_pow (a := x) (b := x - 1) (n := 1)
    have m : (x &&& (x - 1)) % 2 = (x % 2) &&& ((x - 1) % 2) := by
      simpa using Nat.and_mod_two_pow (a := x) (b := x - 1) (n := 1)
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · have i := ih (x / 2) half
      rw [e, Nat.zero_and] at m
      rw [a, e, Nat.zero_add, i]
      rcases Nat.eq_zero_or_pos x with rfl | p
      · simp
      · rw [show (x - 1) / 2 = x / 2 - 1 by omega] at d
        omega
    · have i := ones_none n (x / 2) half
      rw [e, show (x - 1) % 2 = 0 by omega, Nat.and_zero] at m
      rw [show (x - 1) / 2 = x / 2 by omega, Nat.and_self] at d
      omega

/-- `cmpl $1` and `jbe`. -/
theorem x86_most_one (c : W64) :
    (Bi.or.eval (Bi.ult.eval c 1#64) (Bi.eq.eval c 1#64) == 0#64) = false ↔ c.toNat ≤ 1 := by
  rw [show Bi.ult.eval c 1#64 = cond (BitVec.ult c 1#64) 1#64 0#64 from rfl,
    show Bi.eq.eval c 1#64 = cond (c == 1#64) 1#64 0#64 from rfl]
  have a : BitVec.ult c 1#64 = true ↔ c.toNat < 1 := by
    rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
  have b : (c == 1#64) = true ↔ c.toNat = 1 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  revert a b
  cases BitVec.ult c 1#64 <;> cases c == 1#64 <;> intro a b <;>
    simp only [Bool.false_eq_true, false_iff, true_iff] at a b <;>
    (constructor <;> intro h <;> first | omega | exact absurd h (by decide) | rfl)

/-- `popcntl`, `cmpl $1` and `jbe`: at most one bit is 1. -/
theorem x86_power {x c : W64}
    (h : c = BitVec.ofNat 64 ((List.range 64).countP x.getLsbD)) :
    (Bi.or.eval (Bi.ult.eval c 1#64) (Bi.eq.eval c 1#64) == 0#64) = false ↔
      x.toNat &&& (x.toNat - 1) = 0 := by
  have l : Micro.Popcount.ones 64 x.toNat ≤ 64 := by
    unfold Micro.Popcount.ones
    exact Nat.le_trans List.countP_le_length (by rw [List.length_range]; exact Nat.le_refl _)
  rw [x86_most_one, ← ones_power 64 _ x.isLt, h,
    show (List.range 64).countP x.getLsbD = Micro.Popcount.ones 64 x.toNat from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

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
        repeat wp_step
        wp_branch
        · rename_i t3
          replace t3 : x.toNat &&& (x.toNat - 1) = 0 := by
            wp_vals
            exact (x86_power (Micro.popcount_eval x)).1 t3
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
            exact fun g => Bool.noConfusion
              (((x86_power (Micro.popcount_eval x)).2 g).symm.trans t3)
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
