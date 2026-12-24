import AsIf.Machine.Config
import AsIf.Machine.Step
import AsIf.Machine.Math64.Add
import AsIf.AArch64.Image64

/-!
The bytes of `asif_m64_add` in the AArch64 image do what `asif_m64_add` does, for every pair of
arrays that do not meet or are the same, and in every state that `Ready` describes. The function
always returns. It uses no stack.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Add

namespace Add

set_option maxRecDepth 100000

def call : Call :=
  { A64.call 0x23a4 [(0, .word), (1, .word), (2, .word)] [(0, .word, 64)] with heap := true }

/-- `call` is about the code with this name. -/
theorem call_id : call.id = Image64.asif_m64_add.offset := rfl

/-- The registers at the loop: the addresses of the next limbs in `x0` and `x1`, the number of steps
to do in `x2` and the carry in `x8`. -/
def head : Head where
  vars := [(0, .word, 64), (1, .word, 64), (2, .word, 64), (8, .word, 64)]
  regs := (31, .node 31) :: (30, .node 30) :: A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x23ac, head)]
def cfg : Cfg := { A64.cfg [] call heads.cut with heap := true }

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 0x23ac (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, n], [p, q, m, c] => ∃ i : W64, i.toNat < n.toNat ∧ p = r + 8#64 * i ∧
      q = a + 8#64 * i ∧ m = n - i ∧ At h r a n i.toNat c K
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

/-- The carry of a step, as the code computes it. -/
theorem arm_carries (x y c : W64) :
    (Tr.sel.eval (Bi.eq.eval (Tr.carry.eval (Bi.add.eval x c) y 0#64) 0#64)
      (Tr.sel.eval (Bi.eq.eval (Tr.carry.eval x c 0#64) 0#64) 0#64 1#64)
      (Tr.sel.eval (Bi.eq.eval (Tr.carry.eval x c 0#64) 0#64) 0#64 1#64 + 1#64)).toNat
      = (c.toNat + x.toNat) / 2^64 + ((c + x).toNat + y.toNat) / 2^64 := by
  have sel (q : Nat) (u v : W64) (h : q ≤ 1) :
      Tr.sel.eval (Bi.eq.eval (BitVec.ofNat 64 q) 0#64) u v = cond (Nat.beq q 0) u v := by
    match q, h with
    | 0, _ | 1, _ => rfl
  have e : Bi.add.eval x c = c + x := BitVec.add_comm x c
  have l1 := x.isLt
  have l2 := c.isLt
  have l3 := y.isLt
  have l4 := (c + x).isLt
  rw [e]
  show (Tr.sel.eval (Bi.eq.eval (BitVec.ofNat 64 (((c + x).toNat + y.toNat + 0) / 2^64)) 0#64)
    (Tr.sel.eval (Bi.eq.eval (BitVec.ofNat 64 ((x.toNat + c.toNat + 0) / 2^64)) 0#64) 0#64 1#64)
    (Tr.sel.eval (Bi.eq.eval (BitVec.ofNat 64 ((x.toNat + c.toNat + 0) / 2^64)) 0#64) 0#64 1#64 +
      1#64)).toNat = _
  rw [sel _ _ _ (by omega), sel _ _ _ (by omega), Nat.add_zero, Nat.add_zero, Nat.add_comm x.toNat]
  have g1 : (c.toNat + x.toNat) / 2^64 ≤ 1 := by omega
  have g2 : ((c + x).toNat + y.toNat) / 2^64 ≤ 1 := by omega
  revert g1 g2
  generalize (c.toNat + x.toNat) / 2^64 = q1
  generalize ((c + x).toNat + y.toNat) / 2^64 = q2
  intro g1 g2
  match q1, q2, g1, g2 with
  | 0, 0, _, _ | 0, 1, _, _ | 1, 0, _, _ | 1, 1, _, _ => rfl

/-- The test after a step. -/
theorem arm_more {n i : W64} :
    (Bi.eq.eval (Bi.eq.eval (n - i) 1#64) 0#64 == 0#64) = false ↔ n ≠ i + 1#64 := by
  have e : (n - i == 1#64) = (n == i + 1#64) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor <;> intro h
    · rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
    · rw [h, BitVec.add_comm, BitVec.add_sub_cancel]
  show ((cond (cond (n - i == 1#64) 1#64 0#64 == 0#64) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [e, ne_eq, ← beq_iff_eq (a := n)]
  cases n == i + 1#64 <;> decide

theorem arm_last {n i : W64} :
    (Bi.eq.eval (Bi.eq.eval (n - i) 1#64) 0#64 == 0#64) = true ↔ n = i + 1#64 := by
  rw [← Bool.not_eq_false, arm_more, Decidable.not_not]

theorem arm_next (r i : W64) : r + 8#64 * i + 8#64 = r + 8#64 * (i + 1#64) := by
  rw [BitVec.mul_add, BitVec.mul_one, BitVec.add_assoc]

theorem arm_left (n i : W64) : n - i + 18446744073709551615#64 = n - (i + 1#64) := by
  rw [show (18446744073709551615#64 : W64) = -(1#64) from by decide, BitVec.sub_eq_add_neg n i,
    BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem first_wp (X : HCtx) (h : Heap) (r a n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (post [r, a, n] h) (Inv [r, a, n] h)) h
      (Defs.start regs ret call.args [r, a, n]) := by
  unfold first call A64.call
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.back rfl ⟨[0], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    have e : n = 0#64 := by
      wp_vals
      exact zero_iff.1 z
    subst e
    exact (At.start h r a 0#64).done
  · refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero a).symm,
      (BitVec.sub_zero n).symm, At.start h r a n⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a n ret q s m c : W64) (regs : Defs)
    (p : pre [r, a, n] h) (inv : Inv [r, a, n] h 0x23ac [q, s, m, c] K) :
    body.wpH X (MeetsH cfg heads X.base call (post [r, a, n] h) fun off us K' =>
        Inv [r, a, n] h off us K' ∧
          left [r, a, n] h off us K' < left [r, a, n] h 0x23ac [q, s, m, c] K) K
      ((Defs.start regs ret call.args [r, a, n]).loop 128 [q, s, m, c]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, t⟩ := inv
  have ⟨wr, rd, ra⟩ := t.room p lt
  have ⟨lr, la⟩ := limits p lt
  unfold body call A64.call
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ rd fun x hx => ?_
  · wp_vals
    exact step_at lr
  repeat wp_step
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ ra fun y hy => ?_
  · wp_vals
    exact step_at la
  have next := t.step p lt hx hy (arm_carries x y c)
  clear hx hy
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*i.toNat) (c + x + y) ?_ ?_ wr ?_
  · wp_vals
    exact step_at lr
  · wp_vals
    exact congrArg (· + y) (BitVec.add_comm x c)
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
    have ⟨lt', next⟩ := next.more (arm_more.1 z)
    refine ⟨⟨i + 1#64, lt', arm_next r i, arm_next a i, arm_left n i, next⟩, ?_⟩
    show (n - i + _).toNat < (n - i).toNat
    rw [arm_left, BitVec.toNat_sub_of_le (Nat.le_of_lt lt'),
      BitVec.toNat_sub_of_le (Nat.le_of_lt lt)]
    exact Nat.sub_lt_sub_left lt (succ (n := n) lt ▸ Nat.lt_succ_self _)
  · refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact next.last (arm_last.1 z)

/-- **The machine code of `asif_m64_add` is right.** -/
theorem transforms (E : Env) (Ab : State → Prop) :
    Transforms cfg.abi [A64.text, A64.rodata] E Ab (E.base + BitVec.ofNat 64 call.id) call
      pre post := by
  refine transforms_cut (C := cfg) (H := heads) (q := fun _ => body) (S := .none) Nat.lt_wfRel.wf
    Inv left first.eq (by decide +kernel) (by decide +kernel) ?_ (.head _) (.tail _ (.head _))
    (fun _ _ h => nomatch h) (.none rfl) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, a, n], _ => exact first_wp X K r a n ret regs
  · intro X h K args regs ret _ _ _ hl p d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, n], _, [q, s, m, c], _ => exact body_wp X h K r a n ret q s m c regs p i

end Add

end AsIf.AArch64.Machine64
