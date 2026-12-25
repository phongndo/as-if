import AsIf.Machine.Lines.Square
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_mean_serial_sum` in the AArch64 image keep the contract
`Square.serial`.
-/

namespace AsIf.AArch64.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Square

set_option maxRecDepth 100000

namespace SerialSum

abbrev args : List (Nat × Tag) := [(0, .word), (1, .word)]

def self : HCallee := serial (A64.call ImageLoop.as_if_mean_serial_sum.offset args [(32, .d, 64)])

/-- The next float at `x0`, `x8` floats to do, and the sum in `d0`. -/
def head : Head where
  vars := [(0, .word, 64), (8, .word, 64), (32, .d, 64)]
  regs := [(30, .node 30), (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x2f20, head)]
abbrev cfg : Cfg := Lines.cfg self.call heads []

machine_literal first := cfg.prog self.call.args 50
machine_literal body := run cfg 50 0x2f20 (head.state cfg)

/-- `i` floats are done. -/
def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [x, n], [a, c, z] => K = h ∧ ∃ i, a.toNat = x.toNat + 4*i ∧ c.toNat + i = (count n).toNat ∧
      i < (count n).toNat ∧ z = sum h x.toNat 0#64 0 i
  | _, _ => False

def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (x n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base self.call (self.post [x, n] h) (Inv [x, n] h)) h
      (Defs.start regs ret args [x, n]) := by
  have cn := count_lt n
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    have z : count n = 0#64 := Limb.zero_iff.1 z
    wp_go
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨.inl rfl, BitVec.isLt _⟩, trivial⟩, by rw [z]; rfl, rfl⟩
  · rename_i z
    wp_vals
    have z : count n ≠ 0#64 := Limb.zero_ne.1 z
    rw [ne_eq, ← BitVec.toNat_inj] at z
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, 0, rfl, rfl, Nat.pos_of_ne_zero z, rfl⟩

theorem body_wp (X : HCtx) (h K : Heap) (x n ret a c z : W64) (regs : Defs)
    (p : self.pre [x, n] h) (inv : Inv [x, n] h 0x2f20 [a, c, z] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (self.post [x, n] h) fun off us K' =>
      Inv [x, n] h off us K' ∧ left [x, n] h off us K' < left [x, n] h 0x2f20 [a, c, z] K) K
      ((Defs.start regs ret args [x, n]).loop 128 [a, c, z]) := by
  have cn := count_lt n
  obtain ⟨rfl, i, ha, hc, lt, rfl⟩ := inv
  have rx := Heap.Array.room p
  unfold body
  wp_go
  refine load4 p i (by wp_vals; exact ha) lt fun _ e => ?_
  subst e
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have dn := down (c := c) (by omega)
    have ha' := up4 ha (by omega)
    refine ⟨⟨rfl, i+1, ha', by omega, by omega, ?_⟩, by show (c - 1#64).toNat < c.toNat; omega⟩
    rw [sum, Nat.zero_add, term]
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_true_eq] at g
    have e1 : (count n).toNat = i+1 := by omega
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[sum K x.toNat 0#64 0 (i+1)], rfl,
      ⟨⟨.inl ?_, BitVec.isLt _⟩, trivial⟩, by rw [e1], rfl⟩
    rw [sum, Nat.zero_add, term]
    rfl

/-- **The machine code of `as_if_mean_serial_sum` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := []) (q := fun _ => body) Inv left first.eq
    (by decide +kernel) ?_ ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K as regs ret hl _
    match as, hl with
    | [x, n], _ => exact first_wp X K x n ret regs
  · intro X h K as regs ret hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match as, hl, vs, hv with
    | [x, n], _, [_, _, _], _ => exact body_wp X h K x n ret _ _ _ regs p inv

end SerialSum

end AsIf.AArch64.Lines
