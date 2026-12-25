import AsIf.Machine.Lines.Square
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_mean_apply` in the AArch64 image keep the contract `Square.apply`.
-/

namespace AsIf.AArch64.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Square

set_option maxRecDepth 100000

namespace Apply

abbrev args : List (Nat × Tag) := [(0, .word), (1, .word), (2, .word), (32, .s), (34, .s)]

def self : HCallee := apply (A64.call ImageLoop.as_if_mean_apply.offset args [])

/-- The next floats at `x0` and `x1`, `x8` floats to do, and the factor in `s0`. -/
def head : Head where
  vars := [(0, .word, 64), (1, .word, 64), (8, .word, 64), (32, .s, 64)]
  regs := [(30, .node 30), (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x339c, head)]
def nans : List (Nat × Nat) := [(0x33a8, 34)]
abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 50
machine_literal body := run cfg 50 0x339c (head.state cfg)

/-- `i` floats are done. -/
def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [x, y, n, m, eps], [a, b, c, z] => z = factor m eps ∧ ∃ i, a.toNat = x.toNat + 4*i ∧
      b.toNat = y.toNat + 4*i ∧ c.toNat + i = (count n).toNat ∧ i < (count n).toNat ∧
      Done h x y (count n).toNat z i K
  | _, _ => False

def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (x y n m eps ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base self.call (self.post [x, y, n, m, eps] h)
      (Inv [x, y, n, m, eps] h)) h (Defs.start regs ret args [x, y, n, m, eps]) := by
  have cn := count_lt n
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    have z : count n = 0#64 := Limb.zero_iff.1 z
    wp_go
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, Floats.start.congr fun i lt => ?_⟩
    rw [z] at lt; exact absurd lt (Nat.not_lt_zero i)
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
    exact ⟨rfl, 0, rfl, rfl, rfl, Nat.pos_of_ne_zero z, Done.begin⟩

theorem body_wp (X : HCtx) (h K : Heap) (x y n m eps ret a b c z : W64) (regs : Defs)
    (p : self.pre [x, y, n, m, eps] h) (inv : Inv [x, y, n, m, eps] h 0x339c [a, b, c, z] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (self.post [x, y, n, m, eps] h) fun off us K' =>
      Inv [x, y, n, m, eps] h off us K' ∧ left [x, y, n, m, eps] h off us K' <
        left [x, y, n, m, eps] h 0x339c [a, b, c, z] K) K
      ((Defs.start regs ret args [x, y, n, m, eps]).loop 128 [a, b, c, z]) := by
  have cn := count_lt n
  obtain ⟨rfl, i, ha, hb, hc, lt, st⟩ := inv
  have rx := Heap.Array.room p.1
  have ry := Heap.Array.room p.2.1
  have l := Done.load st p lt
  unfold body
  wp_go
  refine Prog.peek_at _ (by wp_vals; exact ha) l.1 fun v e => ?_
  replace e : v = float K x.toNat i := e
  have hv := e ▸ l.2
  clear e
  wp_go
  refine any_nan4 fun w hw => ?_
  replace hw : Like4 w (Bi.smul.eval (factor m eps) (float h x.toNat i)) := by
    rw [← smul_right hv]
    wp_vals
    exact hw
  refine store4 st p lt (by wp_vals; exact hb) (by wp_vals; exact like_low hw) fun K' st' => ?_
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
    have hb' := up4 hb (by omega)
    exact ⟨⟨rfl, i+1, ha', hb', by omega, by omega, st'⟩, by show (c - 1#64).toNat < c.toNat; omega⟩
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_true_eq] at g
    have e1 : i+1 = (count n).toNat := by omega
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, Done.all (e1 ▸ st')⟩

/-- **The machine code of `as_if_mean_apply` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := fun _ => body) Inv left first.eq
    (by decide +kernel) ?_ ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K as regs ret hl _
    match as, hl with
    | [x, y, n, m, eps], _ => exact first_wp X K x y n m eps ret regs
  · intro X h K as regs ret hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match as, hl, vs, hv with
    | [x, y, n, m, eps], _, [_, _, _, _], _ =>
      exact body_wp X h K x y n m eps ret _ _ _ _ regs p inv

end Apply

end AsIf.AArch64.Lines
