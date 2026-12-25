import AsIf.Machine.Lines.Square
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_mean_apply` in the x86-64 image keep the contract `Square.apply`.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Square

set_option maxRecDepth 100000

namespace Apply

abbrev args : List (Nat × Tag) := [(7, .word), (6, .word), (2, .word), (16, .s), (20, .s)]

def self : HCallee := apply (X64.call ImageLoop.as_if_mean_apply.offset args [])

/-- `rcx` of `rax` floats are done, and the factor is in `xmm0`. -/
def head : Head where
  vars := [(0, .word, 32), (1, .word, 64), (16, .s, 64)]
  regs := [(7, .node 7), (6, .node 6), (4, .node 4)] ++ X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x159c, head)]
def nans : List (Nat × Nat) := [(0x15a1, 20)]
abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 50
machine_literal body := run cfg 50 0x159c (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [x, y, n, m, eps], [k, i, z] => k = count n ∧ z = factor m eps ∧ i.toNat < (count n).toNat ∧
      Done h x y (count n).toNat z i.toNat K
  | _, _ => False

def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 0 0).toNat - (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (x y n m eps ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base self.call (self.post [x, y, n, m, eps] h)
      (Inv [x, y, n, m, eps] h)) h (Defs.start regs ret args [x, y, n, m, eps]) := by
  have cn := count_lt n
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [and_same] at z
    have z : count n = 0#64 := Limb.zero_iff.1 z
    wp_go
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, Floats.start.congr fun i lt => ?_⟩
    rw [z] at lt; exact absurd lt (Nat.not_lt_zero i)
  · rename_i z
    wp_vals
    rw [and_same] at z
    have z : count n ≠ 0#64 := Limb.zero_ne.1 z
    rw [ne_eq, ← BitVec.toNat_inj] at z
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, rfl, Nat.pos_of_ne_zero z, Done.begin⟩

theorem body_wp (X : HCtx) (h K : Heap) (x y n m eps ret k i z : W64) (regs : Defs)
    (p : self.pre [x, y, n, m, eps] h) (inv : Inv [x, y, n, m, eps] h 0x159c [k, i, z] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (self.post [x, y, n, m, eps] h) fun off us K' =>
      Inv [x, y, n, m, eps] h off us K' ∧ left [x, y, n, m, eps] h off us K' <
        left [x, y, n, m, eps] h 0x159c [k, i, z] K) K
      ((Defs.start regs ret args [x, y, n, m, eps]).loop 128 [k, i, z]) := by
  have cn := count_lt n
  obtain ⟨rfl, rfl, lt, st⟩ := inv
  have rx := Heap.Array.room p.1
  have ry := Heap.Array.room p.2.1
  have l := Done.load st p lt
  have i' := up1 (a := i) (by omega)
  unfold body
  wp_go
  refine Prog.peek_at _ (by wp_vals; exact indexed4 rfl (by omega)) l.1 fun v e => ?_
  replace e : v = float K x.toNat i.toNat := e
  have hv := e ▸ l.2
  clear e
  wp_go
  refine any_nan4 fun w hw => ?_
  replace hw : Like4 w (Bi.smul.eval (factor m eps) (float h x.toNat i.toNat)) := by
    rw [← smul_right hv]
    wp_vals
    exact hw
  refine store4 st p lt (by wp_vals; exact indexed4 rfl (by omega)) (by wp_vals; exact hw)
    fun K' st' => ?_
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨rfl, rfl, by omega, i'.symm ▸ st'⟩, show (count n).toNat - (i + 1#64).toNat <
      (count n).toNat - i.toNat by omega⟩
  · rename_i g
    wp_vals
    rw [Limb.x86_last, ← BitVec.toNat_inj] at g
    have e1 : i.toNat+1 = (count n).toNat := by omega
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
    | [x, y, n, m, eps], _, [_, _, _], _ => exact body_wp X h K x y n m eps ret _ _ _ regs p inv

end Apply

end AsIf.X86.Lines
