import AsIf.Machine.Lines.Corr
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_corr_columns` in the AArch64 image keep the contract `Corr.Columns`: they add
one row to the means and the sums of squares of the columns, and leave the distances for the pairs.
-/

namespace AsIf.AArch64.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Corr
  AsIf.Machine.Lines.Corr.Columns

namespace CorrColumns

set_option maxRecDepth 100000

abbrev args : List (Nat × Tag) :=
  [(0, .word), (32, .d), (1, .word), (2, .word), (3, .word), (4, .word), (5, .word)]

def self : HCallee := callee (A64.call ImageLoop.as_if_corr_columns.offset args [])

/-- The next places of the arrays in `x0` to `x4`, `x5` columns to do, and `rec` in `d0`. -/
def head : Head where
  vars := [(0, .word, 64), (1, .word, 64), (2, .word, 64), (3, .word, 64), (4, .word, 64),
    (5, .word, 64), (32, .d, 64)]
  regs := [(30, .node 30), (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x3b68, head)]
abbrev cfg : Cfg := Lines.cfg self.call heads
  [(0x3b80, 38), (0x3b8c, 36), (0x3b94, 34), (0x3b9c, 40)]

machine_literal first := cfg.prog self.call.args 50
machine_literal body := run cfg 50 0x3b68 (head.state cfg)

/-- `b` columns are done. -/
def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [v, rec, mean, ssq, d, e, n], [v', m', s', d', e', c, q] => off = 0x3b68 ∧ q = rec ∧ ∃ b,
      v'.toNat = v.toNat + 8*b ∧ m'.toNat = mean.toNat + 8*b ∧ s'.toNat = ssq.toNat + 8*b ∧
      d'.toNat = d.toNat + 8*b ∧ e'.toNat = e.toNat + 8*b ∧ c.toNat + b = n.toNat ∧ b < n.toNat ∧
      Stage h v rec mean ssq d e n b K
  | _, _ => False

def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 5 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (v rec mean ssq d e n ret : W64) (regs : Defs)
    (p : pre [v, rec, mean, ssq, d, e, n] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (post [v, rec, mean, ssq, d, e, n] h)
      (Inv [v, rec, mean, ssq, d, e, n] h)) h
      (Defs.start regs ret args [v, rec, mean, ssq, d, e, n]) := by
  obtain ⟨sm, av, pl, ap⟩ := p
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, Cols.start.congr fun c _ i li => ?_⟩
    omega
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, rfl, 0, rfl, rfl, rfl, rfl, rfl, rfl, z, Cols.start.begin⟩

theorem body_wp (X : HCtx) (h K : Heap) (v rec mean ssq d e n ret v' m' s' d' e' c q : W64)
    (regs : Defs) (p : pre [v, rec, mean, ssq, d, e, n] h)
    (inv : Inv [v, rec, mean, ssq, d, e, n] h 0x3b68 [v', m', s', d', e', c, q] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (post [v, rec, mean, ssq, d, e, n] h)
      fun off us K' => Inv [v, rec, mean, ssq, d, e, n] h off us K' ∧
        left [v, rec, mean, ssq, d, e, n] h off us K' < left [v, rec, mean, ssq, d, e, n] h 0x3b68
          [v', m', s', d', e', c, q] K) K
      ((Defs.start regs ret args [v, rec, mean, ssq, d, e, n]).loop 128
        [v', m', s', d', e', c, q]) := by
  obtain ⟨sm, av, pl, ap⟩ := p
  obtain ⟨-, rfl, b, hv, hm, hs, hd, he, hc, lt, st⟩ := inv
  have rv := av.room
  have r0 : mean.toNat + _ ≤ _ := (pl.room 0 (by decide)).room
  have r1 : ssq.toNat + _ ≤ _ := (pl.room 1 (by decide)).room
  have r2 : d.toNat + _ ≤ _ := (pl.room 2 (by decide)).room
  have r3 : e.toNat + _ ≤ _ := (pl.room 3 (by decide)).room
  have o := Cols.part st b (new h v q mean ssq · b)
  unfold body
  wp_go
  refine load_apart o av ap b (by wp_vals; exact hv) lt fun x hx => ?_
  wp_go
  refine load_col o pl 0 (by wp_vals; exact hm) lt (by decide) rfl fun m hm' => ?_
  wp_go
  refine load_col o pl 1 (by wp_vals; exact hs) lt (by decide) rfl fun s hs' => ?_
  rw [stage_at] at hm' hs'
  replace hm' : Like m (view h mean.toNat (b : Nat)) := hm'
  replace hs' : Like s (view h ssq.toNat (b : Nat)) := hs'
  wp_go
  rename_i w2 h2
  replace h2 : Like w2 (Bi.dsub.eval (view h v.toNat (b : Nat)) m) := by wp_vals; exact h2
  rw [dsub_right hm'] at h2
  refine store_col o pl 2 (by wp_vals; exact hd) lt (by decide) h2 fun _ o => ?_
  wp_go
  rename_i w0 h0
  replace h0 : Like w0 (Bi.dadd.eval m (Bi.dmul.eval q
      (Bi.dsub.eval (view h v.toNat (b : Nat)) m))) := by wp_vals; exact h0
  rw [dsub_right hm', dadd_left hm'] at h0
  refine store_col o pl 0 (by wp_vals; exact hm) lt (by decide) h0 fun _ o => ?_
  wp_go
  rename_i w3 h3
  replace h3 : Like w3 (Bi.dsub.eval (view h v.toNat (b : Nat)) (Bi.dadd.eval m (Bi.dmul.eval q
      (Bi.dsub.eval (view h v.toNat (b : Nat)) m)))) := by wp_vals; exact h3
  rw [dsub_right hm', dadd_left hm'] at h3
  refine store_col o pl 3 (by wp_vals; exact he) lt (by decide) h3 fun _ o => ?_
  wp_go
  rename_i w1 h1
  replace h1 : Like w1 (Bi.dadd.eval s (Bi.dmul.eval w2 (Bi.dsub.eval (view h v.toNat (b : Nat))
      (Bi.dadd.eval m (Bi.dmul.eval q (Bi.dsub.eval (view h v.toNat (b : Nat)) m)))))) := by
        wp_vals; exact h1
  rw [dsub_right hm', dadd_left hm', dadd_left hs', dmul_left h2,
    times_comm (Bi.dsub.eval (view h v.toNat (b : Nat)) (view h mean.toNat (b : Nat)))] at h1
  refine store_col o pl 1 (by wp_vals; exact hs) lt (by decide) h1 fun _ o => ?_
  have st' := Part.all o rfl
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have dn := down (c := c) (by omega)
    have hv' := up8 hv (by omega)
    have hm'' := up8 hm (by omega)
    have hs'' := up8 hs (by omega)
    have hd' := up8 hd (by omega)
    have he' := up8 he (by omega)
    exact ⟨⟨rfl, rfl, b+1, hv', hm'', hs'', hd', he', by omega, by omega, st'⟩,
      by show (c - 1#64).toNat < c.toNat; omega⟩
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
    have e1 : b + 1 = n.toNat := by omega
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, Cols.done (e1 ▸ st')⟩

/-- **The machine code of `as_if_corr_columns` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads)
    (nans := [(0x3b80, 38), (0x3b8c, 36), (0x3b94, 34), (0x3b9c, 40)])
    (q := fun _ => body) Inv left first.eq (by decide +kernel) ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret hl p
    match args, hl with
    | [v, rec, mean, ssq, d, e, n], _ => exact first_wp X K v rec mean ssq d e n ret regs p
  · intro X h K args regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    match args, hl with
    | [v, rec, mean, ssq, d, e, n], _ =>
      match vs, hv with
      | [v', m', s', d', e', c, q], _ =>
        exact body_wp X h K v rec mean ssq d e n ret v' m' s' d' e' c q regs p inv

end CorrColumns

end AsIf.AArch64.Lines
