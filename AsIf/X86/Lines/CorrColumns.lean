import AsIf.Machine.Lines.Corr
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_corr_columns` in the x86-64 image keep the contract `Corr.Columns`: they add
one row to the means and the sums of squares of the columns, and leave the distances for the pairs.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Corr
  AsIf.Machine.Lines.Corr.Columns

namespace CorrColumns

set_option maxRecDepth 100000

abbrev args : List (Nat × Tag) :=
  [(7, .word), (16, .d), (6, .word), (2, .word), (1, .word), (8, .word), (9, .word)]

def self : HCallee := callee (X64.call ImageLoop.as_if_corr_columns.offset args [])

/-- The number of columns that are done in `rax`, and `rec` in `xmm0`. -/
def head : Head where
  vars := [(0, .word, 64), (16, .d, 64)]
  regs := [(7, .node 7), (6, .node 6), (2, .node 2), (1, .node 1), (8, .node 8), (9, .node 9),
    (4, .node 4)] ++ X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x1ee7, head)]
abbrev cfg : Cfg := Lines.cfg self.call heads
  [(0x1efd, 24), (0x1f02, 28), (0x1f14, 20), (0x1f1a, 24)]

machine_literal first := cfg.prog self.call.args 50
machine_literal body := run cfg 50 0x1ee7 (head.state cfg)

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [v, rec, mean, ssq, d, e, n], [b, q] => off = 0x1ee7 ∧ q = rec ∧ b.toNat < n.toNat ∧
      Stage h v rec mean ssq d e n b.toNat K
  | _, _ => False

def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 6 0).toNat - (vs.getD 0 0).toNat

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
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, Cols.start.congr fun c _ i li => ?_⟩
    omega
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, rfl, z, Cols.start.begin⟩

theorem body_wp (X : HCtx) (h K : Heap) (v rec mean ssq d e n ret b q : W64) (regs : Defs)
    (p : pre [v, rec, mean, ssq, d, e, n] h)
    (inv : Inv [v, rec, mean, ssq, d, e, n] h 0x1ee7 [b, q] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (post [v, rec, mean, ssq, d, e, n] h)
      fun off us K' => Inv [v, rec, mean, ssq, d, e, n] h off us K' ∧
        left [v, rec, mean, ssq, d, e, n] h off us K' < left [v, rec, mean, ssq, d, e, n] h 0x1ee7
          [b, q] K) K
      ((Defs.start regs ret args [v, rec, mean, ssq, d, e, n]).loop 128 [b, q]) := by
  obtain ⟨sm, av, pl, ap⟩ := p
  obtain ⟨-, rfl, lt, st⟩ := inv
  have rv := av.room
  have r0 : mean.toNat + _ ≤ _ := (pl.room 0 (by decide)).room
  have r1 : ssq.toNat + _ ≤ _ := (pl.room 1 (by decide)).room
  have r2 : d.toNat + _ ≤ _ := (pl.room 2 (by decide)).room
  have r3 : e.toNat + _ ≤ _ := (pl.room 3 (by decide)).room
  have a := indexed (a := v) (i := b) rfl (by omega)
  have a0 := indexed (a := mean) (i := b) rfl (by omega)
  have a1 := indexed (a := ssq) (i := b) rfl (by omega)
  have a2 := indexed (a := d) (i := b) rfl (by omega)
  have a3 := indexed (a := e) (i := b) rfl (by omega)
  have o := Cols.part st b.toNat (new h v q mean ssq · b.toNat)
  unfold body
  wp_go
  refine load_apart o av ap b.toNat (by wp_vals; exact a) lt fun x hx => ?_
  wp_go
  refine load_col o pl 0 (by wp_vals; exact a0) lt (by decide) rfl
    fun m hm => ?_
  rw [stage_at] at hm
  replace hm : Like m (view h mean.toNat (b.toNat : Nat)) := hm
  wp_go
  rename_i w0 h0 _ _ _ _
  replace h0 : Like w0 (Bi.dadd.eval m (Bi.dmul.eval q
      (Bi.dsub.eval (view h v.toNat (b.toNat : Nat)) m))) := by wp_vals; exact h0
  rw [dsub_right hm, dadd_left hm] at h0
  refine store_col o pl 0 (by wp_vals; exact a0) lt (by decide) h0
    fun _ o => ?_
  wp_go
  rename_i w2 h2 _ _ _ _
  replace h2 : Like w2 (Bi.dsub.eval (view h v.toNat (b.toNat : Nat)) m) := by wp_vals; exact h2
  rw [dsub_right hm] at h2
  refine store_col o pl 2 (by wp_vals; exact a2) lt (by decide) h2
    fun _ o => ?_
  wp_go
  refine load_col o pl 1 (by wp_vals; exact a1) lt (by decide) rfl
    fun s hs => ?_
  rw [stage_at] at hs
  replace hs : Like s (view h ssq.toNat (b.toNat : Nat)) := hs
  wp_go
  rename_i w3 h3 _ _ _ _
  replace h3 : Like w3 (Bi.dsub.eval (view h v.toNat (b.toNat : Nat)) w0) := by wp_vals; exact h3
  rw [dsub_right h0] at h3
  refine store_col o pl 3 (by wp_vals; exact a3) lt (by decide) h3
    fun _ o => ?_
  wp_go
  rename_i w1 h1 _ _ _ _
  replace h1 : Like w1 (Bi.dadd.eval (Bi.dmul.eval w2 (Bi.dsub.eval
    (view h v.toNat (b.toNat : Nat)) w0)) s) := by wp_vals; exact h1
  rw [dsub_right h0, dadd_right hs, dmul_left h2, plus_comm, times_comm (Bi.dsub.eval
    (view h v.toNat (b.toNat : Nat)) (view h mean.toNat (b.toNat : Nat)))] at h1
  refine store_col o pl 1 (by wp_vals; exact a1) lt (by decide) h1
    fun _ o => ?_
  have st' := Part.all o rfl
  have b' := up1 (a := b) (by omega)
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨rfl, rfl, by omega, ?_⟩, ?_⟩
    · rw [b']; exact st'
    · show n.toNat - (b + 1#64).toNat < n.toNat - b.toNat
      omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last, ← BitVec.toNat_inj] at z
    have e1 : b.toNat + 1 = n.toNat := by omega
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, Cols.done (e1 ▸ st')⟩

/-- **The machine code of `as_if_corr_columns` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads)
    (nans := [(0x1efd, 24), (0x1f02, 28), (0x1f14, 20), (0x1f1a, 24)])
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
      | [b, q], _ => exact body_wp X h K v rec mean ssq d e n ret b q regs p inv

end CorrColumns

end AsIf.X86.Lines
