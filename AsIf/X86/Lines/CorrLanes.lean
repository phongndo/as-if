import AsIf.Machine.Lines.Corr
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_corr_lanes` in the x86-64 image keep the contract `Corr.Lanes`: they add all
rows to up to 32 pairs of columns side by side, in place, and change nothing else.

This is about the function in our image, which takes 9 of its arguments in a struct and works on the
state in place. The shipped `corr_lanes` has 11 arguments and works on a copy.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Corr
  AsIf.Machine.Lines.Corr.Lanes
open AsIf.Machine.Lines.Corr.Cross
  (far far_zero far_at far_on far_mul word_at steps_one much much_lt)

namespace CorrLanes

set_option maxRecDepth 100000

abbrev params : List (Nat × Tag) := [(7, .word), (6, .word), (2, .word)]

def self : HCallee := callee (X64.call ImageLoop.as_if_corr_lanes.offset params [] 0x30)

/-- What the loops keep. The registers of the caller are on the stack. -/
def kept : List (Nat × Val) := [(6, .node 6), (2, .node 2), (4, .plus 4 (2^64-48))]
def saved : List (Nat × Val) := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15),
  (2^64-24, .node 14), (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

/-- The next row: its number in `r12`, and its places in the panel at `r9`, `r10` and `r11`. What
stays is `x` in `rcx`, `xone` in `r8`, the step in `rbx` and in bytes in `r15`, the table in `r14`,
and the numbers of rows and lanes in `rax` and `rdi`. -/
def row : Head where
  vars := [(12, .word, 64), (9, .word, 64), (10, .word, 64), (11, .word, 64), (1, .word, 64),
    (8, .word, 64), (3, .word, 64), (15, .word, 64), (14, .word, 64), (0, .word, 64),
    (7, .word, 64)]
  regs := kept
  saved := saved

/-- The next lane: its number in `r13`, and the number of the one column in `xmm0`. -/
def cell : Head where
  vars := row.vars ++ [(13, .word, 64), (16, .d, 64)]
  regs := kept
  saved := saved

def heads : Heads := [(0x20e3, row), (0x20f8, row), (0x2114, cell)]
def nans : List (Nat × Nat) :=
  [(0x215e, 20), (0x2164, 24), (0x2180, 28), (0x219c, 24), (0x21b8, 20)]

abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 80
machine_literal nextB := run cfg 80 0x20e3 (row.state cfg)
machine_literal rowB := run cfg 80 0x20f8 (row.state cfg)
machine_literal cellB := run cfg 80 0x2114 (cell.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && nextB.all (Exit.goes cfg heads self.call)
  && rowB.all (Exit.goes cfg heads self.call) && cellB.all (Exit.goes cfg heads self.call)) = true
  := by decide +kernel

section
variable (l : Args) (state count : W64) (h : Heap)

/-- The registers of the loop over the rows. -/
def Regs (i p q r x o s d t m n : W64) : Prop :=
  p = far l.vy l.step i.toNat ∧ q = far l.ok l.step i.toNat ∧ r = far l.one l.step i.toNat ∧
    x = l.x ∧ o = l.xone ∧ s = l.step ∧ d = Bi.shl.eval l.step 3#64 ∧ t = l.table ∧ m = l.rows
      ∧ n = l.n

/-- `next` is 1 if the row is done. -/
def Row (next : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [i, p, q, r, x, o, s, d, t, m, n] => Regs l i p q r x o s d t m n ∧ i.toNat < l.rows.toNat ∧
      Rows h l state count (i.toNat + next) K
  | _ => False

def Cell (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [i, p, q, r, x, o, s, d, t, m, n, y, z] => Regs l i p q r x o s d t m n ∧
      i.toNat < l.rows.toNat ∧ view h l.xone.toNat (i.toNat*l.step.toNat : Nat) ≠ 0#64 ∧
      y.toNat < l.n.toNat ∧
      z = view h l.x.toNat (i.toNat*l.step.toNat : Nat) ∧ Cells h l state count i.toNat y.toNat K
  | _ => False

end

def Inv (as : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match as with
  | [a, state, count] => ∃ l, Good h a state count l ∧ match off with
    | 0x20e3 => Row l state count h 1 vs K
    | 0x20f8 => Row l state count h 0 vs K
    | 0x2114 => Cell l state count h vs K
    | _ => False
  | _ => False

/-- The rows that are left count more than the lanes. -/
def left (_ : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let n := vs.getD 10 0
  much n (vs.getD 9 0) (vs.getD 0 0).toNat (match off with
    | 0x20e3 => 4
    | 0x20f8 => n.toNat + 6
    | _ => n.toNat - (vs.getD 11 0).toNat + 4)

abbrev start (regs : Defs) (ret a state count : W64) : Defs :=
  Defs.start regs ret params [a, state, count]

abbrev Goal (X : HCtx) (h : Heap) (a state count : W64) (off : Nat) (vs : List W64) (K : Heap)
  : Post :=
  MeetsH cfg heads X.base self.call (post [a, state, count] h) fun off' us K' =>
    Inv [a, state, count] h off' us K' ∧
      left [a, state, count] h off' us K' < left [a, state, count] h off vs K

theorem first_wp (X : HCtx) (h : Heap) (a state count ret : W64) (regs : Defs)
    (p : pre [a, state, count] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (post [a, state, count] h)
      (Inv [a, state, count] h)) h (start regs ret a state count) := by
  obtain ⟨l, g⟩ := p
  have ra := g.fields.room
  have lr := g.rows
  have e := g.args
  have f (i : Nat) (v : Args → W64) (r : view h a.toNat (i : Nat) = v (args h a)) :
      view h a.toNat (i : Nat) = v l := e ▸ r
  have s0 : Rows h l state count 0 h := Cols.start.congr fun _ _ _ _ => rfl
  unfold first
  wp_go
  refine load_first g.fields 7 (by wp_addr rfl) (by decide) fun _ v => ?_
  rw [show view h a.toNat ((7 : Nat) : Int) = l.rows from by rw [e]; rfl] at v
  subst v
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [← e, show l.rows.toNat = 0 by omega]
    exact s0
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    wp_go
    refine load_first g.fields 0 (by wp_addr rfl) (by decide) fun _ v0 => ?_
    wp_go
    refine load_first g.fields 1 (by wp_addr rfl) (by decide) fun _ v1 => ?_
    wp_go
    refine load_first g.fields 2 (by wp_addr rfl) (by decide) fun _ v2 => ?_
    wp_go
    refine load_first g.fields 3 (by wp_addr rfl) (by decide) fun _ v3 => ?_
    wp_go
    refine load_first g.fields 4 (by wp_addr rfl) (by decide) fun _ v4 => ?_
    wp_go
    refine load_first g.fields 5 (by wp_addr rfl) (by decide) fun _ v5 => ?_
    wp_go
    refine load_first g.fields 6 (by wp_addr rfl) (by decide) fun _ v6 => ?_
    wp_go
    refine load_first g.fields 8 (by wp_addr rfl) (by decide) fun _ v8 => ?_
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold row
    wp_ends
    wp_prune
    wp_inline
    have z0 (q : W64) : q = far q l.step (0#64 : W64).toNat := far_zero.symm
    exact
      ⟨l, g,
      ⟨(f 2 (·.vy) rfl).trans (z0 _), (f 3 (·.ok) rfl).trans (z0 _), (f 4 (·.one) rfl).trans (z0 _),
      f 0 (·.x) rfl, f 1 (·.xone) rfl, f 5 (·.step) rfl, congrArg (Bi.shl.eval · 3#64)
        (f 5 (·.step) rfl), f 6 (·.table) rfl, rfl,
      f 8 (·.n) rfl⟩, z, s0⟩

theorem next_wp (X : HCtx) (h K : Heap) (a state count ret i p q r x o s d t m n : W64)
  (regs : Defs)
    (inv : Inv [a, state, count] h 0x20e3 [i, p, q, r, x, o, s, d, t, m, n] K) :
    nextB.wpH X (Goal X h a state count 0x20e3 [i, p, q, r, x, o, s, d, t, m, n] K) K
      ((start regs ret a state count).loop 128 [i, p, q, r, x, o, s, d, t, m, n]) := by
  obtain ⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, st⟩ := inv
  have lr := g.rows
  have i' := up1 (a := i) (by omega)
  unfold nextB
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [jump_eq, decide_eq_false_iff_not, Decidable.not_not] at z
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [← g.args, ← z, i']
    exact st
  · rename_i z
    wp_vals
    rw [jump_eq, decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold row
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨l, g, ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, i'.symm ▸ st⟩, ?_⟩
    · rw [i']; exact far_on 1 steps_one
    · rw [i']; exact far_on 1 steps_one
    · rw [i']; exact far_on 1 steps_one
    · show much l.n l.rows (i + 1#64).toNat (l.n.toNat + 6) < much l.n l.rows i.toNat 4
      rw [i']; exact much_lt lt (by omega)

theorem row_wp (X : HCtx) (h K : Heap) (a state count ret i p q r x o s d t m n : W64) (regs : Defs)
    (inv : Inv [a, state, count] h 0x20f8 [i, p, q, r, x, o, s, d, t, m, n] K) :
    rowB.wpH X (Goal X h a state count 0x20f8 [i, p, q, r, x, o, s, d, t, m, n] K) K
      ((start regs ret a state count).loop 128 [i, p, q, r, x, o, s, d, t, m, n]) := by
  obtain ⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, st⟩ := inv
  have lr := g.rows
  have ln := g.small
  obtain ⟨a0, p0⟩ := g.xone _ lt
  obtain ⟨a1, p1⟩ := g.x _ lt
  have r0 := a0.room
  have r1 := a1.room
  unfold rowB
  wp_go
  refine load_apart st a0 p0 0 (by wp_vals; rw [word_at rfl (by omega)]; rfl) (by decide)
    fun v e => ?_
  rw [view_on, Nat.add_zero] at e
  subst e
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    have z := Limb.zero_iff.1 z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold row
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, st.skip z⟩,
      Nat.add_lt_add_left (show 4 < l.n.toNat + 6 by omega) _⟩
  · rename_i z
    wp_vals
    have z := Limb.zero_ne.1 z
    wp_go
    wp_branch
    · rename_i y
      wp_vals
      rw [x86_pos (by omega), decide_eq_false_iff_not] at y
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold row
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, st.none (by omega)⟩,
        Nat.add_lt_add_left (show 4 < l.n.toNat + 6 by omega) _⟩
    · rename_i y
      wp_vals
      rw [x86_pos (by omega), decide_eq_true_eq] at y
      wp_go
      refine load_apart st a1 p1 0 (by wp_vals; rw [word_at rfl (by omega)]; rfl) (by decide)
        fun v e => ?_
      rw [view_on, Nat.add_zero] at e
      subst e
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold cell row
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, z, y, rfl,
        Cols.begin st⟩, Nat.add_lt_add_left (show l.n.toNat - 0 + 4 < l.n.toNat + 6 by omega) _⟩

theorem cell_wp (X : HCtx) (h K : Heap)
    (a state count ret i p q r x o s d t m n b z : W64) (regs : Defs)
    (inv : Inv [a, state, count] h 0x2114 [i, p, q, r, x, o, s, d, t, m, n, b, z] K) :
    cellB.wpH X (Goal X h a state count 0x2114 [i, p, q, r, x, o, s, d, t, m, n, b, z] K) K
      ((start regs ret a state count).loop 128 [i, p, q, r, x, o, s, d, t, m, n, b, z]) := by
  obtain ⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, one', ly, hz, st⟩ := inv
  have lr := g.rows
  have ln := g.small
  have pl := g.out
  obtain ⟨a2, p2⟩ := g.vy _ lt
  obtain ⟨a3, p3⟩ := g.ok _ lt
  obtain ⟨a4, p4⟩ := g.one _ lt
  obtain ⟨R, ⟨a6, p6⟩, bound⟩ := g.table
  have bound := bound _ lt _ ly
  rw [lane_next one'] at bound
  have r2 := a2.room
  have r3 := a3.room
  have r4 := a4.room
  have r6 := a6.room
  have s4 : state.toNat + 256*4 + _ ≤ _ := (pl.room 4 (by decide)).room
  have sc : count.toNat + _ ≤ _ := (pl.room 5 (by decide)).room
  have e2 := indexed (i := b) (far_at (q := l.vy) (step := l.step) (k := i.toNat) (by omega))
    (by omega)
  have e3 := indexed (i := b) (far_at (q := l.ok) (step := l.step) (k := i.toNat) (by omega))
    (by omega)
  have e4 := indexed (i := b) (far_at (q := l.one) (step := l.step) (k := i.toNat) (by omega))
    (by omega)
  have ec := indexed (a := count) (i := b) rfl (by omega)
  have hf := indexed (a := state) (i := b) rfl (by omega)
  have f1 : (Bi.add.eval state (Bi.shl.eval b 3#64) + 256#64).toNat =
      state.toNat + 256*1 + 8*b.toNat :=
    shift hf (by omega) (by simp only [BitVec.reduceToInt]; omega)
  have f2 : (Bi.add.eval state (Bi.shl.eval b 3#64) + 512#64).toNat =
      state.toNat + 256*2 + 8*b.toNat :=
    shift hf (by omega) (by simp only [BitVec.reduceToInt]; omega)
  have f3 : (Bi.add.eval state (Bi.shl.eval b 3#64) + 768#64).toNat =
      state.toNat + 256*3 + 8*b.toNat :=
    shift hf (by omega) (by simp only [BitVec.reduceToInt]; omega)
  have f4 : (Bi.add.eval state (Bi.shl.eval b 3#64) + 1024#64).toNat =
      state.toNat + 256*4 + 8*b.toNat :=
    shift hf (by omega) (by simp only [BitVec.reduceToInt]; omega)
  have o := Cols.part st b.toNat (fun c => lane h l state count b.toNat (i.toNat+1) c)
  unfold cellB
  wp_go
  refine load_apart o a4 p4 b.toNat (by wp_vals; exact e4) ly fun w ew => ?_
  rw [view_on] at ew
  wp_go
  refine load_col o pl 5 (by wp_vals; exact ec) ly (by decide) rfl fun v5 h5 => ?_
  rw [stage_at] at h5
  replace h5 : v5 = lane h l state count b.toNat i.toNat 5 := h5
  wp_go
  refine load_col o pl 0 (by wp_vals; exact hf) ly (by decide) rfl fun v0 h0 => ?_
  rw [stage_at] at h0
  replace h0 : Like v0 (lane h l state count b.toNat i.toNat 0) := h0
  wp_go
  refine load_col o pl 1 (by wp_vals; exact f1) ly (by decide) rfl fun v1 h1 => ?_
  rw [stage_at] at h1
  replace h1 : Like v1 (lane h l state count b.toNat i.toNat 1) := h1
  wp_go
  refine load_apart o a3 p3 b.toNat (by wp_vals; exact e3) ly fun k ek => ?_
  rw [view_on] at ek
  wp_go
  refine load_apart o a2 p2 b.toNat (by wp_vals; exact e2) ly fun y ey => ?_
  rw [view_on] at ey
  rw [← h5, ← ew, ← ey, ← ek] at bound
  have tb := indexed (a := l.table) (i := w + v5) rfl
    (by rw [BitVec.add_comm]; have : (v5 + w).toNat < R := bound; omega)
  wp_go
  refine load_apart o a6 p6 (w + v5).toNat (by wp_vals; exact tb)
    (by rw [BitVec.add_comm]; exact bound) fun u eu => ?_
  have key : ∀ c, lane h l state count b.toNat (i.toNat+1) c =
      next z y k u (v5 + w) (lane h l state count b.toNat i.toNat) c := fun c => by
    rw [lane_next one', ← h5, ← ew, ← ey, ← ek, ← hz, eu, BitVec.add_comm w v5]
  wp_go
  rename_i w0 g0 _ _ _ _
  replace g0 : Like w0 (lane h l state count b.toNat (i.toNat+1) 0) := by
    rw [key]
    refine Like.trans (v := Bi.dadd.eval v0 (Bi.dmul.eval (Bi.dmul.eval (Bi.dsub.eval z v0) k) u))
      (by wp_vals; exact g0) (.inl ?_)
    rw [dsub_right h0, dadd_left h0]
    simp only [next, times_comm]
  refine store_col o pl 0 (by wp_vals; exact hf) ly (by decide) g0 fun _ o => ?_
  wp_go
  rename_i w1 g1 _ _ _ _
  replace g1 : Like w1 (lane h l state count b.toNat (i.toNat+1) 1) := by
    rw [key]
    refine Like.trans (v := Bi.dadd.eval v1 (Bi.dmul.eval u (Bi.dmul.eval k (Bi.dsub.eval y v1))))
      (by wp_vals; exact g1) (.inl ?_)
    rw [dsub_right h1, dadd_left h1]
    simp only [next, times_comm]
  refine store_col o pl 1 (by wp_vals; exact f1) ly (by decide) g1 fun _ o => ?_
  wp_go
  refine load_col o pl 2 (by wp_vals; exact f2) ly (by decide) rfl fun v2 h2 => ?_
  rw [stage_at] at h2
  replace h2 : Like v2 (lane h l state count b.toNat i.toNat 2) := h2
  wp_go
  rename_i w2 g2 _ _ _ _
  replace g2 : Like w2 (lane h l state count b.toNat (i.toNat+1) 2) := by
    rw [key]
    refine Like.trans
      (v := Bi.dadd.eval (Bi.dmul.eval (Bi.dmul.eval (Bi.dsub.eval z v0) k) (Bi.dsub.eval z w0)) v2)
      (by wp_vals; exact g2) (.inl ?_)
    rw [dsub_right g0, key, dsub_right h0, dadd_right h2]
    simp only [next, times_comm, plus_comm]
  refine store_col o pl 2 (by wp_vals; exact f2) ly (by decide) g2 fun _ o => ?_
  wp_go
  refine load_col o pl 3 (by wp_vals; exact f3) ly (by decide) rfl fun v3 h3 => ?_
  rw [stage_at] at h3
  replace h3 : Like v3 (lane h l state count b.toNat i.toNat 3) := h3
  wp_go
  rename_i w3 g3 _ _ _ _
  replace g3 : Like w3 (lane h l state count b.toNat (i.toNat+1) 3) := by
    rw [key]
    refine Like.trans
      (v := Bi.dadd.eval (Bi.dmul.eval (Bi.dmul.eval k (Bi.dsub.eval y v1)) (Bi.dsub.eval y w1)) v3)
      (by wp_vals; exact g3) (.inl ?_)
    rw [dsub_right g1, key, dsub_right h1, dadd_right h3]
    simp only [next, times_comm, plus_comm]
  refine store_col o pl 3 (by wp_vals; exact f3) ly (by decide) g3 fun _ o => ?_
  wp_go
  refine load_col o pl 4 (by wp_vals; exact f4) ly (by decide) rfl fun v4 h4 => ?_
  rw [stage_at] at h4
  replace h4 : Like v4 (lane h l state count b.toNat i.toNat 4) := h4
  wp_go
  refine store_col o pl 5 (by wp_vals; exact ec) ly (by decide) ?_ fun _ o => ?_
  · show _ = lane h l state count b.toNat (i.toNat+1) 5
    rw [lane_next one', ← h5, ← ew]
    wp_vals
    exact BitVec.add_comm ..
  wp_go
  rename_i w4 g4 _ _ _ _
  replace g4 : Like w4 (lane h l state count b.toNat (i.toNat+1) 4) := by
    rw [key]
    refine Like.trans
      (v := Bi.dadd.eval (Bi.dmul.eval (Bi.dmul.eval k (Bi.dsub.eval y v1)) (Bi.dsub.eval z w0)) v4)
      (by wp_vals; exact g4) (.inl ?_)
    rw [dsub_right g0, key, dsub_right h1, dadd_right h4]
    simp only [next, times_comm, plus_comm]
  refine store_col o pl 4 (by wp_vals; exact f4) ly (by decide) g4 fun _ o => ?_
  have st' : Cells h l state count i.toNat (b.toNat+1) _ := Part.all o rfl
  have b' := up1 (a := b) (by omega)
  wp_go
  wp_branch
  · rename_i c
    wp_vals
    rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at c
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold cell row
    wp_ends
    wp_prune
    wp_inline
    refine
      ⟨⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, one', by omega, rfl, b'.symm ▸
      st'⟩, Nat.add_lt_add_left (show
        l.n.toNat - (b + 1#64).toNat + 4 < l.n.toNat - b.toNat + 4 by omega) _⟩
  · rename_i c
    wp_vals
    rw [Limb.x86_last, ← BitVec.toNat_inj] at c
    have e1 : b.toNat + 1 = l.n.toNat := by omega
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold row
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨l, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, lt, Cols.done (e1 ▸ st')⟩,
      Nat.add_lt_add_left (show 4 < l.n.toNat - b.toNat + 4 by omega) _⟩

/-- The program behind each head. -/
noncomputable def bodies (off : Nat) : Prog :=
  cond (Nat.beq off 0x20e3) nextB (cond (Nat.beq off 0x20f8) rowB cellB)

/-- **The machine code of `as_if_corr_lanes` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := bodies) Inv left first.eq (by decide +kernel)
    ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨nextB.eq, by decide +kernel⟩
    · exact ⟨rowB.eq, by decide +kernel⟩
    · exact ⟨cellB.eq, by decide +kernel⟩
  · intro X K as regs ret hl p
    match as, hl with
    | [a, state, count], _ => exact first_wp X K a state count ret regs p
  · intro X h K as regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match as, hl with
    | [a, state, count], _ =>
      rcases hd with rfl | rfl | rfl
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _], _ =>
          exact next_wp X h K a state count ret _ _ _ _ _ _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _], _ =>
          exact row_wp X h K a state count ret _ _ _ _ _ _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact cell_wp X h K a state count ret _ _ _ _ _ _ _ _ _ _ _ _ _ regs inv

end CorrLanes

end AsIf.X86.Lines
