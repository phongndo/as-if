import AsIf.Machine.Lines.Corr
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_corr_cross` in the AArch64 image keep the contract `Corr.Cross`: they add the
products of a block of rows to the sums, in the order of the rows, and change nothing else.

There is a loop over four rows at a time and one over single rows, each with a loop over the sums.
-/

namespace AsIf.AArch64.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Corr
  AsIf.Machine.Lines.Corr.Cross

namespace CorrCross

set_option maxRecDepth 100000

abbrev args : List (Nat × Tag) :=
  [(0, .word), (1, .word), (2, .word), (3, .word), (4, .word), (5, .word)]

def self : HCallee := callee (A64.call ImageLoop.as_if_corr_cross.offset args [])

def kept : List (Nat × Val) :=
  [(0, .node 0), (1, .node 1), (2, .node 2), (3, .node 3), (4, .node 4),
  (5, .node 5), (30, .node 30), (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

/-- `x8` rows are done, and the others are done one by one. -/
def tail : Head where
  vars := [(8, .word, 64)]
  regs := kept

/-- The next single row: its number in `x8`, its address in `x9`, and the size of a row in `x10`. -/
def one : Head where
  vars := tail.vars ++ [(9, .word, 64), (10, .word, 64)]
  regs := kept

/-- The next sum at `x11`, the next number at `x12`, `x13` sums to do, and the weight in `d0`. -/
def oneIn : Head where
  vars := one.vars ++ [(11, .word, 64), (12, .word, 64), (13, .word, 64), (32, .d, 64)]
  regs := kept

/-- Behind four rows: `x8` rows are done, the last four start at `x12`, and `x9`, `x10` and `x11`
have the sizes of 3, 4 and 2 rows. -/
def next : Head where
  vars := [(8, .word, 64), (9, .word, 64), (10, .word, 64), (11, .word, 64), (12, .word, 64)]
  regs := kept

/-- The next four rows: `x8` rows are done, and `x13` is that number and 4. -/
def four : Head where
  vars := next.vars ++ [(13, .word, 64)]
  regs := kept

/-- The next sum at `x13`, its first number at `x14`, `x15` sums to do, and the weights in `d0` to
`d3`. -/
def fourIn : Head where
  vars := next.vars ++ [(14, .word, 64), (13, .word, 64), (15, .word, 64), (32, .d, 64),
    (34, .d, 64), (36, .d, 64), (38, .d, 64)]
  regs := kept

def heads : Heads := [(0x3bb4, tail), (0x3bcc, one), (0x3be0, oneIn), (0x3c30, next),
  (0x3c40, four), (0x3c88, fourIn)]
def nans : List (Nat × Nat) := [(0x3bf4, 34), (0x3cc4, 40)]

abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 60
machine_literal tailB := run cfg 60 0x3bb4 (tail.state cfg)
machine_literal oneB := run cfg 60 0x3bcc (one.state cfg)
machine_literal oneInB := run cfg 60 0x3be0 (oneIn.state cfg)
machine_literal nextB := run cfg 60 0x3c30 (next.state cfg)
machine_literal fourB := run cfg 60 0x3c40 (four.state cfg)
machine_literal fourInB := run cfg 60 0x3c88 (fourIn.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && tailB.all (Exit.goes cfg heads self.call)
  && oneB.all (Exit.goes cfg heads self.call) && oneInB.all (Exit.goes cfg heads self.call)
  && nextB.all (Exit.goes cfg heads self.call) && fourB.all (Exit.goes cfg heads self.call)
  && fourInB.all (Exit.goes cfg heads self.call)) = true := by decide +kernel

section
variable (c m w step rows n : W64) (h : Heap)

/-- The sizes of 3, 4 and 2 rows. -/
def Sizes (d3 d4 d2 : W64) : Prop :=
  d3 = Bi.shl.eval (Bi.add.eval step (Bi.shl.eval step 1#64)) 3#64 ∧ d4 = Bi.shl.eval step 5#64 ∧
    d2 = Bi.shl.eval step 4#64

def Tail (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r] => Rows h c m w step rows n r.toNat K
  | _ => False

def One (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, p, d] => r.toNat < rows.toNat ∧ 1 ≤ n.toNat ∧ p = far m step r.toNat ∧
      d = Bi.shl.eval step 3#64 ∧ Rows h c m w step rows n r.toNat K
  | _ => False

def OneIn (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, p, d, o, a, t, z] => p = far m step r.toNat ∧ d = Bi.shl.eval step 3#64 ∧
      ∃ y, o.toNat = c.toNat + 8*y ∧ a.toNat = m.toNat + 8*(r.toNat*step.toNat) + 8*y ∧
        t.toNat + y = n.toNat ∧ z = view h w.toNat (r.toNat*step.toNat : Nat) ∧
        Part h c m w step rows n r.toNat 1 y K
  | _ => False

def Next (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, d3, d4, d2, p] => Sizes step d3 d4 d2 ∧ ∃ s, r.toNat = s + 4 ∧ s % 4 = 0 ∧
      p = far m step s ∧ Rows h c m w step rows n (s+4) K
  | _ => False

def Four (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, d3, d4, d2, p, r4] => Sizes step d3 d4 d2 ∧ r4.toNat = r.toNat + 4 ∧
      r.toNat + 4 ≤ rows.toNat ∧ r.toNat % 4 = 0 ∧ p = far m step r.toNat ∧
      Rows h c m w step rows n r.toNat K
  | _ => False

def FourIn (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, d3, d4, d2, p, a, o, t, z0, z1, z2, z3] => Sizes step d3 d4 d2 ∧ ∃ s y, r.toNat = s + 4 ∧
      s % 4 = 0 ∧ p = far m step s ∧ a.toNat = m.toNat + 8*(s*step.toNat) + 8*y ∧
      o.toNat = c.toNat + 8*y ∧ t.toNat + y = n.toNat ∧
      z0 = view h w.toNat (s*step.toNat : Nat) ∧ z1 = view h w.toNat ((s+1)*step.toNat : Nat) ∧
      z2 = view h w.toNat ((s+2)*step.toNat : Nat) ∧ z3 = view h w.toNat ((s+3)*step.toNat : Nat) ∧
      Part h c m w step rows n s 4 y K
  | _ => False

end

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [c, m, w, step, rows, n] => match off with
    | 0x3bb4 => Tail c m w step rows n h vs K
    | 0x3bcc => One c m w step rows n h vs K
    | 0x3be0 => OneIn c m w step rows n h vs K
    | 0x3c30 => Next c m w step rows n h vs K
    | 0x3c40 => Four c m w step rows n h vs K
    | 0x3c88 => FourIn c m w step rows n h vs K
    | _ => False
  | _ => False

/-- The rows that are left count more than the sums. -/
def left (args : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let n := args.getD 5 0
  much n (args.getD 4 0) (vs.getD 0 0).toNat (match off with
    | 0x3bb4 => n.toNat + 5
    | 0x3bcc => n.toNat + 4
    | 0x3be0 => (vs.getD 5 0).toNat
    | 0x3c30 => n.toNat + 8
    | 0x3c40 => n.toNat + 6
    | _ => (vs.getD 7 0).toNat + n.toNat + 10)

abbrev start (regs : Defs) (ret c m w step rows n : W64) : Defs :=
  Defs.start regs ret args [c, m, w, step, rows, n]

abbrev Goal (X : HCtx) (h : Heap) (c m w step rows n : W64) (off : Nat) (vs : List W64) (K : Heap)
  : Post :=
  MeetsH cfg heads X.base self.call (post [c, m, w, step, rows, n] h) fun off' us K' =>
    Inv [c, m, w, step, rows, n] h off' us K' ∧
      left [c, m, w, step, rows, n] h off' us K' < left [c, m, w, step, rows, n] h off vs K

theorem first_wp (X : HCtx) (h : Heap) (c m w step rows n ret : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (post [c, m, w, step, rows, n] h)
      (Inv [c, m, w, step, rows, n] h)) h (start regs ret c m w step rows n) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  have z0 : (0#64 : W64).toNat = 0 := rfl
  have s0 : Rows h c m w step rows n 0 h := ⟨Nat.zero_le _, Out.start.congr fun _ _ => rfl⟩
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_four lr, decide_eq_false_iff_not] at z
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold four next
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, by omega, rfl, far_zero.symm, s0⟩
  · rename_i z
    wp_vals
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold tail
    wp_ends
    wp_prune
    wp_inline
    exact s0

theorem tail_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h) (inv : Tail c m w step rows n h [r] K) :
    tailB.wpH X (Goal X h c m w step rows n 0x3bb4 [r] K) K
      ((start regs ret c m w step rows n).loop 128 [r]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  have le := inv.1
  unfold tailB
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_tail ln (by omega) lr, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    by_cases e : r.toNat = rows.toNat
    · exact e ▸ inv.2
    · exact (inv.none (by omega) (Nat.le_refl _)).2
  · rename_i z
    wp_vals
    rw [arm_tail ln (by omega) lr, decide_eq_true_eq] at z
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold one tail
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨z.2, z.1, far_mul rfl, rfl, inv⟩,
      Nat.add_lt_add_left (show n.toNat + 4 < n.toNat + 5 by omega) _⟩

theorem one_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r q d : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h) (inv : One c m w step rows n h [r, q, d] K) :
    oneB.wpH X (Goal X h c m w step rows n 0x3bcc [r, q, d] K) K
      ((start regs ret c m w step rows n).loop 128 [r, q, d]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨lt, n1, rfl, rfl, st⟩ := inv
  obtain ⟨⟨am, pm⟩, aw, pw⟩ := ar r.toNat lt
  have rm := am.room
  have rw' := aw.room
  unfold oneB
  wp_go
  refine load_at st.2 aw pw w.toNat (r.toNat*step.toNat : Nat)
    (by wp_vals; rw [word_at rfl (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  unfold Prog.wpH
  refine MeetsH.head rfl rfl ?_
  unfold oneIn one tail
  wp_ends
  wp_prune
  wp_inline
  exact ⟨⟨rfl, rfl, 0, rfl, far_at (by omega), rfl, rfl, st.part n1 lt⟩,
    Nat.add_lt_add_left (show n.toNat < n.toNat + 4 by omega) _⟩

theorem oneIn_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r q d o a t z : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h)
    (inv : OneIn c m w step rows n h [r, q, d, o, a, t, z] K) :
    oneInB.wpH X (Goal X h c m w step rows n 0x3be0 [r, q, d, o, a, t, z] K) K
      ((start regs ret c m w step rows n).loop 128 [r, q, d, o, a, t, z]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨rfl, rfl, y, ho, ha, ht, rfl, le, ly, st⟩ := inv
  obtain ⟨⟨am, pm⟩, aw, pw⟩ := ar r.toNat le
  have rc := ac.room
  have rm := am.room
  unfold oneInB
  wp_go
  refine load_at st am pm m.toNat ((r.toNat*step.toNat : Nat) + (y : Int))
    (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_own st ac y (by wp_vals; exact ho) ly mix_at fun u hu => ?_
  wp_go
  rename_i v hv
  replace hv : Like v (row h c m w step (r.toNat+1) y) := by
    rw [row_next, ← dadd_left hu]
    wp_vals
    exact hv
  refine store_at st ac y (by wp_vals; exact ho) ly hv fun K' st' => ?_
  replace st' := mix_next st'
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold oneIn one tail
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have dn := down (c := t) (by omega)
    have ho' := up8 ho (by omega)
    have ha' := up8 ha (by omega)
    exact ⟨⟨rfl, rfl, y+1, ho', ha', by omega, rfl, le, by omega, st'⟩,
      Nat.add_lt_add_left (show (t - 1#64).toNat < t.toNat by omega) _⟩
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_true_eq] at g
    have e1 : y + 1 = n.toNat := by omega
    have st1 : Rows h c m w step rows n (r.toNat+1) K' := ⟨le, mix_done (e1 ▸ st')⟩
    have r1 := up1 (a := r) (by omega)
    wp_go
    wp_branch
    · rename_i g
      wp_vals
      rw [Limb.arm_ne, ne_eq, ← BitVec.toNat_inj] at g
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold one tail
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨by omega, by omega, ?_, rfl, r1.symm ▸ st1⟩, ?_⟩
      · rw [r1]; exact far_on 1 steps_one
      · show much n rows (r + 1#64).toNat (n.toNat + 4) < much n rows r.toNat t.toNat
        rw [r1]; exact much_lt le (by omega)
    · rename_i g
      wp_vals
      rw [Limb.arm_eq, ← BitVec.toNat_inj] at g
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, g ▸ r1.symm ▸ st1.2⟩

theorem next_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r d3 d4 d2 q : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h) (inv : Next c m w step rows n h [r, d3, d4, d2, q] K) :
    nextB.wpH X (Goal X h c m w step rows n 0x3c30 [r, d3, d4, d2, q] K) K
      ((start regs ret c m w step rows n).loop 128 [r, d3, d4, d2, q]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨⟨rfl, rfl, rfl⟩, s, hr, h4, rfl, st⟩ := inv
  have le := st.1
  have r4 : (r + 4#64).toNat = r.toNat + 4 := shift rfl (by omega)
    (by simp only [BitVec.reduceToInt]; omega)
  unfold nextB
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [arm_over (by omega) lr, decide_eq_false_iff_not] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold tail
    wp_ends
    wp_prune
    wp_inline
    exact ⟨show Rows h c m w step rows n r.toNat K from hr ▸ st,
      Nat.add_lt_add_left (show n.toNat + 5 < n.toNat + 8 by omega) _⟩
  · rename_i g
    wp_vals
    rw [arm_over (by omega) lr, decide_eq_true_eq] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold four next
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨⟨rfl, rfl, rfl⟩, r4, by omega, by omega, ?_, hr ▸ st⟩,
      Nat.add_lt_add_left (show n.toNat + 6 < n.toNat + 8 by omega) _⟩
    rw [hr]; exact far_on 4 steps_four

theorem four_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r d3 d4 d2 q r' : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h) (inv : Four c m w step rows n h [r, d3, d4, d2, q, r'] K) :
    fourB.wpH X (Goal X h c m w step rows n 0x3c40 [r, d3, d4, d2, q, r'] K) K
      ((start regs ret c m w step rows n).loop 128 [r, d3, d4, d2, q, r']) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨⟨rfl, rfl, rfl⟩, hr, le, h4, rfl, st⟩ := inv
  unfold fourB
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [arm_one ln, decide_eq_false_iff_not] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold next
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨⟨rfl, rfl, rfl⟩, r.toNat, hr, h4, rfl, st.none (by omega) le⟩, ?_⟩
    show much n rows r'.toNat (n.toNat + 8) < much n rows r.toNat (n.toNat + 6)
    rw [hr]; exact much_lt le (by omega)
  · rename_i g
    wp_vals
    rw [arm_one ln, decide_eq_true_eq] at g
    obtain ⟨⟨m0, -⟩, a0, p0⟩ := ar r.toNat (by omega)
    obtain ⟨-, a1, p1⟩ := ar (r.toNat+1) (by omega)
    obtain ⟨-, a2, p2⟩ := ar (r.toNat+2) (by omega)
    obtain ⟨-, a3, p3⟩ := ar (r.toNat+3) (by omega)
    have rm := m0.room
    have r0 := a0.room
    have r1 := a1.room
    have r2 := a2.room
    have r3 := a3.room
    wp_go
    refine load_at st.2 a0 p0 w.toNat (r.toNat*step.toNat : Nat)
      (by wp_vals; rw [word_at rfl (by omega)]; omega) (by omega) fun _ e => ?_
    subst e
    wp_go
    refine load_at st.2 a1 p1 w.toNat ((r.toNat+1)*step.toNat : Nat)
      (by wp_vals; rw [word_at (or_low h4 (j := 1) (by decide)) (by omega)]; omega) (by omega)
      fun _ e => ?_
    subst e
    wp_go
    refine load_at st.2 a2 p2 w.toNat ((r.toNat+2)*step.toNat : Nat)
      (by wp_vals; rw [word_at (or_low h4 (j := 2) (by decide)) (by omega)]; omega) (by omega)
      fun _ e => ?_
    subst e
    wp_go
    refine load_at st.2 a3 p3 w.toNat ((r.toNat+3)*step.toNat : Nat)
      (by wp_vals; rw [word_at (or_low h4 (j := 3) (by decide)) (by omega)]; omega) (by omega)
      fun _ e => ?_
    subst e
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold fourIn next
    wp_ends
    wp_prune
    wp_inline
    refine
      ⟨⟨⟨rfl, rfl, rfl⟩, r.toNat, 0, hr, h4, rfl, far_at (by omega), rfl, rfl, rfl, rfl, rfl, rfl,
      st.part g le⟩, ?_⟩
    show much n rows r'.toNat (n.toNat + n.toNat + 10) < much n rows r.toNat (n.toNat + 6)
    rw [hr]; exact much_lt le (by omega)

theorem fourIn_wp (X : HCtx) (h K : Heap)
    (c m w step rows n ret r d3 d4 d2 q a o t z0 z1 z2 z3 : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h)
    (inv : FourIn c m w step rows n h [r, d3, d4, d2, q, a, o, t, z0, z1, z2, z3] K) :
    fourInB.wpH X
      (Goal X h c m w step rows n 0x3c88 [r, d3, d4, d2, q, a, o, t, z0, z1, z2, z3] K) K
      ((start regs ret c m w step rows n).loop 128
        [r, d3, d4, d2, q, a, o, t, z0, z1, z2, z3]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨⟨rfl, rfl, rfl⟩, s, y, hr, h4, rfl, ha, ho, ht, rfl, rfl, rfl, rfl, le, ly, st⟩ := inv
  obtain ⟨⟨a0, p0⟩, -⟩ := ar s (by omega)
  obtain ⟨⟨a1, p1⟩, -⟩ := ar (s+1) (by omega)
  obtain ⟨⟨a2, p2⟩, -⟩ := ar (s+2) (by omega)
  obtain ⟨⟨a3, p3⟩, -⟩ := ar (s+3) (by omega)
  have rc := ac.room
  have r0 := a0.room
  have r1 := a1.room
  have r2 := a2.room
  have r3 := a3.room
  have e1 := row_at 1 ha steps_one (by omega)
  have e2 := row_at 2 ha steps_two (by omega)
  have e3 := row_at 3 ha steps_three (by omega)
  unfold fourInB
  wp_go
  refine load_at st a0 p0 m.toNat ((s*step.toNat : Nat) + (y : Int))
    (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_own st ac y (by wp_vals; exact ho) ly mix_at fun u hu => ?_
  wp_go
  refine load_at st a1 p1 m.toNat (((s+1)*step.toNat : Nat) + (y : Int))
    (by wp_vals; rw [e1]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_at st a2 p2 m.toNat (((s+2)*step.toNat : Nat) + (y : Int))
    (by wp_vals; rw [e2]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_at st a3 p3 m.toNat (((s+3)*step.toNat : Nat) + (y : Int))
    (by wp_vals; rw [e3]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  rename_i v hv
  replace hv : Like v (row h c m w step (s+4) y) := by
    rw [row_next (r := s+3), row_next (r := s+2), row_next (r := s+1), row_next (r := s),
      ← dadd_left hu]
    wp_vals
    exact hv
  refine store_at st ac y (by wp_vals; exact ho) ly hv fun K' st' => ?_
  replace st' := mix_next st'
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold fourIn next
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have dn := down (c := t) (by omega)
    have ho' := up8 ho (by omega)
    have ha' := up8 ha (by omega)
    exact ⟨⟨⟨rfl, rfl, rfl⟩, s, y+1, hr, h4, rfl, ha', ho', by omega, rfl, rfl, rfl, rfl, le,
      by omega, st'⟩, Nat.add_lt_add_left (show (t - 1#64).toNat + n.toNat + 10 <
        t.toNat + n.toNat + 10 by omega) _⟩
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_true_eq] at g
    have e1 : y + 1 = n.toNat := by omega
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold next
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨⟨rfl, rfl, rfl⟩, s, hr, h4, rfl, le, mix_done (e1 ▸ st')⟩,
      Nat.add_lt_add_left (show n.toNat + 8 < t.toNat + n.toNat + 10 by omega) _⟩

/-- The program behind each head. -/
noncomputable def bodies (off : Nat) : Prog :=
  cond (Nat.beq off 0x3bb4) tailB (cond (Nat.beq off 0x3bcc) oneB (cond (Nat.beq off 0x3be0) oneInB
    (cond (Nat.beq off 0x3c30) nextB (cond (Nat.beq off 0x3c40) fourB fourInB))))

/-- **The machine code of `as_if_corr_cross` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := bodies) Inv left first.eq (by decide +kernel)
    ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨tailB.eq, by decide +kernel⟩
    · exact ⟨oneB.eq, by decide +kernel⟩
    · exact ⟨oneInB.eq, by decide +kernel⟩
    · exact ⟨nextB.eq, by decide +kernel⟩
    · exact ⟨fourB.eq, by decide +kernel⟩
    · exact ⟨fourInB.eq, by decide +kernel⟩
  · intro X K args regs ret hl p
    match args, hl with
    | [c, m, w, step, rows, n], _ => exact first_wp X K c m w step rows n ret regs p
  · intro X h K args regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match args, hl with
    | [c, m, w, step, rows, n], _ =>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · match vs, hv with
        | [_], _ => exact tail_wp X h K c m w step rows n ret _ regs p inv
      · match vs, hv with
        | [_, _, _], _ => exact one_wp X h K c m w step rows n ret _ _ _ regs p inv
      · match vs, hv with
        | [_, _, _, _, _, _, _], _ =>
          exact oneIn_wp X h K c m w step rows n ret _ _ _ _ _ _ _ regs p inv
      · match vs, hv with
        | [_, _, _, _, _], _ => exact next_wp X h K c m w step rows n ret _ _ _ _ _ regs p inv
      · match vs, hv with
        | [_, _, _, _, _, _], _ => exact four_wp X h K c m w step rows n ret _ _ _ _ _ _ regs p inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact fourIn_wp X h K c m w step rows n ret _ _ _ _ _ _ _ _ _ _ _ _ regs p inv

end CorrCross

end AsIf.AArch64.Lines
