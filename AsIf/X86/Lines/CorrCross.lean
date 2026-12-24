import AsIf.Machine.Lines.Corr
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_corr_cross` in the x86-64 image keep the contract `Corr.Cross`: they add the
products of a block of rows to the sums, in the order of the rows, and change nothing else.

There is a loop over four rows at a time and one over single rows, each with a loop over the sums.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Corr
  AsIf.Machine.Lines.Corr.Cross

namespace CorrCross

set_option maxRecDepth 100000

abbrev args : List (Nat × Tag) :=
  [(7, .word), (6, .word), (2, .word), (1, .word), (8, .word), (9, .word)]

def self : HCallee := callee (X64.call ImageLoop.as_if_corr_cross.offset args [] 0x48)

/-- What the loops keep. The registers of the caller are on the stack, and below them the size of a
row, the weights and the numbers. -/
def kept : List (Nat × Val) := [(7, .node 7), (8, .node 8), (9, .node 9), (4, .plus 4 (2^64-72))]
def saved : List (Nat × Val) := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15),
  (2^64-24, .node 14), (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3),
  (2^64-56, .node 6), (2^64-64, .node 2), (2^64-72, .node 1)]

/-- `rax` rows are done, and the others are done one by one. -/
def tail : Head where
  vars := [(0, .word, 64)]
  regs := kept
  saved := saved

/-- The next single row: its number in `rax`, its address in `rsi`, and the size of a row in `r10`.
-/
def one : Head where
  vars := tail.vars ++ [(6, .word, 64), (10, .word, 64)]
  regs := kept ++ [(3, .node 2), (2, .node 1)]
  saved := saved

/-- `r11` sums are done, and the weight is in `xmm0`. -/
def oneIn : Head where
  vars := one.vars ++ [(11, .word, 64), (16, .d, 64)]
  regs := kept ++ [(3, .node 2), (2, .node 1)]
  saved := saved

/-- Behind four rows: `rax` rows are done, the last four start at `r15`, `r14`, `rbx` and `r10`, and
`rdx` has their size. -/
def next : Head where
  vars := [(0, .word, 64), (15, .word, 64), (14, .word, 64), (3, .word, 64), (10, .word, 64),
    (2, .word, 64)]
  regs := kept
  saved := saved

/-- The next four rows: `rax` rows are done, and `r12` is that number and 4. -/
def four : Head where
  vars := next.vars ++ [(12, .word, 64)]
  regs := kept
  saved := saved

/-- `r12` sums are done, and the weights are in `xmm0` to `xmm3`. -/
def fourIn : Head where
  vars := next.vars ++ [(12, .word, 64), (16, .d, 64), (20, .d, 64), (24, .d, 64), (28, .d, 64)]
  regs := kept
  saved := saved

def heads : Heads := [(0x1f54, tail), (0x1f88, one), (0x1f97, oneIn), (0x1ff5, next),
  (0x200e, four), (0x205b, fourIn)]
def nans : List (Nat × Nat) := [(0x1fa3, 20), (0x2085, 32)]

abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 60
machine_literal tailB := run cfg 60 0x1f54 (tail.state cfg)
machine_literal oneB := run cfg 60 0x1f88 (one.state cfg)
machine_literal oneInB := run cfg 60 0x1f97 (oneIn.state cfg)
machine_literal nextB := run cfg 60 0x1ff5 (next.state cfg)
machine_literal fourB := run cfg 60 0x200e (four.state cfg)
machine_literal fourInB := run cfg 60 0x205b (fourIn.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && tailB.all (Exit.goes cfg heads self.call)
  && oneB.all (Exit.goes cfg heads self.call) && oneInB.all (Exit.goes cfg heads self.call)
  && nextB.all (Exit.goes cfg heads self.call) && fourB.all (Exit.goes cfg heads self.call)
  && fourInB.all (Exit.goes cfg heads self.call)) = true := by decide +kernel

section
variable (c m w step rows n : W64) (h : Heap)

/-- Four rows from row `s` on, and their size. -/
def Four4 (s : Nat) (q0 q1 q2 q3 d : W64) : Prop :=
  q0 = far m step s ∧ q1 = far m step (s+1) ∧ q2 = far m step (s+2) ∧ q3 = far m step (s+3) ∧
    d = Bi.shl.eval step 5#64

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
  | [r, p, d, y, z] => p = far m step r.toNat ∧ d = Bi.shl.eval step 3#64 ∧
      z = view h w.toNat (r.toNat*step.toNat : Nat) ∧ Part h c m w step rows n r.toNat 1 y.toNat K
  | _ => False

def Next (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, q0, q1, q2, q3, d] => ∃ s, r.toNat = s + 4 ∧ s % 4 = 0 ∧ Four4 m step s q0 q1 q2 q3 d ∧
      Rows h c m w step rows n (s+4) K
  | _ => False

def Four (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, q0, q1, q2, q3, d, r4] => r4.toNat = r.toNat + 4 ∧ r.toNat + 4 ≤ rows.toNat ∧
      r.toNat % 4 = 0 ∧ Four4 m step r.toNat q0 q1 q2 q3 d ∧ Rows h c m w step rows n r.toNat K
  | _ => False

def FourIn (l : List W64) (K : Heap) : Prop :=
  match l with
  | [r, q0, q1, q2, q3, d, y, z0, z1, z2, z3] => ∃ s, r.toNat = s + 4 ∧
      s % 4 = 0 ∧ Four4 m step s q0 q1 q2 q3 d ∧
      z0 = view h w.toNat (s*step.toNat : Nat) ∧ z1 = view h w.toNat ((s+1)*step.toNat : Nat) ∧
      z2 = view h w.toNat ((s+2)*step.toNat : Nat) ∧ z3 = view h w.toNat ((s+3)*step.toNat : Nat) ∧
      Part h c m w step rows n s 4 y.toNat K
  | _ => False

end

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [c, m, w, step, rows, n] => match off with
    | 0x1f54 => Tail c m w step rows n h vs K
    | 0x1f88 => One c m w step rows n h vs K
    | 0x1f97 => OneIn c m w step rows n h vs K
    | 0x1ff5 => Next c m w step rows n h vs K
    | 0x200e => Four c m w step rows n h vs K
    | 0x205b => FourIn c m w step rows n h vs K
    | _ => False
  | _ => False

/-- The rows that are left count more than the sums. -/
def left (args : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let n := args.getD 5 0
  much n (args.getD 4 0) (vs.getD 0 0).toNat (match off with
    | 0x1f54 => n.toNat + 5
    | 0x1f88 => n.toNat + 4
    | 0x1f97 => n.toNat - (vs.getD 3 0).toNat
    | 0x1ff5 => n.toNat + 8
    | 0x200e => n.toNat + 6
    | _ => n.toNat - (vs.getD 6 0).toNat + n.toNat + 10)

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
  have s0 : Rows h c m w step rows n 0 h := ⟨Nat.zero_le _, Out.start.congr fun _ _ => rfl⟩
  have f0 : far m step (0#64 : W64).toNat = m := far_zero
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_four lr, decide_eq_false_iff_not] at z
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold four next
    wp_ends
    wp_prune
    wp_inline
    refine ⟨rfl, show 4 ≤ rows.toNat by omega, rfl, ⟨f0.symm, ?_, ?_, ?_, rfl⟩, s0⟩
    · rw [← far_on 1 steps_one, f0]
    · rw [← far_on 2 steps_two, f0]; exact BitVec.add_comm ..
    · rw [← far_on 3 steps_three, f0]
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
    tailB.wpH X (Goal X h c m w step rows n 0x1f54 [r] K) K
      ((start regs ret c m w step rows n).loop 128 [r]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  have le := inv.1
  unfold tailB
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_tail ln (by omega) lr, decide_eq_false_iff_not] at z
    wp_go
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    by_cases e : r.toNat = rows.toNat
    · exact e ▸ inv.2
    · exact (inv.none (by omega) (Nat.le_refl _)).2
  · rename_i z
    wp_vals
    rw [x86_tail ln (by omega) lr, decide_eq_true_eq] at z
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
    oneB.wpH X (Goal X h c m w step rows n 0x1f88 [r, q, d] K) K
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
  exact ⟨⟨rfl, rfl, rfl, st.part n1 lt⟩,
    Nat.add_lt_add_left (show n.toNat - 0 < n.toNat + 4 by omega) _⟩

theorem oneIn_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r q d b z : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h) (inv : OneIn c m w step rows n h [r, q, d, b, z] K) :
    oneInB.wpH X (Goal X h c m w step rows n 0x1f97 [r, q, d, b, z] K) K
      ((start regs ret c m w step rows n).loop 128 [r, q, d, b, z]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨rfl, rfl, rfl, le, ly, st⟩ := inv
  obtain ⟨⟨am, pm⟩, aw, pw⟩ := ar r.toNat le
  have rc := ac.room
  have rm := am.room
  have ho := indexed (a := c) (i := b) rfl (by omega)
  have ha := indexed (i := b) (far_at (q := m) (step := step) (k := r.toNat) (by omega)) (by omega)
  unfold oneInB
  wp_go
  refine load_at st am pm m.toNat ((r.toNat*step.toNat : Nat) + (b.toNat : Int))
    (by wp_vals; rw [ha]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_own st ac b.toNat (by wp_vals; exact ho) ly mix_at fun u hu => ?_
  wp_go
  rename_i v hv _ _ _ _
  replace hv : Like v (row h c m w step (r.toNat+1) b.toNat) := by
    rw [row_next, ← dadd_left hu, plus_comm]
    wp_vals
    exact hv
  refine store_at st ac b.toNat (by wp_vals; exact ho) ly hv fun K' st' => ?_
  replace st' := mix_next st'
  have b' := up1 (a := b) (by omega)
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold oneIn one tail
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨rfl, rfl, rfl, le, by omega, b'.symm ▸ st'⟩, Nat.add_lt_add_left
      (show n.toNat - (b + 1#64).toNat < n.toNat - b.toNat by omega) _⟩
  · rename_i g
    wp_vals
    rw [Limb.x86_last, ← BitVec.toNat_inj] at g
    have e1 : b.toNat + 1 = n.toNat := by omega
    have st1 : Rows h c m w step rows n (r.toNat+1) K' := ⟨le, mix_done (e1 ▸ st')⟩
    have r1 := up1 (a := r) (by omega)
    wp_go
    wp_branch
    · rename_i g
      wp_vals
      rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at g
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold one tail
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨by omega, by omega, ?_, rfl, r1.symm ▸ st1⟩, ?_⟩
      · rw [r1]; exact far_on 1 steps_one
      · show much n rows (r + 1#64).toNat (n.toNat + 4) <
          much n rows r.toNat (n.toNat - b.toNat)
        rw [r1]; exact much_lt le (by omega)
    · rename_i g
      wp_vals
      rw [Limb.x86_last, ← BitVec.toNat_inj] at g
      wp_go
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, g ▸ r1.symm ▸ st1.2⟩

theorem next_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r q0 q1 q2 q3 d : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h) (inv : Next c m w step rows n h [r, q0, q1, q2, q3, d] K) :
    nextB.wpH X (Goal X h c m w step rows n 0x1ff5 [r, q0, q1, q2, q3, d] K) K
      ((start regs ret c m w step rows n).loop 128 [r, q0, q1, q2, q3, d]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨s, hr, h4, ⟨rfl, rfl, rfl, rfl, rfl⟩, st⟩ := inv
  have le := st.1
  have r4 : (r + 4#64).toNat = r.toNat + 4 :=
    shift rfl (by omega) (by simp only [BitVec.reduceToInt]; omega)
  unfold nextB
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [x86_over (by omega) lr, decide_eq_false_iff_not] at g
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
    rw [x86_over (by omega) lr, decide_eq_true_eq] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold four next
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨r4, by omega, by omega, ⟨?_, ?_, ?_, ?_, rfl⟩, hr ▸ st⟩,
      Nat.add_lt_add_left (show n.toNat + 6 < n.toNat + 8 by omega) _⟩
    · rw [hr]; exact far_on 4 steps_four
    · rw [hr]; exact far_on (k := s+1) 4 steps_four
    · rw [hr]; exact far_on (k := s+2) 4 steps_four
    · rw [hr]; exact far_on (k := s+3) 4 steps_four

theorem four_wp (X : HCtx) (h K : Heap) (c m w step rows n ret r q0 q1 q2 q3 d r' : W64)
    (regs : Defs) (p : pre [c, m, w, step, rows, n] h)
    (inv : Four c m w step rows n h [r, q0, q1, q2, q3, d, r'] K) :
    fourB.wpH X (Goal X h c m w step rows n 0x200e [r, q0, q1, q2, q3, d, r'] K) K
      ((start regs ret c m w step rows n).loop 128 [r, q0, q1, q2, q3, d, r']) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨hr, le, h4, f4, st⟩ := inv
  unfold fourB
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [x86_pos ln, decide_eq_false_iff_not] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold next
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨r.toNat, hr, h4, f4, st.none (by omega) le⟩, ?_⟩
    show much n rows r'.toNat (n.toNat + 8) < much n rows r.toNat (n.toNat + 6)
    rw [hr]; exact much_lt le (by omega)
  · rename_i g
    wp_vals
    rw [x86_pos ln, decide_eq_true_eq] at g
    obtain ⟨-, a0, p0⟩ := ar r.toNat (by omega)
    obtain ⟨-, a1, p1⟩ := ar (r.toNat+1) (by omega)
    obtain ⟨-, a2, p2⟩ := ar (r.toNat+2) (by omega)
    obtain ⟨-, a3, p3⟩ := ar (r.toNat+3) (by omega)
    have r0 := a0.room
    have r1 := a1.room
    have r2 := a2.room
    have r3 := a3.room
    have t2 : (r + 2#64).toNat = r.toNat + 2 :=
      shift rfl (by omega) (by simp only [BitVec.reduceToInt]; omega)
    wp_go
    refine load_at st.2 a0 p0 w.toNat (r.toNat*step.toNat : Nat)
      (by wp_vals; rw [word_at rfl (by omega)]; omega) (by omega) fun _ e => ?_
    subst e
    wp_go
    refine load_at st.2 a1 p1 w.toNat ((r.toNat+1)*step.toNat : Nat)
      (by wp_vals; rw [word_at (up1 (by omega)) (by omega)]; omega) (by omega) fun _ e => ?_
    subst e
    wp_go
    refine load_at st.2 a2 p2 w.toNat ((r.toNat+2)*step.toNat : Nat)
      (by wp_vals; rw [word_at t2 (by omega)]; omega) (by omega) fun _ e => ?_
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
    refine ⟨⟨r.toNat, hr, h4, f4, rfl, rfl, rfl, rfl, st.part g le⟩, ?_⟩
    show much n rows r'.toNat (n.toNat - 0 + n.toNat + 10) < much n rows r.toNat (n.toNat + 6)
    rw [hr]; exact much_lt le (by omega)

theorem fourIn_wp (X : HCtx) (h K : Heap)
    (c m w step rows n ret r q0 q1 q2 q3 d b z0 z1 z2 z3 : W64) (regs : Defs)
    (p : pre [c, m, w, step, rows, n] h)
    (inv : FourIn c m w step rows n h [r, q0, q1, q2, q3, d, b, z0, z1, z2, z3] K) :
    fourInB.wpH X (Goal X h c m w step rows n 0x205b [r, q0, q1, q2, q3, d, b, z0, z1, z2, z3] K) K
      ((start regs ret c m w step rows n).loop 128 [r, q0, q1, q2, q3, d, b, z0, z1, z2, z3]) := by
  obtain ⟨ln, l4, ac, ar⟩ := p
  have lr : rows.toNat < 2^63 := by omega
  obtain ⟨s, hr, h4, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, le, ly, st⟩ := inv
  obtain ⟨⟨a0, p0⟩, -⟩ := ar s (by omega)
  obtain ⟨⟨a1, p1⟩, -⟩ := ar (s+1) (by omega)
  obtain ⟨⟨a2, p2⟩, -⟩ := ar (s+2) (by omega)
  obtain ⟨⟨a3, p3⟩, -⟩ := ar (s+3) (by omega)
  have rc := ac.room
  have r0 := a0.room
  have r1 := a1.room
  have r2 := a2.room
  have r3 := a3.room
  have ho := indexed (a := c) (i := b) rfl (by omega)
  have e0 := indexed (i := b) (far_at (q := m) (step := step) (k := s) (by omega)) (by omega)
  have e1 := indexed (i := b) (far_at (q := m) (step := step) (k := s+1) (by omega)) (by omega)
  have e2 := indexed (i := b) (far_at (q := m) (step := step) (k := s+2) (by omega)) (by omega)
  have e3 := indexed (i := b) (far_at (q := m) (step := step) (k := s+3) (by omega)) (by omega)
  unfold fourInB
  wp_go
  refine load_at st a0 p0 m.toNat ((s*step.toNat : Nat) + (b.toNat : Int))
    (by wp_vals; rw [e0]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_own st ac b.toNat (by wp_vals; exact ho) ly mix_at fun u hu => ?_
  wp_go
  refine load_at st a1 p1 m.toNat (((s+1)*step.toNat : Nat) + (b.toNat : Int))
    (by wp_vals; rw [e1]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_at st a2 p2 m.toNat (((s+2)*step.toNat : Nat) + (b.toNat : Int))
    (by wp_vals; rw [e2]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_at st a3 p3 m.toNat (((s+3)*step.toNat : Nat) + (b.toNat : Int))
    (by wp_vals; rw [e3]; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  rename_i v hv _ _ _ _
  replace hv : Like v (row h c m w step (s+4) b.toNat) := by
    rw [row_next (r := s+3), row_next (r := s+2), row_next (r := s+1), row_next (r := s),
      ← dadd_left hu, plus_comm u]
    wp_vals
    exact hv
  refine store_at st ac b.toNat (by wp_vals; exact ho) ly hv fun K' st' => ?_
  replace st' := mix_next st'
  have b' := up1 (a := b) (by omega)
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold fourIn next
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨s, hr, h4, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, le, by omega, b'.symm ▸ st'⟩,
      Nat.add_lt_add_left (show n.toNat - (b + 1#64).toNat + n.toNat + 10 <
        n.toNat - b.toNat + n.toNat + 10 by omega) _⟩
  · rename_i g
    wp_vals
    rw [Limb.x86_last, ← BitVec.toNat_inj] at g
    have e1 : b.toNat + 1 = n.toNat := by omega
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold next
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨s, hr, h4, ⟨rfl, rfl, rfl, rfl, rfl⟩, le, mix_done (e1 ▸ st')⟩,
      Nat.add_lt_add_left (show n.toNat + 8 < n.toNat - b.toNat + n.toNat + 10 by omega) _⟩

/-- The program behind each head. -/
noncomputable def bodies (off : Nat) : Prog :=
  cond (Nat.beq off 0x1f54) tailB (cond (Nat.beq off 0x1f88) oneB (cond (Nat.beq off 0x1f97) oneInB
    (cond (Nat.beq off 0x1ff5) nextB (cond (Nat.beq off 0x200e) fourB fourInB))))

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
        | [_, _, _, _, _], _ => exact oneIn_wp X h K c m w step rows n ret _ _ _ _ _ regs p inv
      · match vs, hv with
        | [_, _, _, _, _, _], _ => exact next_wp X h K c m w step rows n ret _ _ _ _ _ _ regs p inv
      · match vs, hv with
        | [_, _, _, _, _, _, _], _ =>
          exact four_wp X h K c m w step rows n ret _ _ _ _ _ _ _ regs p inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _], _ =>
          exact fourIn_wp X h K c m w step rows n ret _ _ _ _ _ _ _ _ _ _ _ regs p inv

end CorrCross

end AsIf.X86.Lines
