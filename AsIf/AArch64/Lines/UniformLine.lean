import AsIf.Machine.Lines.Uniform
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_uniform_line` in the AArch64 image keep the contract `UniformLine`: the array
`oline` holds the line that `LineBatch.uniformLine` makes, and nothing else has changed.
-/

namespace AsIf.AArch64.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.UniformLine

namespace UniformLine

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.UniformLine.callee
  (A64.call ImageLoop.as_if_uniform_line.offset [(0, .word), (1, .word), (2, .word), (3, .word)] [])

/-- The first loop: the next number at `x8`, `x9` numbers to do, and the sum in `d0`. -/
def head1 : Head where
  vars := [(8, .word, 64), (9, .word, 64), (32, .d, 64)]
  regs := [(0, .node 0), (1, .node 1), (2, .node 2), (3, .node 3), (30, .node 30), (31, .node 31)]
    ++ A64.keep.map fun r => (r, .node r)

/-- The second loop: the next number to subtract at `x0`, `x8` results to do, the next one at `x9`,
the sum in `d0` and the size in `d1`. -/
def head2 : Head where
  vars := [(0, .word, 64), (8, .word, 64), (9, .word, 64), (32, .d, 64), (34, .d, 64)]
  regs := [(3, .node 3), (30, .node 30), (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

def heads : Heads := [(0x3b10, head1), (0x3b3c, head2)]
abbrev cfg : Cfg := Lines.cfg self.call heads [(0x3b2c, 36), (0x3b54, 36)]

machine_literal first := cfg.prog self.call.args 50
machine_literal body1 := run cfg 50 0x3b10 (head1.state cfg)
machine_literal body2 := run cfg 50 0x3b3c (head2.state cfg)

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [i, _, _, size], [a, c, s] => off = 0x3b10 ∧ Sum h i size a c s K
  | [i, o, length, size], [a, c, b, s, q] => off = 0x3b3c ∧ ∃ n, a.toNat = i.toNat + 8*n ∧
      c.toNat + n + 1 = length.toNat ∧ b.toNat = o.toNat + 8*(n+1) ∧ Run h i o length size n s q K
  | _, _ => False

/-- The numbers of the first loop count more than those of the second one. -/
def left (args : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  cond (Nat.beq off 0x3b10) ((vs.getD 1 0).toNat + (args.getD 2 0).toNat) (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (i o length size ret : W64) (regs : Defs)
    (p : UniformLine.pre [i, o, length, size] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (UniformLine.post [i, o, length, size] h)
      (Inv [i, o, length, size] h)) h
      (Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word)]
        [i, o, length, size]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  have ri := ai.room
  have ro := ao.room
  unfold first
  repeat wp_step
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_false_iff_not] at z
    have s0 : size = 0#64 := BitVec.eq_of_toNat_eq (by simpa using z)
    repeat wp_step
    refine fun v e => ?_
    have pt := Out.start.put ao (x := o.toNat) (n := 0) (v := v)
      (w := ddiv (sum (view h i.toNat) 0) (i64d 0#64)) rfl l0 (by
        wp_vals; rw [i2d64_eq] at e; exact e)
    refine Prog.put_at _ v ?_ ?_ pt.1 ?_
    · rfl
    · rfl
    replace pt := pt.2
    subst s0
    repeat wp_step
    wp_branch
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_false_iff_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := 0) (by omega) pt⟩
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      exact ⟨rfl, 0, rfl, by rw [down (by omega)]; omega, up8 rfl (by omega), by omega, rfl,
        i2d64_eq _, pt⟩
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, rfl, 0, rfl, rfl, Nat.pos_iff_ne_zero.1 z, rfl⟩

theorem body2_wp (X : HCtx) (h K : Heap) (i o length size ret a c b s q : W64) (regs : Defs)
    (p : UniformLine.pre [i, o, length, size] h)
    (inv : Inv [i, o, length, size] h 0x3b3c [a, c, b, s, q] K) :
    body2.wpH X (MeetsH cfg heads X.base self.call (UniformLine.post [i, o, length, size] h)
      fun off us K' => Inv [i, o, length, size] h off us K' ∧
        left [i, o, length, size] h off us K' < left [i, o, length, size] h 0x3b3c
          [a, c, b, s, q] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word)]
        [i, o, length, size]).loop 128 [a, c, b, s, q]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  obtain ⟨-, n, ha, hc, hb, lt, rfl, rfl, out⟩ := inv
  have ri := ai.room
  have ro := ao.room
  have l1 := out.load ai ap (x := i.toNat + 8*n + 8*size.toNat) (c := i.toNat)
    (i := size.toNat + n) (by omega) (by omega) (by omega)
  have l2 := out.load ai ap (x := i.toNat + 8*n) (c := i.toNat) (i := n) (by omega) (by omega)
    (by omega)
  unfold body2
  repeat wp_step
  refine Prog.peek_at _ ?_ l1.1 fun x hx => ?_
  · wp_vals
    exact indexed ha (by omega)
  rw [l1.2] at hx
  refine Prog.peek_at _ ?_ l2.1 fun y hy => ?_
  · wp_vals
    exact ha
  rw [l2.2] at hy
  repeat wp_step
  refine fun v e => ?_
  have pt := out.put ao (n := n+1) (v := v) hb lt (by wp_vals; exact e)
  refine Prog.put_at _ v ?_ ?_ pt.1 ?_
  · rfl
  · rfl
  replace pt := pt.2
  repeat wp_step
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head2
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have d := down (c := c) (by omega)
    have ha' := up8 ha (by omega)
    have hb' := up8 hb (by omega)
    exact ⟨⟨rfl, n+1, by omega, by omega, by omega, by omega, rfl, rfl, pt⟩,
      by show (c - 1#64).toNat < c.toNat; omega⟩
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := n+1) (by omega) pt⟩

theorem body1_wp (X : HCtx) (h K : Heap) (i o length size ret a c s : W64) (regs : Defs)
    (p : UniformLine.pre [i, o, length, size] h)
    (inv : Inv [i, o, length, size] h 0x3b10 [a, c, s] K) :
    body1.wpH X (MeetsH cfg heads X.base self.call (UniformLine.post [i, o, length, size] h)
      fun off us K' => Inv [i, o, length, size] h off us K' ∧
        left [i, o, length, size] h off us K' < left [i, o, length, size] h 0x3b10 [a, c, s] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word)]
        [i, o, length, size]).loop 128 [a, c, s]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  obtain ⟨-, rfl, n, ha, hc, c0, rfl⟩ := inv
  have ri := ai.room
  have ro := ao.room
  have l1 := Out.start.load ai ap (x := i.toNat + 8*n) (c := i.toNat) (i := n) (by omega) (by omega)
    (by omega)
  unfold body1
  repeat wp_step
  refine Prog.peek_at _ ?_ l1.1 fun x hx => ?_
  · wp_vals
    exact ha
  rw [l1.2] at hx
  repeat wp_step
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have d := down (c := c) c0
    have ha' := up8 ha (by omega)
    refine ⟨⟨rfl, rfl, n+1, by omega, by omega, by omega, rfl⟩, ?_⟩
    show (c - 1#64).toNat + length.toNat < c.toNat + length.toNat
    omega
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
    have e1 : n + 1 = size.toNat := by omega
    repeat wp_step
    refine fun v e => ?_
    have pt := Out.start.put ao (x := o.toNat) (n := 0) (v := v)
      (w := ddiv (sum (view K i.toNat) size.toNat) (i64d size)) rfl l0 (by
        wp_vals; rw [i2d64_eq] at e; rw [← e1]; exact e)
    refine Prog.put_at _ v ?_ ?_ pt.1 ?_
    · rfl
    · rfl
    replace pt := pt.2
    repeat wp_step
    wp_branch
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_false_iff_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := 0) (by omega) pt⟩
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      refine ⟨⟨rfl, 0, rfl, by rw [down (by omega)]; omega, up8 rfl (by omega), by omega, ?_,
        i2d64_eq _, pt⟩, ?_⟩
      · rw [run_zero, ← e1]; rfl
      · have d := down (c := length) (by omega)
        show (length - 1#64).toNat < c.toNat + length.toNat
        omega

/-- **The machine code of `as_if_uniform_line` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := [(0x3b2c, 36), (0x3b54, 36)])
    (q := fun o => cond (Nat.beq o 0x3b10) body1 body2) Inv left first.eq (by decide +kernel)
      ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨body1.eq, by decide +kernel⟩
    · exact ⟨body2.eq, by decide +kernel⟩
  · intro X K args regs ret hl p
    match args, hl with
    | [i, o, length, size], _ => exact first_wp X K i o length size ret regs p
  · intro X h K args regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match args, hl with
    | [i, o, length, size], _ =>
      rcases hd with rfl | rfl
      · match vs, hv with
        | [a, c, s], _ => exact body1_wp X h K i o length size ret a c s regs p inv
      · match vs, hv with
        | [a, c, b, s, q], _ => exact body2_wp X h K i o length size ret a c b s q regs p inv

end UniformLine

end AsIf.AArch64.Lines
