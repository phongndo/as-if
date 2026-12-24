import AsIf.Machine.Lines.Uniform
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_uniform_group` in the X86 image keep the contract `UniformGroup`: the array
`oline` holds the numbers that `LineBatch.uniformGroup` makes for 16 lines, and nothing else has
changed.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.UniformGroup

namespace UniformGroup

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.UniformGroup.callee
  (X64.call ImageLoop.as_if_uniform_group.offset [(7, .word), (6, .word), (2, .word), (1, .word)] []
    0x18)

/-- What both loops keep. The return address is on the stack. -/
def kept : List (Nat × Val) := [(7, .node 7), (6, .node 6), (4, .plus 4 (2^64-24))] ++
  X64.keep.map fun r => (r, .node r)

/-- The first loop: the last number of the next row at `rax`, `r8` rows to do, and the sums in
`xmm1`, `xmm0` and `xmm2` to `xmm15`. -/
def head1 : Head where
  vars := [(0, .word, 64), (8, .word, 64), (20, .d, 64), (16, .d, 64), (24, .d, 64), (28, .d, 64),
    (32, .d, 64), (36, .d, 64), (40, .d, 64), (44, .d, 64), (48, .d, 64), (52, .d, 64),
    (56, .d, 64), (60, .d, 64), (64, .d, 64), (68, .d, 64), (72, .d, 64), (76, .d, 64)]
  regs := [(2, .node 2), (1, .node 1)] ++ kept
  saved := [(0, .node 127)]

/-- The second loop: the last number of row `size` at `rax`, the distance of the row in `rcx`, `rdx`
rows to do, and the size in `xmm0`. The sums of the lines 0 and 1 are on the stack. -/
def head2 : Head where
  vars := [(0, .word, 64), (1, .word, 64), (2, .word, 64), (16, .d, 64), (24, .d, 64), (28, .d, 64),
    (32, .d, 64), (36, .d, 64), (40, .d, 64), (44, .d, 64), (48, .d, 64), (52, .d, 64),
    (56, .d, 64), (60, .d, 64), (64, .d, 64), (68, .d, 64), (72, .d, 64), (76, .d, 64)]
  slots := [(2^64-16, .d, 64), (2^64-24, .d, 64)]
  regs := kept
  saved := [(0, .node 127)]

/-- Where a quotient that goes to the array can be any NaN: the offset and the register. -/
def nans : List (Nat × Nat) :=
  [(0x19f2, 20), (0x19ff, 20), (0x1a08, 20), (0x1a11, 20), (0x1a1a, 20), (0x1a23, 20), (0x1a2c, 20),
    (0x1a35, 20), (0x1a3e, 20), (0x1a47, 20), (0x1a50, 20), (0x1a59, 20), (0x1a62, 20),
      (0x1a6b, 20),
    (0x1a74, 20), (0x1a7d, 20), (0x1ac2, 20), (0x1b65, 20), (0x1b82, 20), (0x1b9f, 20),
      (0x1bbc, 20),
    (0x1bd9, 20), (0x1bf6, 20), (0x1c13, 20), (0x1c30, 20), (0x1c4d, 20), (0x1c6a, 20),
      (0x1c87, 20),
    (0x1ca4, 20), (0x1cc1, 20), (0x1cde, 20), (0x1cfa, 20)]

def heads : Heads := [(0x193c, head1), (0x1a9d, head2)]
abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 300
machine_literal body1 := run cfg 300 0x193c (head1.state cfg)
machine_literal body2 := run cfg 300 0x1a9d (head2.state cfg)

example : first.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : body1.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : body2.all (Exit.goes cfg heads self.call) = true := by decide +kernel

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [i, o, length, size], a::c::b::d::s => cond (Nat.beq off 0x193c)
      (∃ n, a.toNat = i.toNat + 8*(16*n) + 120 ∧ c.toNat + n = size.toNat ∧
        Sum h i size n (List.range 16) (b::d::s) K)
      (∃ n, a.toNat = i.toNat + 8*(16*size.toNat) + 120 ∧ c.toNat = 8*(16*n) ∧
        b.toNat + n + 1 = length.toNat ∧
        Run h i o length size n [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1] s d K)
  | _, _ => False

def left (args : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  cond (Nat.beq off 0x193c) ((vs.getD 1 0).toNat + (args.getD 2 0).toNat) (vs.getD 2 0).toNat

theorem body1_wp (X : HCtx) (h K : Heap)
    (i o length size ret a c s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : W64)
    (regs : Defs) (p : UniformGroup.pre [i, o, length, size] h)
    (inv : Inv [i, o, length, size] h 0x193c
      [a, c, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] K) :
    body1.wpH X (MeetsH cfg heads X.base self.call (UniformGroup.post [i, o, length, size] h)
      fun off us K' => Inv [i, o, length, size] h off us K' ∧
        left [i, o, length, size] h off us K' < left [i, o, length, size] h 0x193c
          [a, c, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)]
        [i, o, length, size]).loop 128
          [a, c, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  obtain ⟨n, ha, hc, rfl, lt, hs⟩ := inv
  have ri := ai.room
  have ro := ao.room
  have ou : Out K o.toNat (16*length.toNat) (view K o.toNat) K := .start
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  unfold body1
  wp_go
  refine load_row ou ai ap n 0 (by wp_addr ha) (by omega) fun _ h0 => ?_
  wp_go
  refine load_row ou ai ap n 1 (by wp_addr ha) (by omega) fun _ h1 => ?_
  wp_go
  refine load_row ou ai ap n 2 (by wp_addr ha) (by omega) fun _ h2 => ?_
  wp_go
  refine load_row ou ai ap n 3 (by wp_addr ha) (by omega) fun _ h3 => ?_
  wp_go
  refine load_row ou ai ap n 4 (by wp_addr ha) (by omega) fun _ h4 => ?_
  wp_go
  refine load_row ou ai ap n 5 (by wp_addr ha) (by omega) fun _ h5 => ?_
  wp_go
  refine load_row ou ai ap n 6 (by wp_addr ha) (by omega) fun _ h6 => ?_
  wp_go
  refine load_row ou ai ap n 7 (by wp_addr ha) (by omega) fun _ h7 => ?_
  wp_go
  refine load_row ou ai ap n 8 (by wp_addr ha) (by omega) fun _ h8 => ?_
  wp_go
  refine load_row ou ai ap n 9 (by wp_addr ha) (by omega) fun _ h9 => ?_
  wp_go
  refine load_row ou ai ap n 10 (by wp_addr ha) (by omega) fun _ h10 => ?_
  wp_go
  refine load_row ou ai ap n 11 (by wp_addr ha) (by omega) fun _ h11 => ?_
  wp_go
  refine load_row ou ai ap n 12 (by wp_addr ha) (by omega) fun _ h12 => ?_
  wp_go
  refine load_row ou ai ap n 13 (by wp_addr ha) (by omega) fun _ h13 => ?_
  wp_go
  refine load_row ou ai ap n 14 (by wp_addr ha) (by omega) fun _ h14 => ?_
  wp_go
  refine load_row ou ai ap n 15 (by wp_addr ha) (by omega) fun _ h15 => ?_
  wp_go
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_done, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have d := down (c := c) (by omega)
    refine ⟨⟨n + 1, by wp_addr ha, by omega, rfl, by omega, rfl⟩, ?_⟩
    show (c - 1#64).toNat + length.toNat < c.toNat + length.toNat
    omega
  · rename_i z
    wp_vals
    rw [x86_done, decide_eq_true_eq] at z
    have e1 : n + 1 = size.toNat := by omega
    wp_go
    have row := ou.row 0 (mean0 (view K i.toNat) size (n+1))
    refine store_row row ao 0 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 1 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 2 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 3 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    refine store_row row ao 4 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 5 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 6 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 7 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 8 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    refine store_row row ao 9 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 10 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 11 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 12 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 13 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    refine store_row row ao 14 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 15 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    replace row := first_row e1 row
    wp_branch
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_false_iff_not] at z
      wp_go
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := 0) (by omega) row⟩
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_true_eq] at z
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      have ri7 := rows (a := i) (n := size) (by omega)
      refine ⟨ ⟨0, by wp_addr ri7, rfl, by rw [down (by omega)]; omega,
        by omega, tmp_all (l := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1]) e1, i2d64_eq
          _, row⟩, ?_⟩
      have d := down (c := length) (by omega)
      show (length - 1#64).toNat < c.toNat + length.toNat
      omega

theorem body2_wp (X : HCtx) (h K : Heap)
    (i o length size ret a c b q s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : W64)
    (regs : Defs) (p : UniformGroup.pre [i, o, length, size] h)
    (inv : Inv [i, o, length, size] h 0x1a9d
      [a, c, b, q, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s0, s1] K) :
    body2.wpH X (MeetsH cfg heads X.base self.call (UniformGroup.post [i, o, length, size] h)
      fun off us K' => Inv [i, o, length, size] h off us K' ∧
        left [i, o, length, size] h off us K' < left [i, o, length, size] h 0x1a9d
          [a, c, b, q, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s0, s1] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)]
        [i, o, length, size]).loop 128
          [a, c, b, q, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s0, s1]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  obtain ⟨n, ha, hc, hb, lt, hs, rfl, out⟩ := inv
  have ri := ai.room
  have ro := ao.room
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  have row := out.row (16*(n+1)) (meanNext (view h i.toNat) (view h o.toNat) size n)
  have rac := apart ha hc (by omega)
  have ric := apart (a := i) rfl hc (by omega)
  have roc := apart (a := o) rfl hc (by omega)
  unfold body2
  wp_go
  refine load_row row ai ap (size.toNat + n) 0 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 0 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 0 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 1 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 1 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 1 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 2 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  wp_cut
  wp_prune
  refine load_row row ai ap n 2 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 2 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 3 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 3 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 3 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 4 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 4 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 4 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  refine load_row row ai ap (size.toNat + n) 5 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 5 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 5 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 6 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 6 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 6 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 7 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 7 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  wp_cut
  wp_prune
  refine store_row row ao 7 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 8 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 8 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 8 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 9 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 9 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 9 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 10 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  wp_cut
  wp_prune
  refine load_row row ai ap n 10 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 10 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 11 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 11 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 11 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 12 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 12 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 12 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  refine load_row row ai ap (size.toNat + n) 13 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 13 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 13 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 14 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 14 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 14 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine load_row row ai ap (size.toNat + n) 15 (by wp_addr rac) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 15 (by wp_addr ric) (by omega) fun _ e => ?_
  subst e
  wp_go
  wp_cut
  wp_prune
  refine store_row row ao 15 (by wp_addr roc) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  replace row := next_row row
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_done, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head2
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have d := down (c := b) (by omega)
    refine ⟨⟨n + 1, ha, by wp_addr hc, by omega, by omega, rfl, rfl, row⟩, ?_⟩
    show (b - 1#64).toNat < b.toNat
    omega
  · rename_i z
    wp_vals
    rw [x86_done, decide_eq_true_eq] at z
    wp_go
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := n + 1) (by omega) row⟩

theorem first_wp (X : HCtx) (h : Heap) (i o length size ret : W64) (regs : Defs)
    (p : UniformGroup.pre [i, o, length, size] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (UniformGroup.post [i, o, length, size] h)
      (Inv [i, o, length, size] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)]
        [i, o, length, size]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  have ri := ai.room
  have ro := ao.room
  have ou : Out h o.toNat (16*length.toNat) (view h o.toNat) h := .start
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    have e1 : 0 = size.toNat := by omega
    wp_go
    have row := ou.row 0 (mean0 (view h i.toNat) size 0)
    refine store_row row ao 0 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 1 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 2 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 3 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    refine store_row row ao 4 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 5 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 6 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 7 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 8 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    refine store_row row ao 9 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 10 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 11 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 12 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 13 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    refine store_row row ao 14 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 15 (by wp_addr rfl) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    replace row := first_row e1 row
    wp_branch
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_false_iff_not] at z
      wp_go
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := 0) (by omega) row⟩
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_true_eq] at z
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      have ri7 := rows (a := i) (n := size) (by omega)
      exact ⟨0, by wp_addr ri7, rfl, by rw [down (by omega)]; omega,
        by omega, tmp_all (l := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1]) e1,
          i2d64_eq _, row⟩
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0, by wp_addr rfl, by omega, rfl, by omega, rfl⟩

/-- **The machine code of `as_if_uniform_group` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := fun o => cond (Nat.beq o 0x193c) body1 body2) Inv
    left first.eq (by decide +kernel) ?_ ?_ ?_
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
        | [a, c, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15], _ =>
          exact body1_wp X h K i o length size ret a c s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
            s14 s15 regs p inv
      · match vs, hv with
        | [a, c, b, q, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s0, s1], _ =>
          exact body2_wp X h K i o length size ret a c b q s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
            s13 s14 s15 regs p inv

end UniformGroup

end AsIf.X86.Lines
