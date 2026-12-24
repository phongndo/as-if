import AsIf.Machine.Lines.UniformGroups
import AsIf.AArch64.Lines.Ndimage

/-!
The bytes of `_uniform_filter_groups` in the image for macOS on Apple silicon keep the contract
`UniformGroups`: the output buffer holds what `groups` makes for all groups of 16 lines, and nothing
else has changed. The code uses registers with two doubles.
-/

namespace AsIf.AArch64.Ndimage

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.UniformGroups

namespace UniformGroups

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.UniformGroups.callee
  (A64.call ImageNdimage.uniform_filter_groups.offset
    [(0, .word), (1, .word), (2, .word), (3, .word), (4, .word)] [(0, .word, 64)])

/-- What all loops keep. -/
def kept : List (Nat × Val) := [(2, .node 2), (3, .node 3), (4, .node 4), (30, .node 30),
  (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

/-- The loop over the groups. -/
def headO : Head where
  vars := [(10, .word, 64), (15, .word, 64), (12, .word, 64), (11, .word, 64), (13, .word, 64), (14,
  .word, 64), (8, .word, 64), (9, .word, 64), (32, .d, 64), (33, .d, 64), (17, .word, 64), (16,
  .word, 64)]
  regs := kept

/-- The loop that adds up the first rows of a group. -/
def head1 : Head where
  vars := [(10, .word, 64), (15, .word, 64), (12, .word, 64), (11, .word, 64), (13, .word, 64), (14,
  .word, 64), (8, .word, 64), (9, .word, 64), (32, .d, 64), (33, .d, 64), (0, .word, 64), (1, .word,
  64), (16, .word, 64), (17, .word, 64), (34, .d, 64), (35, .d, 64), (36, .d, 64), (37, .d, 64),
  (38, .d, 64), (39, .d, 64), (40, .d, 64), (41, .d, 64), (42, .d, 64), (43, .d, 64), (44, .d, 64),
  (45, .d, 64), (46, .d, 64), (47, .d, 64), (64, .d, 64), (65, .d, 64)]
  regs := kept

/-- The loop over the results behind the first one. -/
def head2 : Head where
  vars := [(10, .word, 64), (15, .word, 64), (12, .word, 64), (11, .word, 64), (13, .word, 64), (14,
  .word, 64), (8, .word, 64), (9, .word, 64), (32, .d, 64), (33, .d, 64), (0, .word, 64), (5, .word,
  64), (16, .word, 64), (17, .word, 64), (1, .word, 64), (34, .d, 64), (35, .d, 64), (36, .d, 64),
  (37, .d, 64), (38, .d, 64), (39, .d, 64), (40, .d, 64), (41, .d, 64), (42, .d, 64), (43, .d, 64),
  (44, .d, 64), (45, .d, 64), (46, .d, 64), (47, .d, 64), (64, .d, 64), (65, .d, 64)]
  regs := kept

/-- Where quotients that go to the buffer can be any NaN: the offset and the register. -/
def nans : List (Nat × Nat) :=
  [(0x3f08, 66), (0x3f08, 67), (0x3f08, 68), (0x3f08, 69), (0x3f14, 66), (0x3f14, 67), (0x3f14, 68),
  (0x3f14, 69), (0x3f20, 66), (0x3f20, 67), (0x3f20, 68), (0x3f20, 69), (0x3f2c, 66), (0x3f2c, 67),
  (0x3f2c, 68), (0x3f2c, 69), (0x3f68, 66), (0x3f68, 67), (0x3f68, 68), (0x3f68, 69), (0x3f8c, 66),
  (0x3f8c, 67), (0x3f8c, 68), (0x3f8c, 69), (0x3fb0, 66), (0x3fb0, 67), (0x3fb0, 68), (0x3fb0, 69),
  (0x3fd4, 66), (0x3fd4, 67), (0x3fd4, 68), (0x3fd4, 69)]

def heads : Heads := [(0x3e68, headO), (0x3e9c, head1), (0x3f48, head2)]
abbrev cfg : Cfg := Ndimage.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 300
machine_literal bodyO := run cfg 300 0x3e68 (headO.state cfg)
machine_literal body1 := run cfg 300 0x3e9c (head1.state cfg)
machine_literal body2 := run cfg 300 0x3f48 (head2.state cfg)

example : first.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : bodyO.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : body1.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : body2.all (Exit.goes cfg heads self.call) = true := by decide +kernel

/-- The registers that all loops keep, for a group at `a` and `b`. -/
structure Regs (h : Heap) (ib ob length size a b x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 : W64) :
    Prop where
  h10 : x10 = a + 64#64
  h15 : x15 = a + Bi.shl.eval size 7#64 + 64#64
  h12 : x12 = b + 240#64
  hp : x11.toNat = 128*width h ib
  hq : x13.toNat = 128*width h ob
  h14 : x14 = a + 112#64
  h8 : x8 = data h ob
  h9 : x9.toNat = width h ob
  h0 : q0 = i64d size
  h1 : q1 = i64d size

/-- The next group. -/
theorem Regs.next {h : Heap} {ib ob length size a b x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 : W64}
    {y10 y15 y12 y14 : W64}
    (r : Regs h ib ob length size a b x10 x15 x12 x11 x13 x14 x8 x9 q0 q1) (e10 : y10 = x10 + x11)
    (e15 : y15 = x15 + x11) (e12 : y12 = x12 + x13) (e14 : y14 = x14 + x11) :
    Regs h ib ob length size (a + x11) (b + x13) y10 y15 y12 x11 x13 y14 x8 x9 q0 q1 :=
  ⟨by rw [e10, r.h10, add_swap],
    by rw [e15, r.h15, add_swap, add_swap a],
    by rw [e12, r.h12, add_swap], r.hp, r.hq,
    by rw [e14, r.h14, add_swap], r.h8, r.h9, r.h0, r.h1⟩

/-- `g` groups are done. -/
def InvO : List W64 → Heap → List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h,
      [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, j], K => ∃ g a b,
      At h ib ob length size (lines.toNat/16) g a b K ∧
        Regs h ib ob length size a b x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 ∧
        k.toNat = 16*g + 16 ∧ j.toNat = 16*g
  | _, _, _, _ => False

/-- `n` rows of group `g` are added. `G` is the heap at the start of the group. -/
def Inv1 : List W64 → Heap → List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h,
      x10::x15::x12::x11::x13::x14::x8::x9::q0::q1::k::c::j::p::s, K => ∃ g a b n G,
      At h ib ob length size (lines.toNat/16) g a b G ∧
        Regs h ib ob length size a b x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 ∧
        k.toNat = 16*g + 16 ∧ j.toNat = 16*g ∧ p.toNat = a.toNat + 8*(16*n) + 64 ∧
        c.toNat + n = size.toNat ∧ UniformGroup.Sum G a size n (List.range 16) s K
  | _, _, _, _ => False

/-- `n` rows of results are there behind the first one of group `g`. -/
def Inv2 : List W64 → Heap → List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h,
      x10::x15::x12::x11::x13::x14::x8::x9::q0::q1::k::c::p::y::z::s, K => ∃ g a b n G,
      At h ib ob length size (lines.toNat/16) g a b G ∧
        Regs h ib ob length size a b x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 ∧
        k.toNat = 16*g + 16 ∧ p.toNat = a.toNat + 8*(16*(size.toNat + n)) + 64 ∧
        y.toNat = a.toNat + 8*(16*n) + 112 ∧ z.toNat = b.toNat + 8*(16*(n+1)) + 112 ∧
        c.toNat + n + 1 = length.toNat ∧
        UniformGroup.Run G a b length size n (List.range 16) s q0 K
  | _, _, _, _ => False

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  cond (Nat.beq off 0x3e68) (InvO args h vs K)
    (cond (Nat.beq off 0x3e9c) (Inv1 args h vs K) (Inv2 args h vs K))

def left (args : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  rank (args.getD 2 0).toNat (args.getD 4 0).toNat (args.getD 3 0).toNat (vs.getD 10 0).toNat
    (cond (Nat.beq off 0x3e68) ((args.getD 4 0).toNat + (args.getD 3 0).toNat + 3)
      (cond (Nat.beq off 0x3e9c) ((vs.getD 11 0).toNat + (args.getD 3 0).toNat + 1)
        (vs.getD 11 0).toNat))

theorem bodyO_wp (X : HCtx) (h K : Heap)
    (ib ob lines length size ret x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 k j : W64)
    (regs : Defs) (P : pre [ib, ob, lines, length, size] h)
    (inv : Inv [ib, ob, lines, length, size] h 0x3e68 [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1,
    k, j] K) :
    bodyO.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      fun off us K' => Inv [ib, ob, lines, length, size] h off us K' ∧
        left [ib, ob, lines, length, size] h off us K' < left [ib, ob, lines, length, size] h 0x3e68
        [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, j] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word), (4, .word)]
        [ib, ob, lines, length, size]).loop 128 [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k,
        j]) := by
  obtain ⟨g, a, b, t, r, hk, hj⟩ := inv
  have tl := t.lt
  have n63 := P.1
  have B := P.2 (by omega)
  obtain ⟨l0, ai, ao, ap⟩ := t.pre B
  have ri := ai.room
  have ro := ao.room
  have sm := B.small (by omega)
  have sc := B.count
  have wi := B.wi
  have wo := B.wo
  have ou : Out K b.toNat (16*length.toNat) (view K b.toNat) K := .start
  unfold bodyO
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_false_iff_not] at z
    have e1 : 0 = size.toNat := by omega
    have q0e := r.h0.trans (i2d64_eq size).symm
    have q1e := r.h1.trans (i2d64_eq size).symm
    subst q0e q1e
    have hr := first_at' (o := x8) (p := b.toNat) hj r.h9 (by rw [r.h8]; exact t.hb)
      (by omega)
    have row := ou.row 0 (UniformGroup.mean0 (view K a.toNat) size 0)
    wp_go
    refine store_row row ao 0 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 1 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 2 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 3 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    wp_go
    refine store_row row ao 4 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 5 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 6 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 7 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    wp_go
    refine store_row row ao 8 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 9 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 10 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 11 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    wp_go
    refine store_row row ao 12 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 13 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 14 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 15 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    replace row := UniformGroup.first_row e1 row
    wp_branch
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_false_iff_not] at z
      have d := UniformGroup.Run.done (i := a) (n := 0) (by omega) row
      have h16 : (k + 16#64).toNat = k.toNat + 16 := offset rfl (by omega)
      wp_go
      wp_branch
      · rename_i y
        wp_vals
        rw [arm_le (by rw [h16]; omega) n63, decide_eq_false_iff_not, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.back rfl ⟨[k], rfl, ⟨⟨rfl, k.isLt⟩, trivial⟩, ?_⟩
        wp_vals
        exact t.done B d (by omega) (by omega)
      · rename_i y
        wp_vals
        rw [arm_le (by rw [h16]; omega) n63, decide_eq_true_eq, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold headO
        wp_ends
        wp_prune
        wp_inline
        exact ⟨⟨g + 1, a + x11, b + x13, t.next B d (by omega) r.hp r.hq,
          r.next rfl rfl rfl rfl, by rw [h16]; omega, by omega⟩,
          rank_next h16 (Nat.le_trans (Nat.le_of_eq h16) y)⟩
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_true_eq] at z
      have h15 := far r.h15 (by omega)
      have h14 := offset r.h14 (by omega)
      have h12 := offset r.h12 (by omega)
      have hl := down (c := length) (by omega)
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      refine ⟨⟨g, a, b, 0, K, t, r, hk, by omega, by omega, by omega, by omega, by omega,
        UniformGroup.tmp_all (l := List.range 16) e1, i2d64_eq _, row⟩,
          rank_lt ?_⟩
      show (length - 1#64).toNat < size.toNat + length.toNat + 3
      omega
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_true_eq] at z
    have hs := offset r.h10 (by omega)
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨g, a, b, 0, K, t, r, hk, hj, by omega, by omega, rfl, by omega, rfl⟩,
      rank_lt ?_⟩
    show size.toNat + length.toNat + 1 < size.toNat + length.toNat + 3
    omega

theorem body1_wp (X : HCtx) (h K : Heap)
    (ib ob lines length size ret x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 k c j p s0 s1 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 s12 s13 s14 s15 : W64)
    (regs : Defs) (P : pre [ib, ob, lines, length, size] h)
    (inv : Inv [ib, ob, lines, length, size] h 0x3e9c [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1,
    k, c, j, p, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] K) :
    body1.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      fun off us K' => Inv [ib, ob, lines, length, size] h off us K' ∧
        left [ib, ob, lines, length, size] h off us K' < left [ib, ob, lines, length, size] h 0x3e9c
        [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, c, j, p, s0, s1, s2, s3, s4, s5, s6, s7,
        s8, s9, s10, s11, s12, s13, s14, s15] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word), (4, .word)]
        [ib, ob, lines, length, size]).loop 128 [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, c,
        j, p, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]) := by
  obtain ⟨g, a, b, n, G, t, r, hk, hj, hp, hc, rfl, lt, hs⟩ := inv
  have tl := t.lt
  have n63 := P.1
  have B := P.2 (by omega)
  obtain ⟨l0, ai, ao, ap⟩ := t.pre B
  have ri := ai.room
  have ro := ao.room
  have sm := B.small (by omega)
  have sc := B.count
  have wi := B.wi
  have wo := B.wo
  have ou : Out K b.toNat (16*length.toNat) (view K b.toNat) K := .start
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  unfold body1
  wp_go
  refine load_row ou ai ap n 0 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 1 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 2 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 3 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 4 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 5 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 6 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 7 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 8 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 9 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 10 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 11 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 12 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 13 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 14 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row ou ai ap n 15 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at z
    have d := down (c := c) (by omega)
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    refine ⟨⟨g, a, b, n + 1, K, t, r, hk, hj, by wp_addr hp, by omega, rfl, by omega, rfl⟩,
      rank_lt ?_⟩
    show (c - 1#64).toNat + length.toNat + 1 < c.toNat + length.toNat + 1
    omega
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
    have e1 : n + 1 = size.toNat := by omega
    wp_go
    wp_cut
    wp_prune
    have q0e := r.h0.trans (i2d64_eq size).symm
    have q1e := r.h1.trans (i2d64_eq size).symm
    subst q0e q1e
    have hr := first_at' (o := x8) (p := b.toNat) hj r.h9 (by rw [r.h8]; exact t.hb)
      (by omega)
    have row := ou.row 0 (UniformGroup.mean0 (view K a.toNat) size (n+1))
    wp_go
    refine store_row row ao 0 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 1 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 2 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 3 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    wp_go
    refine store_row row ao 4 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 5 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 6 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 7 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    wp_go
    refine store_row row ao 8 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 9 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 10 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 11 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    wp_cut
    wp_prune
    wp_go
    refine store_row row ao 12 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 13 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 14 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    refine store_row row ao 15 (by wp_addr hr) (by omega) (by wp_vals; assumption) fun _ row => ?_
    wp_go
    replace row := UniformGroup.first_row e1 row
    wp_branch
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_false_iff_not] at z
      have d := UniformGroup.Run.done (i := a) (n := 0) (by omega) row
      have h16 : (k + 16#64).toNat = k.toNat + 16 := offset rfl (by omega)
      wp_go
      wp_branch
      · rename_i y
        wp_vals
        rw [arm_le (by rw [h16]; omega) n63, decide_eq_false_iff_not, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.back rfl ⟨[k], rfl, ⟨⟨rfl, k.isLt⟩, trivial⟩, ?_⟩
        wp_vals
        exact t.done B d (by omega) (by omega)
      · rename_i y
        wp_vals
        rw [arm_le (by rw [h16]; omega) n63, decide_eq_true_eq, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold headO
        wp_ends
        wp_prune
        wp_inline
        exact ⟨⟨g + 1, a + x11, b + x13, t.next B d (by omega) r.hp r.hq,
          r.next rfl rfl rfl rfl, by rw [h16]; omega, by omega⟩,
          rank_next h16 (Nat.le_trans (Nat.le_of_eq h16) y)⟩
    · rename_i z
      wp_vals
      rw [arm_two (by omega), decide_eq_true_eq] at z
      have h15 := far r.h15 (by omega)
      have h14 := offset r.h14 (by omega)
      have h12 := offset r.h12 (by omega)
      have hl := down (c := length) (by omega)
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      refine ⟨⟨g, a, b, 0, K, t, r, hk, by omega, by omega, by omega, by omega, by omega,
        UniformGroup.tmp_all (l := List.range 16) e1, i2d64_eq _, row⟩,
          rank_lt ?_⟩
      show (length - 1#64).toNat < c.toNat + length.toNat + 1
      omega

theorem body2_wp (X : HCtx) (h K : Heap)
    (ib ob lines length size ret x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 k c p y z s0 s1 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 s12 s13 s14 s15 : W64)
    (regs : Defs) (P : pre [ib, ob, lines, length, size] h)
    (inv : Inv [ib, ob, lines, length, size] h 0x3f48 [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1,
    k, c, p, y, z, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] K) :
    body2.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      fun off us K' => Inv [ib, ob, lines, length, size] h off us K' ∧
        left [ib, ob, lines, length, size] h off us K' < left [ib, ob, lines, length, size] h 0x3f48
        [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, c, p, y, z, s0, s1, s2, s3, s4, s5, s6,
        s7, s8, s9, s10, s11, s12, s13, s14, s15] K) K
      ((Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word), (4, .word)]
        [ib, ob, lines, length, size]).loop 128 [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, c,
        p, y, z, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]) := by
  obtain ⟨g, a, b, n, G, t, r, hk, hp, hy, hz, hc, lt, hs, rfl, out⟩ := inv
  have tl := t.lt
  have n63 := P.1
  have B := P.2 (by omega)
  obtain ⟨l0, ai, ao, ap⟩ := t.pre B
  have ri := ai.room
  have ro := ao.room
  have sm := B.small (by omega)
  have sc := B.count
  have wi := B.wi
  have wo := B.wo
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  have q1e := r.h1
  subst q1e
  have row := out.row (16*(n+1)) (UniformGroup.meanNext (view G a.toNat) (view G b.toNat) size n)
  unfold body2
  wp_go
  refine load_row row ai ap (size.toNat + n) 0 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 1 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 2 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 3 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 0 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 1 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 2 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 3 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 0 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 1 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 2 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 3 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 4 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 5 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 6 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 7 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 4 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 5 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 6 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 7 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 4 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 5 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 6 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 7 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 8 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 9 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 10 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 11 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 8 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 9 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 10 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 11 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 8 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 9 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 10 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 11 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 12 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 13 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 14 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 15 (by wp_addr hp) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 12 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 13 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 14 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 15 (by wp_addr hy) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 12 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 13 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 14 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 15 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  replace row := UniformGroup.next_row row
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at z
    have d := down (c := c) (by omega)
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head2
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    refine ⟨⟨g, a, b, n + 1, G, t, r, hk, by wp_addr hp, by wp_addr hy, by wp_addr hz,
      by omega, by omega, rfl, rfl, row⟩,
      rank_lt ?_⟩
    show (c - 1#64).toNat < c.toNat
    omega
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
    have d := UniformGroup.Run.done (i := a) (n := n + 1) (by omega) row
    have h16 : (k + 16#64).toNat = k.toNat + 16 := offset rfl (by omega)
    wp_go
    wp_branch
    · rename_i y
      wp_vals
      rw [arm_le (by rw [h16]; omega) n63, decide_eq_false_iff_not, h16] at y
      wp_go
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[k], rfl, ⟨⟨rfl, k.isLt⟩, trivial⟩, ?_⟩
      wp_vals
      exact t.done B d (by omega) (by omega)
    · rename_i y
      wp_vals
      rw [arm_le (by rw [h16]; omega) n63, decide_eq_true_eq, h16] at y
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold headO
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨g + 1, a + x11, b + x13, t.next B d (by omega) r.hp r.hq,
        r.next rfl rfl rfl rfl, by rw [h16]; omega, by omega⟩,
        rank_next h16 (Nat.le_trans (Nat.le_of_eq h16) y)⟩

theorem first_wp (X : HCtx) (h : Heap) (ib ob lines length size ret : W64) (regs : Defs)
    (P : pre [ib, ob, lines, length, size] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      (Inv [ib, ob, lines, length, size] h)) h
      (Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word), (4, .word)]
        [ib, ob, lines, length, size]) := by
  have n63 := P.1
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_lt16 n63, decide_eq_false_iff_not] at z
    have B := P.2 (by omega)
    have sm := B.small (by omega)
    have rsi := B.si.room
    have rso := B.so.room
    wp_go
    refine load_field B.si 0 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.si 2 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.si 4 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.si 5 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.so 0 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.so 2 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.so 4 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.so 5 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold headO
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0, data h ib, data h ob, At.first (by omega),
      ⟨rfl, add_swap .., rfl,
          by128 (sum3 (w := width h ib) (by unfold width; omega) (by omega)) sm.1,
          by128 (sum3 (w := width h ob) (by unfold width; omega) (by omega)) sm.2, rfl, rfl,
          sum3 (w := width h ob) (by unfold width; omega) (by omega),
          i2d64_eq _, i2d64_eq _⟩, rfl, rfl⟩
  · rename_i z
    wp_vals
    rw [arm_lt16 n63, decide_eq_true_eq] at z
    wp_go
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, none_done z⟩

/-- **The machine code of `_uniform_filter_groups` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := fun o => cond (Nat.beq o 0x3e68) bodyO
    (cond (Nat.beq o 0x3e9c) body1 body2)) Inv left first.eq (by decide +kernel) ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨bodyO.eq, by decide +kernel⟩
    · exact ⟨body1.eq, by decide +kernel⟩
    · exact ⟨body2.eq, by decide +kernel⟩
  · intro X K args regs ret hl p
    match args, hl with
    | [ib, ob, lines, length, size], _ => exact first_wp X K ib ob lines length size ret regs p
  · intro X h K args regs ret hl pr d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match args, hl with
    | [ib, ob, lines, length, size], _ =>
      rcases hd with rfl | rfl | rfl
      · match vs, hv with
        | [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, j], _ =>
          exact bodyO_wp X h K ib ob lines length size ret x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 k j
            regs pr inv
      · match vs, hv with
        | [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, c, j, p, s0, s1, s2, s3, s4, s5, s6, s7,
        s8, s9, s10, s11, s12, s13, s14, s15], _ =>
          exact body1_wp X h K ib ob lines length size ret x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 k c j
            p s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 regs pr inv
      · match vs, hv with
        | [x10, x15, x12, x11, x13, x14, x8, x9, q0, q1, k, c, p, y, z, s0, s1, s2, s3, s4, s5, s6,
        s7, s8, s9, s10, s11, s12, s13, s14, s15], _ =>
          exact body2_wp X h K ib ob lines length size ret x10 x15 x12 x11 x13 x14 x8 x9 q0 q1 k c p
            y z s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 regs pr inv

end UniformGroups

end AsIf.AArch64.Ndimage
