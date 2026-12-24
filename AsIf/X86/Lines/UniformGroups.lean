import AsIf.Machine.Lines.UniformGroups
import AsIf.X86.Lines.Ndimage

/-!
The bytes of `_uniform_filter_groups` in the image for x86-64 Linux keep the contract
`UniformGroups`: the output buffer holds what `groups` makes for all groups of 16 lines, and nothing
else has changed. The code uses registers with two doubles.
-/

namespace AsIf.X86.Ndimage

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.UniformGroups

namespace UniformGroups

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.UniformGroups.callee
  (X64.call ImageNdimage.uniform_filter_groups.offset
    [(7, .word), (6, .word), (2, .word), (1, .word), (8, .word)] [(0, .word, 64)] 0x30)

/-- What all loops keep. -/
def kept : List (Nat × Val) := [(2, .node 2), (1, .node 1), (8, .node 8),
  (4, .plus 4 (2^64-48))]

/-- The return address and the six registers that the function saves. -/
def saved : List (Nat × Val) := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15),
  (2^64-24, .node 14), (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

/-- The loop over the groups. -/
def headO : Head where
  vars := [(9, .word, 64), (3, .word, 64), (14, .word, 64), (10, .word, 64), (15, .word, 64), (7,
  .word, 64), (11, .word, 64), (6, .word, 64), (16, .d, 64), (17, .d, 64), (13, .word, 64), (12,
  .word, 64)]
  regs := kept
  saved := saved

/-- The loop that adds up the first rows of a group. -/
def head1 : Head where
  vars := [(9, .word, 64), (3, .word, 64), (14, .word, 64), (10, .word, 64), (15, .word, 64), (7,
  .word, 64), (11, .word, 64), (6, .word, 64), (16, .d, 64), (17, .d, 64), (0, .word, 64), (5,
  .word, 64), (12, .word, 64), (13, .word, 64), (20, .d, 64), (21, .d, 64), (24, .d, 64), (25, .d,
  64), (28, .d, 64), (29, .d, 64), (32, .d, 64), (33, .d, 64), (36, .d, 64), (37, .d, 64), (40, .d,
  64), (41, .d, 64), (44, .d, 64), (45, .d, 64), (48, .d, 64), (49, .d, 64)]
  regs := kept
  saved := saved

/-- The loop over the results behind the first one. -/
def head2 : Head where
  vars := [(9, .word, 64), (3, .word, 64), (14, .word, 64), (10, .word, 64), (15, .word, 64), (7,
  .word, 64), (11, .word, 64), (6, .word, 64), (16, .d, 64), (17, .d, 64), (0, .word, 64), (13,
  .word, 64), (12, .word, 64), (20, .d, 64), (21, .d, 64), (24, .d, 64), (25, .d, 64), (28, .d, 64),
  (29, .d, 64), (32, .d, 64), (33, .d, 64), (36, .d, 64), (37, .d, 64), (40, .d, 64), (41, .d, 64),
  (44, .d, 64), (45, .d, 64), (48, .d, 64), (49, .d, 64)]
  regs := kept
  saved := saved

/-- Where quotients that go to the buffer can be any NaN: the offset and the register. -/
def nans : List (Nat × Nat) :=
  [(0x115b, 52), (0x115b, 53), (0x116b, 52), (0x116b, 53), (0x117c, 52), (0x117c, 53), (0x118d, 52),
  (0x118d, 53), (0x119e, 52), (0x119e, 53), (0x11af, 52), (0x11af, 53), (0x11c0, 52), (0x11c0, 53),
  (0x11d1, 52), (0x11d1, 53), (0x1212, 52), (0x1212, 53), (0x123b, 52), (0x123b, 53), (0x1264, 52),
  (0x1264, 53), (0x128d, 52), (0x128d, 53), (0x12b6, 52), (0x12b6, 53), (0x12df, 52), (0x12df, 53),
  (0x1308, 52), (0x1308, 53), (0x132f, 52), (0x132f, 53)]

def heads : Heads := [(0x1089, headO), (0x10c0, head1), (0x11f0, head2)]
abbrev cfg : Cfg := Ndimage.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 300
machine_literal bodyO := run cfg 300 0x1089 (headO.state cfg)
machine_literal body1 := run cfg 300 0x10c0 (head1.state cfg)
machine_literal body2 := run cfg 300 0x11f0 (head2.state cfg)

example : first.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : bodyO.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : body1.all (Exit.goes cfg heads self.call) = true := by decide +kernel
example : body2.all (Exit.goes cfg heads self.call) = true := by decide +kernel

/-- The registers that all loops keep, for a group at `a` and `b`. -/
structure Regs (h : Heap) (ib ob length size a b x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 : W64) :
    Prop where
  h9 : x9 = a + 112#64
  h3 : x3 = a + Bi.shl.eval size 7#64 + 112#64
  h14 : x14 = b + 240#64
  hp : x10.toNat = 128*width h ib
  hq : x15.toNat = 128*width h ob
  h7 : x7 = data h ob
  h11 : x11.toNat = width h ob
  h6 : x6 = length - 1#64
  h0 : q0 = i64d size
  h1 : q1 = i64d size

/-- The next group. -/
theorem Regs.next {h : Heap} {ib ob length size a b x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 : W64}
    {y9 y3 y14 : W64}
    (r : Regs h ib ob length size a b x9 x3 x14 x10 x15 x7 x11 x6 q0 q1) (e9 : y9 = x9 + x10)
    (e3 : y3 = x3 + x10) (e14 : y14 = x14 + x15) :
    Regs h ib ob length size (a + x10) (b + x15) y9 y3 y14 x10 x15 x7 x11 x6 q0 q1 :=
  ⟨by rw [e9, r.h9, add_swap],
    by rw [e3, r.h3, add_swap, add_swap a],
    by rw [e14, r.h14, add_swap], r.hp, r.hq, r.h7, r.h11, r.h6, r.h0, r.h1⟩

/-- `g` groups are done. -/
def InvO : List W64 → Heap → List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h,
      [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, j], K => ∃ g a b,
      At h ib ob length size (lines.toNat/16) g a b K ∧
        Regs h ib ob length size a b x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 ∧
        k.toNat = 16*g + 16 ∧ j.toNat = 16*g
  | _, _, _, _ => False

/-- `n` rows of group `g` are added. `G` is the heap at the start of the group. -/
def Inv1 : List W64 → Heap → List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h,
      x9::x3::x14::x10::x15::x7::x11::x6::q0::q1::k::c::j::p::s, K => ∃ g a b n G,
      At h ib ob length size (lines.toNat/16) g a b G ∧
        Regs h ib ob length size a b x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 ∧
        k.toNat = 16*g + 16 ∧ j.toNat = 16*g ∧ p.toNat = a.toNat + 8*(16*n) + 112 ∧
        c.toNat + n = size.toNat ∧ UniformGroup.Sum G a size n (List.range 16) s K
  | _, _, _, _ => False

/-- `n` rows of results are there behind the first one of group `g`. -/
def Inv2 : List W64 → Heap → List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h,
      x9::x3::x14::x10::x15::x7::x11::x6::q0::q1::k::c::j::s, K => ∃ g a b n G,
      At h ib ob length size (lines.toNat/16) g a b G ∧
        Regs h ib ob length size a b x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 ∧
        k.toNat = 16*g + 16 ∧ j.toNat = 128*n ∧
        c.toNat + n + 1 = length.toNat ∧
        UniformGroup.Run G a b length size n (List.range 16) s q0 K
  | _, _, _, _ => False

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  cond (Nat.beq off 0x1089) (InvO args h vs K)
    (cond (Nat.beq off 0x10c0) (Inv1 args h vs K) (Inv2 args h vs K))

def left (args : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  rank (args.getD 2 0).toNat (args.getD 4 0).toNat (args.getD 3 0).toNat (vs.getD 10 0).toNat
    (cond (Nat.beq off 0x1089) ((args.getD 4 0).toNat + (args.getD 3 0).toNat + 3)
      (cond (Nat.beq off 0x10c0) ((vs.getD 11 0).toNat + (args.getD 3 0).toNat + 1)
        (vs.getD 11 0).toNat))

theorem bodyO_wp (X : HCtx) (h K : Heap)
    (ib ob lines length size ret x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 k j : W64)
    (regs : Defs) (P : pre [ib, ob, lines, length, size] h)
    (inv : Inv [ib, ob, lines, length, size] h 0x1089 [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1,
    k, j] K) :
    bodyO.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      fun off us K' => Inv [ib, ob, lines, length, size] h off us K' ∧
        left [ib, ob, lines, length, size] h off us K' < left [ib, ob, lines, length, size] h 0x1089
        [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, j] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word), (8, .word)]
        [ib, ob, lines, length, size]).loop 128 [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, j])
        := by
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
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    have e1 : 0 = size.toNat := by omega
    have q0e := r.h0.trans (i2d64_eq size).symm
    have q1e := r.h1.trans (i2d64_eq size).symm
    subst q0e q1e
    have hr := first_at (o := x7) (p := b.toNat) hj r.h11 (by rw [r.h7]; exact t.hb)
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
      rw [x86_two (by omega), decide_eq_false_iff_not] at z
      have d := UniformGroup.Run.done (i := a) (n := 0) (by omega) row
      have h16 : (k + 16#64).toNat = k.toNat + 16 := offset rfl (by omega)
      wp_go
      wp_branch
      · rename_i y
        wp_vals
        rw [x86_le (by rw [h16]; omega) n63, decide_eq_false_iff_not, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.back rfl ⟨[k], rfl, ⟨⟨rfl, k.isLt⟩, trivial⟩, ?_⟩
        wp_vals
        exact t.done B d (by omega) (by omega)
      · rename_i y
        wp_vals
        rw [x86_le (by rw [h16]; omega) n63, decide_eq_true_eq, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold headO
        wp_ends
        wp_prune
        wp_inline
        exact ⟨⟨g + 1, a + x10, b + x15, t.next B d (by omega) r.hp r.hq,
          r.next rfl rfl rfl, by rw [h16]; omega, by omega⟩,
          rank_next h16 (Nat.le_trans (Nat.le_of_eq h16) y)⟩
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_true_eq] at z
      have hl : x6.toNat = length.toNat - 1 := by rw [r.h6]; exact down (by omega)
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨g, a, b, 0, K, t, r, hk, rfl, by omega, by omega,
        UniformGroup.tmp_all (l := List.range 16) e1, i2d64_eq _, row⟩,
          rank_lt ?_⟩
      show (x6).toNat < size.toNat + length.toNat + 3
      omega
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    have hs := offset r.h9 (by omega)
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
    (ib ob lines length size ret x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 k c j p s0 s1 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 s12 s13 s14 s15 : W64)
    (regs : Defs) (P : pre [ib, ob, lines, length, size] h)
    (inv : Inv [ib, ob, lines, length, size] h 0x10c0 [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1,
    k, c, j, p, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] K) :
    body1.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      fun off us K' => Inv [ib, ob, lines, length, size] h off us K' ∧
        left [ib, ob, lines, length, size] h off us K' < left [ib, ob, lines, length, size] h 0x10c0
        [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, c, j, p, s0, s1, s2, s3, s4, s5, s6, s7, s8,
        s9, s10, s11, s12, s13, s14, s15] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word), (8, .word)]
        [ib, ob, lines, length, size]).loop 128 [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, c,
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
    rw [x86_done, decide_eq_false_iff_not] at z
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
    rw [x86_done, decide_eq_true_eq] at z
    have e1 : n + 1 = size.toNat := by omega
    wp_go
    wp_cut
    wp_prune
    have q0e := r.h0.trans (i2d64_eq size).symm
    have q1e := r.h1.trans (i2d64_eq size).symm
    subst q0e q1e
    have hr := first_at (o := x7) (p := b.toNat) hj r.h11 (by rw [r.h7]; exact t.hb)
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
      rw [x86_two (by omega), decide_eq_false_iff_not] at z
      have d := UniformGroup.Run.done (i := a) (n := 0) (by omega) row
      have h16 : (k + 16#64).toNat = k.toNat + 16 := offset rfl (by omega)
      wp_go
      wp_branch
      · rename_i y
        wp_vals
        rw [x86_le (by rw [h16]; omega) n63, decide_eq_false_iff_not, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.back rfl ⟨[k], rfl, ⟨⟨rfl, k.isLt⟩, trivial⟩, ?_⟩
        wp_vals
        exact t.done B d (by omega) (by omega)
      · rename_i y
        wp_vals
        rw [x86_le (by rw [h16]; omega) n63, decide_eq_true_eq, h16] at y
        wp_go
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold headO
        wp_ends
        wp_prune
        wp_inline
        exact ⟨⟨g + 1, a + x10, b + x15, t.next B d (by omega) r.hp r.hq,
          r.next rfl rfl rfl, by rw [h16]; omega, by omega⟩,
          rank_next h16 (Nat.le_trans (Nat.le_of_eq h16) y)⟩
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_true_eq] at z
      have hl : x6.toNat = length.toNat - 1 := by rw [r.h6]; exact down (by omega)
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨g, a, b, 0, K, t, r, hk, rfl, by omega, by omega,
        UniformGroup.tmp_all (l := List.range 16) e1, i2d64_eq _, row⟩,
          rank_lt ?_⟩
      show (x6).toNat < c.toNat + length.toNat + 1
      omega

set_option maxHeartbeats 400000 in
theorem body2_wp (X : HCtx) (h K : Heap)
    (ib ob lines length size ret x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 k c j s0 s1 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 s12 s13 s14 s15 : W64)
    (regs : Defs) (P : pre [ib, ob, lines, length, size] h)
    (inv : Inv [ib, ob, lines, length, size] h 0x11f0 [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1,
    k, c, j, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] K) :
    body2.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      fun off us K' => Inv [ib, ob, lines, length, size] h off us K' ∧
        left [ib, ob, lines, length, size] h off us K' < left [ib, ob, lines, length, size] h 0x11f0
        [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, c, j, s0, s1, s2, s3, s4, s5, s6, s7, s8,
        s9, s10, s11, s12, s13, s14, s15] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word), (8, .word)]
        [ib, ob, lines, length, size]).loop 128 [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, c,
        j, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]) := by
  obtain ⟨g, a, b, n, G, t, r, hk, hj, hc, lt, hs, rfl, out⟩ := inv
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
  have ha := apart (far r.h3 (by omega)) hj (by omega)
  have he := apart (offset r.h9 (by omega)) hj (by omega)
  have hz := apart (offset r.h14 (by omega)) hj (by omega)
  have row := out.row (16*(n+1)) (UniformGroup.meanNext (view G a.toNat) (view G b.toNat) size n)
  unfold body2
  wp_go
  refine load_row row ai ap (size.toNat + n) 0 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 1 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 0 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 1 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 0 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 1 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 2 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 3 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 2 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 3 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 2 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 3 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 4 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 5 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 4 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 5 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 4 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 5 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 6 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 7 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 6 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 7 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 6 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 7 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 8 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 9 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 8 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 9 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 8 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 9 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 10 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 11 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 10 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 11 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 10 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 11 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 12 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 13 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 12 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 13 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 12 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 13 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  wp_go
  refine load_row row ai ap (size.toNat + n) 14 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap (size.toNat + n) 15 (by wp_addr ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 14 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine load_row row ai ap n 15 (by wp_addr he) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_row row ao 14 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  refine store_row row ao 15 (by wp_addr hz) (by omega) (by wp_vals; assumption) fun _ row => ?_
  wp_go
  replace row := UniformGroup.next_row row
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_done, decide_eq_false_iff_not] at z
    have d := down (c := c) (by omega)
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head2
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    refine ⟨⟨g, a, b, n + 1, G, t, r, hk, by wp_addr hj,
      by omega, by omega, rfl, rfl, row⟩,
      rank_lt ?_⟩
    show (c - 1#64).toNat < c.toNat
    omega
  · rename_i z
    wp_vals
    rw [x86_done, decide_eq_true_eq] at z
    have d := UniformGroup.Run.done (i := a) (n := n + 1) (by omega) row
    have h16 : (k + 16#64).toNat = k.toNat + 16 := offset rfl (by omega)
    wp_go
    wp_branch
    · rename_i y
      wp_vals
      rw [x86_le (by rw [h16]; omega) n63, decide_eq_false_iff_not, h16] at y
      wp_go
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[k], rfl, ⟨⟨rfl, k.isLt⟩, trivial⟩, ?_⟩
      wp_vals
      exact t.done B d (by omega) (by omega)
    · rename_i y
      wp_vals
      rw [x86_le (by rw [h16]; omega) n63, decide_eq_true_eq, h16] at y
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold headO
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨g + 1, a + x10, b + x15, t.next B d (by omega) r.hp r.hq,
        r.next rfl rfl rfl, by rw [h16]; omega, by omega⟩,
        rank_next h16 (Nat.le_trans (Nat.le_of_eq h16) y)⟩

theorem first_wp (X : HCtx) (h : Heap) (ib ob lines length size ret : W64) (regs : Defs)
    (P : pre [ib, ob, lines, length, size] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (post [ib, ob, lines, length, size] h)
      (Inv [ib, ob, lines, length, size] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word), (8, .word)]
        [ib, ob, lines, length, size]) := by
  have n63 := P.1
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_lt16 n63, decide_eq_false_iff_not] at z
    have B := P.2 (by omega)
    have sm := B.small (by omega)
    have rsi := B.si.room
    have rso := B.so.room
    wp_go
    refine load_field B.si 0 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.si 4 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.si 2 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.si 5 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.so 0 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.so 4 (by wp_addr rfl) (by decide) fun _ e => ?_
    subst e
    wp_go
    refine load_field B.so 2 (by wp_addr rfl) (by decide) fun _ e => ?_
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
      ⟨rfl, rfl, rfl,
          by128 (sum3 (w := width h ib) (by unfold width; omega) (by omega)) sm.1,
          by128 (sum3 (w := width h ob) (by unfold width; omega) (by omega)) sm.2, rfl,
          sum3 (w := width h ob) (by unfold width; omega) (by omega),
          less_one _, i2d64_eq _, i2d64_eq _⟩, rfl, rfl⟩
  · rename_i z
    wp_vals
    rw [x86_lt16 n63, decide_eq_true_eq] at z
    wp_go
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, none_done z⟩

/-- **The machine code of `_uniform_filter_groups` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := fun o => cond (Nat.beq o 0x1089) bodyO
    (cond (Nat.beq o 0x10c0) body1 body2)) Inv left first.eq (by decide +kernel) ?_ ?_ ?_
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
        | [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, j], _ =>
          exact bodyO_wp X h K ib ob lines length size ret x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 k j
            regs pr inv
      · match vs, hv with
        | [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, c, j, p, s0, s1, s2, s3, s4, s5, s6, s7,
        s8, s9, s10, s11, s12, s13, s14, s15], _ =>
          exact body1_wp X h K ib ob lines length size ret x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 k c j p
            s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 regs pr inv
      · match vs, hv with
        | [x9, x3, x14, x10, x15, x7, x11, x6, q0, q1, k, c, j, s0, s1, s2, s3, s4, s5, s6, s7, s8,
        s9, s10, s11, s12, s13, s14, s15], _ =>
          exact body2_wp X h K ib ob lines length size ret x9 x3 x14 x10 x15 x7 x11 x6 q0 q1 k c j
            s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 regs pr inv

end UniformGroups

end AsIf.X86.Ndimage
