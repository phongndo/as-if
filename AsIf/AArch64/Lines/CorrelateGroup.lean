import AsIf.Machine.Lines.Correlate
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_correlate_group` in the AArch64 image keep the contract `Correlate.group`: the
array `oline` holds the numbers that `LineBatch.correlateGroup` makes for 16 lines with 8 results at
once, and nothing else has changed.

One loop is over the results, and three are over the weights, one for each kind of filter. This is
about the function in our image, which takes the filter as a struct, and not about the entry of a
shipped kernel.
-/

namespace AsIf.AArch64.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Correlate

namespace CorrelateGroup

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.Correlate.group
  (A64.call ImageLoop.as_if_correlate_group.offset [(0, .word), (1, .word), (2, .word), (3, .word)]
    [])

def kept : List (Nat × Val) := [(30, .node 30), (31, .node 31)] ++ A64.keep.map fun r =>
  (r, .node r)

/-- The next 8 results: their place in `x8`, the numbers for the middle weight at `x0`, those for
the first and the last one at `x17 - 0x20` and `x2 - 0x20`, and the results at `x1`. What stays is
`symmetric` in `x9`, the sizes in `x11` and `x10`, the weights at `x12`, the number of results in
`x13`, the distance of the numbers that are multiplied first in `x14`, the first weight at `x15`,
`-size1` in `x16`, and the weight that is multiplied first in `d0`. -/
def outer : Head where
  vars := [(8, .word, 64), (0, .word, 64), (17, .word, 64), (2, .word, 64), (1, .word, 64),
    (9, .word, 32), (10, .word, 64), (11, .word, 64), (12, .word, 64), (13, .word, 64),
    (14, .word, 64), (15, .word, 64), (16, .word, 64), (32, .d, 64)]
  regs := kept

/-- The next weight: `x3`, `x4` and `x5` lead to the numbers and the weight, and the sums are in
`d2`, `d6`, `d5`, `d4`, `d16`, `d7`, `d3` and `d1`. -/
def inner : Head where
  vars := outer.vars ++
    [(3, .word, 64), (4, .word, 64), (5, .word, 64), (36, .d, 64), (44, .d, 64), (42, .d, 64),
    (40, .d, 64),
    (64, .d, 64), (46, .d, 64), (38, .d, 64), (34, .d, 64)]
  regs := kept

/-- The 8 results are ready for the array, in the registers of the sums. -/
def ready : Head where
  vars := outer.vars ++ [(36, .d, 64), (44, .d, 64), (42, .d, 64), (40, .d, 64), (64, .d, 64),
    (46, .d, 64), (38, .d, 64), (34, .d, 64)]
  regs := kept

def heads : Heads :=
  [(0x3400, ready), (0x342c, outer), (0x347c, inner), (0x352c, inner), (0x35a4, inner)]

/-- Where a sum that goes to the array can be any NaN. -/
def nans : List (Nat × Nat) :=
  [(0x3400, 44), (0x3404, 36), (0x3408, 40), (0x340c, 42), (0x3414, 46), (0x3418, 64), (0x341c, 34),
    (0x3420, 38)]

abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 200
machine_literal outerBody := run cfg 200 0x342c (outer.state cfg)
machine_literal readyBody := run cfg 200 0x3400 (ready.state cfg)
machine_literal evenBody := run cfg 200 0x347c (inner.state cfg)
machine_literal plainBody := run cfg 200 0x352c (inner.state cfg)
machine_literal oddBody := run cfg 200 0x35a4 (inner.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && outerBody.all (Exit.goes cfg heads self.call)
  && readyBody.all (Exit.goes cfg heads self.call) && evenBody.all (Exit.goes cfg heads self.call)
    && plainBody.all (Exit.goes cfg heads self.call)
  && oddBody.all (Exit.goes cfg heads self.call)) = true := by decide +kernel

/-- What the registers of the loop over the results hold. -/
structure Regs (i o length f : W64) (h : Heap) (F : AsIf.Optimizations.LineBatch.Filter W64)
    (n p q r u fl b a w N fo v m z : W64) (K : Heap) : Prop where
  good : Good 16 i o length f h F
  row : ∃ q, n.toNat = 8*q
  res : Results F 16 i o length h n.toNat K
  hp : p.toNat = i.toNat + 8*n.toNat
  hq : q.toNat + 128*F.size1 = i.toNat + 8*n.toNat + 32
  hr : r.toNat = (i.toNat + 8*n.toNat + 128*F.size1 + 32) % 2^64
  hu : u.toNat = o.toNat + 8*n.toNat
  flag : fl = flag h f
  hb : b = field h f 2
  ha : a = field h f 1
  hw : w = field h f 0
  hN : N.toNat = 16*length.toNat
  hfo : fo.toNat = 128*F.first.toNat
  hv : v.toNat + 8*F.size1 = w.toNat
  hm : m.toInt = -(F.size1 : Nat)
  hz : z = F.fw F.first

/-- `x0`, `x17`, `x2` and `x1` go to the next 8 results. -/
theorem Regs.next {i o length f : W64} {h : Heap} {F : AsIf.Optimizations.LineBatch.Filter W64}
    {n p q r u fl b a w N fo v m z : W64} {K K' : Heap}
    (g : Regs i o length f h F n p q r u fl b a w N fo v m z K)
    (res : Results F 16 i o length h (n.toNat + 8) K') :
    Regs i o length f h F (n + 8#64) (p + 64#64) (q + 64#64) (r + 64#64) (u + 64#64) fl b a w N fo v
      m z K' := by
  have rl := g.good.lines.room
  have ro := g.good.out.room
  have ab := g.good.above
  have rw' := g.good.weights.room
  have be := g.good.before
  have := res.lt
  have ⟨j, hj⟩ := g.row
  have hp := g.hp
  have hq := g.hq
  have hr := g.hr
  have hu := g.hu
  have e : (n + 8#64).toNat = n.toNat + 8 := up8 rfl (by omega)
  have c : (64#64 : W64).toNat = 64 := rfl
  exact { g with
    row := ⟨j+1, by omega⟩
    res := e ▸ res
    hp := by rw [e, BitVec.toNat_add, c]; omega
    hq := by rw [e, BitVec.toNat_add, c]; omega
    hr := by rw [e, BitVec.toNat_add, c]; omega
    hu := by rw [e, BitVec.toNat_add, c]; omega }

/-- At the loop over the results. -/
def Outer (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z] => ∃ F, Regs i o length f h F n p q r u fl b a w N
    fo v m z K
  | _ => False

/-- The sums with all terms. -/
def Ready (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, s0, s1, s2, s3, s4, s5, s6, s7] =>
    ∃ F, Regs i o length f h F n p q r u fl b a w N fo v m z K ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] = (List.range 8).map
        (cell F (view h i.toNat) n.toNat F.count)
  | _ => False

/-- Where `x3`, `x4` and `x5` are after `t` terms of a symmetric or antisymmetric filter. -/
def Around (i n : W64) (F : AsIf.Optimizations.LineBatch.Filter W64) (t : Nat) (x y d : W64) :
    Prop :=
  x.toNat + 128*t = i.toNat + 8*n.toNat + 128*F.size1 + 32 ∧
    y.toNat + 128*F.size1 = i.toNat + 8*n.toNat + 32 + 128*t ∧ d.toInt = (t : Int) - F.size1

/-- The same for another filter. -/
def Along (i f n : W64) (h : Heap) (F : AsIf.Optimizations.LineBatch.Filter W64) (t : Nat)
    (x y d : W64) : Prop :=
  x.toNat + 128*F.size1 = i.toNat + 8*n.toNat + 32 + 128*t ∧
    y.toNat + 8*F.size1 = (field h f 0).toNat + 8*t ∧ d.toNat + t = F.size1 + F.size2

/-- At a loop over the weights. -/
def Inner (kind : AsIf.Optimizations.LineBatch.Kind) (i o length f : W64) (h : Heap) (l : List W64)
    (K : Heap) : Prop :=
  match l with
  | [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] =>
    ∃ F t, Regs i o length f h F n p q r u fl b a w N fo v m z K ∧ F.kind = kind ∧
      t < F.count ∧ (match kind with
        | .general => Along i f n h F t x y d
        | _ => Around i n F t x y d) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] = (List.range 8).map (cell F (view h i.toNat) n.toNat t)
  | _ => False

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [i, o, length, f] => match off with
    | 0x3400 => Ready i o length f h vs K
    | 0x342c => Outer i o length f h vs K
    | 0x347c => Inner .symmetric i o length f h vs K
    | 0x352c => Inner .general i o length f h vs K
    | 0x35a4 => Inner .antisymmetric i o length f h vs K
    | _ => False
  | _ => False

/-- The results that are left count more than the weights. -/
def left (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let done := 16*(args.getD 2 0).toNat - (vs.getD 0 0).toNat
  match off with
  | 0x3400 => toDo h (args.getD 3 0) (done-1) + 1
  | 0x342c => toDo h (args.getD 3 0) done
  | 0x352c => toDo h (args.getD 3 0) (done-1) + (vs.getD 16 0).toNat + 2
  | _ => toDo h (args.getD 3 0) (done-1) + (-(vs.getD 16 0).toInt).toNat + 2

abbrev start (regs : Defs) (ret i o length f : W64) : Defs :=
  Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word)] [i, o, length, f]

abbrev Goal (X : HCtx) (h : Heap) (i o length f : W64) (off : Nat) (vs : List W64) (K : Heap)
  : Post :=
  MeetsH cfg heads X.base self.call (groupPost [i, o, length, f] h) fun off' us K' =>
    Inv [i, o, length, f] h off' us K' ∧
      left [i, o, length, f] h off' us K' < left [i, o, length, f] h off vs K

theorem ready_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo v m z s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Ready i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    readyBody.wpH X (Goal X h i o length f 0x3400
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, s0, s1, s2, s3, s4, s5, s6, s7]) := by
  obtain ⟨F, g, hs⟩ := inv
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  have rl := g.good.lines.room
  have rw' := g.good.weights.room
  have ro := g.good.out.room
  have ab := g.good.above
  have be := g.good.before
  have lt := g.res.lt
  have e1 := g.good.is.size1
  have e2 := g.good.is.size2
  have fw := g.good.is.fw
  have ⟨j, hj⟩ := g.row
  have hu := g.hu
  have hN := g.hN
  have row := g.res.out.row n.toNat (cell F (view h i.toNat) n.toNat F.count)
  unfold readyBody
  wp_go
  refine store_row row g.good.out 0 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  refine store_row row g.good.out 1 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  refine store_row row g.good.out 2 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  refine store_row row g.good.out 3 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  wp_cut
  wp_prune
  refine store_row row g.good.out 4 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  refine store_row row g.good.out 5 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  refine store_row row g.good.out 6 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  refine store_row row g.good.out 7 (by wp_addr hu) (by omega) (by wp_vals; assumption)
    fun _ row => ?_
  wp_go
  have all := cells row rfl
  have n' := up8 (a := n) rfl (by omega)
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_lt (by omega) (by omega), decide_eq_false_iff_not, n'] at z
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, groupDone (by omega) all g.good⟩
  · rename_i z
    wp_vals
    rw [arm_lt (by omega) (by omega), decide_eq_true_eq, n'] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold outer
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, g.next ⟨by omega, all⟩⟩, ?_⟩
    show toDo h f (16*length.toNat - (n + 8#64).toNat) < toDo h f
      (16*length.toNat - n.toNat - 1) + 1
    rw [n']
    exact Nat.lt_succ_of_le (toDo_le (by omega))

theorem plain_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo v m z x y d s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Inner .general i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    plainBody.wpH X (Goal X h i o length f 0x352c
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7]) := by
  obtain ⟨F, t, g, kind, lt', ⟨hx, hy, hd⟩, hs⟩ := inv
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  have rl := g.good.lines.room
  have rw' := g.good.weights.room
  have ro := g.good.out.room
  have ab := g.good.above
  have be := g.good.before
  have lt := g.res.lt
  have e1 := g.good.is.size1
  have e2 := g.good.is.size2
  have fw := g.good.is.fw
  have ⟨j, hj⟩ := g.row
  obtain rfl := g.hw
  obtain ⟨cn, -⟩ := whole kind
  have A : (x.toNat : Int) = i.toNat + 8*n.toNat + 32 + 128*(t - F.size1 : Int) := by omega
  unfold plainBody
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_weight g.good g.res.out rfl (t - F.size1 : Int)
    (by wp_vals; omega) (by omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    simp only [plain_cell fw kind]
    rw [less_one]
    have lt2 : t + 1 < F.count := by omega
    have d' := down (c := d) (by omega)
    have x' : (x + 128#64).toNat = x.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    have y' := up8 (a := y) rfl (by omega)
    refine ⟨⟨F, t+1, g, kind, lt2, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + (d - 1#64).toNat + 2 <
      toDo h f (16*length.toNat - n.toNat - 1) + d.toNat + 2
    omega
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold ready outer
    wp_ends
    wp_prune
    wp_inline
    simp only [plain_cell fw kind]
    have all : t + 1 = F.count := by omega
    rw [all]
    refine ⟨⟨F, g, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + 1 <
      toDo h f (16*length.toNat - n.toNat - 1) + d.toNat + 2
    omega

theorem even_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo v m z x y d s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Inner .symmetric i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    evenBody.wpH X (Goal X h i o length f 0x347c
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7]) := by
  obtain ⟨F, t, g, kind, lt', ⟨hx, hy, hd⟩, hs⟩ := inv
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  have rl := g.good.lines.room
  have rw' := g.good.weights.room
  have ro := g.good.out.room
  have ab := g.good.above
  have be := g.good.before
  have lt := g.res.lt
  have e1 := g.good.is.size1
  have e2 := g.good.is.size2
  have fw := g.good.is.fw
  have ⟨j, hj⟩ := g.row
  obtain rfl := g.hw
  obtain ⟨cn, -, s2⟩ := half F (by rw [kind]; nofun)
  have A : (y.toNat : Int) = i.toNat + 8*n.toNat + 32 + 128*(t - F.size1 : Int) := by omega
  have B : (x.toNat : Int) = i.toNat + 8*n.toNat + 32 + 128*(-(t - F.size1) : Int) := by omega
  unfold evenBody
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_weight g.good g.res.out rfl (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_up, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    simp only [even_cell fw kind]
    have lt2 : t + 1 < F.count := by omega
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have x' : (x + 18446744073709551488#64).toNat = x.toNat - 128 := by
      have : (18446744073709551488#64 : W64).toNat = 18446744073709551488 := rfl
      rw [BitVec.toNat_add]; omega
    have y' : (y + 128#64).toNat = y.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    refine ⟨⟨F, t+1, g, kind, lt2, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + (-(d + 1#64).toInt).toNat + 2 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega
  · rename_i z
    wp_vals
    rw [arm_up, decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold ready outer
    wp_ends
    wp_prune
    wp_inline
    simp only [even_cell fw kind]
    have all : t + 1 = F.count := by omega
    rw [all]
    refine ⟨⟨F, g, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + 1 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega

theorem odd_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo v m z x y d s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Inner .antisymmetric i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    oddBody.wpH X (Goal X h i o length f 0x35a4
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7]) := by
  obtain ⟨F, t, g, kind, lt', ⟨hx, hy, hd⟩, hs⟩ := inv
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
  have rl := g.good.lines.room
  have rw' := g.good.weights.room
  have ro := g.good.out.room
  have ab := g.good.above
  have be := g.good.before
  have lt := g.res.lt
  have e1 := g.good.is.size1
  have e2 := g.good.is.size2
  have fw := g.good.is.fw
  have ⟨j, hj⟩ := g.row
  obtain rfl := g.hw
  obtain ⟨cn, -, s2⟩ := half F (by rw [kind]; nofun)
  have A : (y.toNat : Int) = i.toNat + 8*n.toNat + 32 + 128*(t - F.size1 : Int) := by omega
  have B : (x.toNat : Int) = i.toNat + 8*n.toNat + 32 + 128*(-(t - F.size1) : Int) := by omega
  unfold oddBody
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_weight g.good g.res.out rfl (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_up, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    simp only [odd_cell fw kind]
    have lt2 : t + 1 < F.count := by omega
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have x' : (x + 18446744073709551488#64).toNat = x.toNat - 128 := by
      have : (18446744073709551488#64 : W64).toNat = 18446744073709551488 := rfl
      rw [BitVec.toNat_add]; omega
    have y' : (y + 128#64).toNat = y.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    refine ⟨⟨F, t+1, g, kind, lt2, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + (-(d + 1#64).toInt).toNat + 2 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega
  · rename_i z
    wp_vals
    rw [arm_up, decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold ready outer
    wp_ends
    wp_prune
    wp_inline
    simp only [odd_cell fw kind]
    have all : t + 1 = F.count := by omega
    rw [all]
    refine ⟨⟨F, g, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + 1 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega

theorem outer_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo v m z : W64)
    (inv : Outer i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z] K) :
    outerBody.wpH X (Goal X h i o length f 0x342c
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, v, m, z]) := by
  obtain ⟨F, g⟩ := inv
  have rl := g.good.lines.room
  have rw' := g.good.weights.room
  have ro := g.good.out.room
  have ab := g.good.above
  have be := g.good.before
  have lt := g.res.lt
  have e1 := g.good.is.size1
  have e2 := g.good.is.size2
  have fw := g.good.is.fw
  have ⟨j, hj⟩ := g.row
  have hp := g.hp
  have hq := g.hq
  have hr := g.hr
  have hfo := g.hfo
  obtain rfl := g.hw
  obtain ⟨c, hc, c2⟩ : ∃ c : Nat, F.first = c ∧ c ≤ F.size2 := by
    unfold AsIf.Optimizations.LineBatch.Filter.first; split
    · exact ⟨F.size2, rfl, Nat.le_refl _⟩
    · exact ⟨0, rfl, Nat.zero_le _⟩
  have td := toDo_succ h f (16*length.toNat - n.toNat - 1)
  rw [show 16*length.toNat - n.toNat - 1 + 1 = 16*length.toNat - n.toNat by omega] at td
  have A : ((Bi.add.eval p fo).toNat : Int) = i.toNat + 8*n.toNat + (0:Nat) + 128*(c : Int) := by
    rw [hc] at hfo
    rw [apart hp hfo (by omega)]; omega
  unfold outerBody
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  have fl' := flag_lt h f
  have kd := g.good.is.kind
  obtain rfl := g.flag
  obtain rfl := g.ha
  obtain rfl := g.hb
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_pos fl', decide_eq_false_iff_not] at z
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [sign_bit fl', decide_eq_false_iff_not] at z
      wp_run
      have kind := kd.trans (kind_odd (by omega))
      obtain ⟨cn, -, s2⟩ := half F (by rw [kind]; nofun)
      wp_branch
      · rename_i z
        wp_vals
        rw [arm_one (by omega), decide_eq_false_iff_not] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold ready outer
        wp_ends
        wp_prune
        wp_inline
        simp only [first_cell g.hz hc]
        have all : 0 = F.count := by omega
        refine ⟨⟨F, g, by rw [← all]; rfl⟩, ?_⟩
        show toDo h f (16*length.toNat - n.toNat - 1) + 1 < toDo h f (16*length.toNat - n.toNat)
        omega
      · rename_i z
        wp_vals
        rw [arm_one (by omega), decide_eq_true_eq] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold inner outer
        wp_ends
        wp_prune
        wp_inline
        simp only [first_cell g.hz hc]
        have some : 0 < F.count := by omega
        have m' := minus (s := field h f 1) (by omega)
        refine ⟨⟨F, 0, g, kind, some, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
        show toDo h f (16*length.toNat - n.toNat - 1) +
          (-(Bi.sub.eval 0#64 (field h f 1)).toInt).toNat + 2 < toDo h f (16*length.toNat - n.toNat)
        omega
    · rename_i z
      wp_vals
      rw [sign_bit fl', decide_eq_true_eq] at z
      wp_run
      have kind := kd.trans (kind_plain (by omega))
      obtain ⟨cn, -⟩ := whole kind
      have s2 : (field h f 2).toInt = (F.size2 : Nat) := by
        rw [BitVec.toInt_eq_toNat_of_lt (by omega), e2]
      wp_branch
      · rename_i z
        wp_vals
        rw [arm_gt, s2, g.hm, decide_eq_false_iff_not] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold ready outer
        wp_ends
        wp_prune
        wp_inline
        simp only [first_cell g.hz hc]
        have all : 0 = F.count := by omega
        refine ⟨⟨F, g, by rw [← all]; rfl⟩, ?_⟩
        show toDo h f (16*length.toNat - n.toNat - 1) + 1 < toDo h f (16*length.toNat - n.toNat)
        omega
      · rename_i z
        wp_vals
        rw [arm_gt, s2, g.hm, decide_eq_true_eq] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold inner outer
        wp_ends
        wp_prune
        wp_inline
        simp only [first_cell g.hz hc]
        have some : 0 < F.count := by omega
        have hv := g.hv
        have d' := apart (a := field h f 1) (c := field h f 2) rfl rfl (by omega)
        refine ⟨⟨F, 0, g, kind, some, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
        show toDo h f (16*length.toNat - n.toNat - 1) +
          (Bi.add.eval (field h f 1) (field h f 2)).toNat + 2 < toDo h f (16*length.toNat - n.toNat)
        omega
  · rename_i z
    wp_vals
    rw [arm_pos fl', decide_eq_true_eq] at z
    wp_run
    have kind := kd.trans (kind_even z.1 z.2)
    obtain ⟨cn, -, s2⟩ := half F (by rw [kind]; nofun)
    wp_branch
    · rename_i z
      wp_vals
      rw [arm_one (by omega), decide_eq_false_iff_not] at z
      wp_run
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold ready outer
      wp_ends
      wp_prune
      wp_inline
      simp only [first_cell g.hz hc]
      have all : 0 = F.count := by omega
      refine ⟨⟨F, g, by rw [← all]; rfl⟩, ?_⟩
      show toDo h f (16*length.toNat - n.toNat - 1) + 1 < toDo h f (16*length.toNat - n.toNat)
      omega
    · rename_i z
      wp_vals
      rw [arm_one (by omega), decide_eq_true_eq] at z
      wp_run
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold inner outer
      wp_ends
      wp_prune
      wp_inline
      simp only [first_cell g.hz hc]
      have some : 0 < F.count := by omega
      have m' := minus (s := field h f 1) (by omega)
      refine ⟨⟨F, 0, g, kind, some, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
      show toDo h f (16*length.toNat - n.toNat - 1) +
          (-(Bi.sub.eval 0#64 (field h f 1)).toInt).toNat + 2 < toDo h f (16*length.toNat - n.toNat)
      omega

theorem first_wp (X : HCtx) (h : Heap) (i o length f ret : W64) (regs : Defs)
    (p : pre 16 [i, o, length, f] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (groupPost [i, o, length, f] h)
      (Inv [i, o, length, f] h)) h (start regs ret i o length f) := by
  obtain ⟨F, g⟩ := p
  have rl := g.lines.room
  have rw' := g.weights.room
  have rf' := g.fields.room
  have ro := g.out.room
  have ab := g.above
  have be := g.before
  have e1 := g.is.size1
  have e2 := g.is.size2
  have kd := g.is.kind
  have fw := g.is.fw
  have fl := flag_lt h f
  unfold first
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_false_iff_not] at z
    wp_run
    unfold Prog.wpH
    exact MeetsH.back rfl
      ⟨[], rfl, trivial, groupDone (n := 0) (by omega) (mem_zero F 16 _ _ ▸ .start) g⟩
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_true_eq] at z
    wp_run
    refine load_field g.fields 1 (by omega) (by wp_addr rfl) fun _ e => ?_
    subst e
    wp_run
    refine load_field g.fields 2 (by omega) (by wp_addr rfl) fun _ e => ?_
    subst e
    wp_run
    refine load_flag g.fields (by wp_addr rfl) fun _ e => ?_
    subst e
    wp_run
    refine load_field g.fields 0 (by omega) (by wp_addr rfl) fun _ e => ?_
    subst e
    wp_run
    have fc := first_sel kd e2
    have c2 : 
        (Tr.sel.eval (Bi.eq.eval (flag h f) 0#64) (field h f 2) 0#64).toNat ≤ F.size2 := by
      have : F.first ≤ F.size2 := by
        unfold AsIf.Optimizations.LineBatch.Filter.first; split <;> omega
      omega
    refine load_weight g .start rfl (F.first) (by
      wp_vals; rw [indexed rfl (by omega), fc]; omega) (by omega) (by omega) fun _ e => ?_
    subst e
    wp_run
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold outer
    wp_ends
    wp_prune
    wp_inline
    have m1 := shl_by (s := field h f 1) 7 (by decide) (by omega)
    have m2 := shl_by (s := Tr.sel.eval (Bi.eq.eval (flag h f) 0#64) (field h f 2) 0#64) 7
      (by decide) (by omega)
    have m3 := shl_by (s := length) 4 (by decide) (by omega)
    have k0 : (0#64 : W64).toNat = 0 := rfl
    have k32 : (32#64 : W64).toNat = 32 := rfl
    have m4 := less (a := i) (b := Bi.shl.eval (field h f 1) 7#64) (by omega)
    have m5 := sum_mod (a := Bi.shl.eval (field h f 1) 7#64) (b := i)
    refine ⟨F, ?_⟩
    exact {
      good := g
      row := ⟨0, rfl⟩
      res := .start (by omega)
      hp := rfl
      hq := by rw [BitVec.toNat_add]; omega
      hr := by rw [BitVec.toNat_add]; omega
      hu := rfl
      flag := rfl
      hb := rfl
      ha := rfl
      hw := rfl
      hN := m3
      hfo := by rw [m2, fc]; rfl
      hv := by have := behind (a := field h f 0) (s := field h f 1) (by omega); omega
      hm := by rw [minus (by omega)]; omega
      hz := by rw [fw] }

/-- The program behind each head. -/
noncomputable def bodies (off : Nat) : Prog :=
  cond (Nat.beq off 0x3400) readyBody (cond (Nat.beq off 0x342c) outerBody
    (cond (Nat.beq off 0x347c) evenBody (cond (Nat.beq off 0x352c) plainBody oddBody)))

/-- **The machine code of `as_if_correlate_group` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := bodies) Inv left first.eq (by decide +kernel)
    ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨readyBody.eq, by decide +kernel⟩
    · exact ⟨outerBody.eq, by decide +kernel⟩
    · exact ⟨evenBody.eq, by decide +kernel⟩
    · exact ⟨plainBody.eq, by decide +kernel⟩
    · exact ⟨oddBody.eq, by decide +kernel⟩
  · intro X K args regs ret hl p
    match args, hl with
    | [i, o, length, f], _ => exact first_wp X K i o length f ret regs p
  · intro X h K args regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match args, hl with
    | [i, o, length, f], _ =>
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact ready_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact outer_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact even_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact plain_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact odd_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ inv

end CorrelateGroup

end AsIf.AArch64.Lines
