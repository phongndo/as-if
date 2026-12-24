import AsIf.Machine.Lines.Correlate
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_correlate_group` in the x86-64 image keep the contract `Correlate.group`: the
array `oline` holds the numbers that `LineBatch.correlateGroup` makes for 16 lines with 8 results at
once, and nothing else has changed.

One loop is over the results, and three are over the weights, one for each kind of filter. This is
about the function in our image, which takes the filter as a struct, and not about the entry of a
shipped kernel.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Correlate

namespace CorrelateGroup

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.Correlate.group
  (X64.call ImageLoop.as_if_correlate_group.offset [(7, .word), (6, .word), (2, .word), (1, .word)]
    [] 0x30)

/-- What the loops keep. The registers of the caller are on the stack. -/
def kept : List (Nat × Val) := [(4, .plus 4 (2^64-48))]
def saved : List (Nat × Val) := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15),
  (2^64-24, .node 14), (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

/-- The next 8 results: their place in `r10`, the numbers for the middle weight at `rdi`, those for
the first and the last one at `r14 - 0x38` and `r15 - 0x38`, and the results at `rsi`. What stays is
`symmetric` in `ecx`, the sizes in `r8` and `r9`, the weights at `rax`, the number of results in
`rdx`, the distance of the numbers that are multiplied first in `r11`, `-size1` in `rbx`, and the
weight that is multiplied first in `xmm0`. -/
def outer : Head where
  vars := [(10, .word, 64), (7, .word, 64), (14, .word, 64), (15, .word, 64), (6, .word, 64),
    (1, .word, 32), (9, .word, 64), (8, .word, 64), (0, .word, 64), (2, .word, 64),
    (11, .word, 64), (3, .word, 64), (16, .d, 64)]
  regs := kept
  saved := saved

def sums : List (Nat × Tag × Nat) :=
  [(48, .d, 64), (44, .d, 64), (40, .d, 64), (36, .d, 64), (32, .d, 64),
  (28, .d, 64), (24, .d, 64), (20, .d, 64)]

/-- The next weight of a symmetric or antisymmetric filter: `r13` and `r12` lead to the numbers,
`rbp` is the distance, and the sums are in `xmm8` to `xmm1`. -/
def inner : Head where
  vars := outer.vars ++ [(13, .word, 64), (12, .word, 64), (5, .word, 64)] ++ sums
  regs := kept
  saved := saved

/-- The next weight of another filter: `r12` leads to the numbers, and `r13` is the distance. -/
def inner' : Head where
  vars := outer.vars ++ [(12, .word, 64), (13, .word, 64)] ++ sums
  regs := kept
  saved := saved

/-- The 8 results are ready for the array, in the registers of the sums. -/
def ready : Head where
  vars := outer.vars ++ sums
  regs := kept
  saved := saved

def heads : Heads :=
  [(0x160e, ready), (0x1652, outer), (0x16a3, inner), (0x177f, inner'), (0x1800, inner)]

/-- Where a sum that goes to the array can be any NaN. -/
def nans : List (Nat × Nat) :=
  [(0x160e, 48), (0x1612, 44), (0x1617, 40), (0x161c, 36), (0x1621, 32), (0x1626, 28), (0x162b, 24),
    (0x1630, 20)]

abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 200
machine_literal outerBody := run cfg 200 0x1652 (outer.state cfg)
machine_literal readyBody := run cfg 200 0x160e (ready.state cfg)
machine_literal evenBody := run cfg 200 0x16a3 (inner.state cfg)
machine_literal plainBody := run cfg 200 0x177f (inner'.state cfg)
machine_literal oddBody := run cfg 200 0x1800 (inner.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && outerBody.all (Exit.goes cfg heads self.call)
  && readyBody.all (Exit.goes cfg heads self.call) && evenBody.all (Exit.goes cfg heads self.call)
    && plainBody.all (Exit.goes cfg heads self.call)
  && oddBody.all (Exit.goes cfg heads self.call)) = true := by decide +kernel

/-- What the registers of the loop over the results hold. -/
structure Regs (i o length f : W64) (h : Heap) (F : AsIf.Optimizations.LineBatch.Filter W64)
    (n p q r u fl b a w N fo m z : W64) (K : Heap) : Prop where
  good : Good 16 i o length f h F
  row : ∃ q, n.toNat = 8*q
  res : Results F 16 i o length h n.toNat K
  hp : p.toNat = i.toNat + 8*n.toNat
  hq : q.toNat + 128*F.size1 = i.toNat + 8*n.toNat + 56
  hr : r.toNat = (i.toNat + 8*n.toNat + 128*F.size1 + 56) % 2^64
  hu : u.toNat = o.toNat + 8*n.toNat
  flag : fl = flag h f
  hb : b = field h f 2
  ha : a = field h f 1
  hw : w = field h f 0
  hN : N.toNat = 16*length.toNat
  hfo : fo.toNat = 128*F.first.toNat
  hm : m.toInt = -(F.size1 : Nat)
  hz : z = F.fw F.first

/-- `rdi`, `r14`, `r15` and `rsi` go to the next 8 results. -/
theorem Regs.next {i o length f : W64} {h : Heap} {F : AsIf.Optimizations.LineBatch.Filter W64}
    {n p q r u fl b a w N fo m z : W64} {K K' : Heap}
    (g : Regs i o length f h F n p q r u fl b a w N fo m z K)
    (res : Results F 16 i o length h (n.toNat + 8) K') :
    Regs i o length f h F (n + 8#64) (p + 64#64) (q + 64#64) (r + 64#64) (u + 64#64) fl b a w N fo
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
  | [n, p, q, r, u, fl, b, a, w, N, fo, m, z] => ∃ F, Regs i o length f h F n p q r u fl b a w N
    fo m z K
  | _ => False

/-- The sums with all terms. -/
def Ready (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, q, r, u, fl, b, a, w, N, fo, m, z, s0, s1, s2, s3, s4, s5, s6, s7] =>
    ∃ F, Regs i o length f h F n p q r u fl b a w N fo m z K ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] = (List.range 8).map
        (cell F (view h i.toNat) n.toNat F.count)
  | _ => False

/-- At a loop over the weights of a symmetric or antisymmetric filter. -/
def Inner (kind : AsIf.Optimizations.LineBatch.Kind) (i o length f : W64) (h : Heap) (l : List W64)
    (K : Heap) : Prop :=
  match l with
  | [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] =>
    ∃ F t, Regs i o length f h F n p q r u fl b a w N fo m z K ∧ F.kind = kind ∧ t < F.count ∧
      (x.toNat + 128*t = i.toNat + 8*n.toNat + 128*F.size1 + 56 ∧
        y.toNat + 128*F.size1 = i.toNat + 8*n.toNat + 56 + 128*t ∧ d.toInt = (t : Int) - F.size1) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] = (List.range 8).map (cell F (view h i.toNat) n.toNat t)
  | _ => False

/-- The same for another filter. -/
def Inner' (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, d, s0, s1, s2, s3, s4, s5, s6, s7] =>
    ∃ F t, Regs i o length f h F n p q r u fl b a w N fo m z K ∧ F.kind = .general ∧ t < F.count ∧
      (x.toNat + 128*F.size1 = i.toNat + 8*n.toNat + 56 + 128*t ∧ d.toInt = (t : Int) - F.size1) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] = (List.range 8).map (cell F (view h i.toNat) n.toNat t)
  | _ => False

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [i, o, length, f] => match off with
    | 0x160e => Ready i o length f h vs K
    | 0x1652 => Outer i o length f h vs K
    | 0x16a3 => Inner .symmetric i o length f h vs K
    | 0x177f => Inner' i o length f h vs K
    | 0x1800 => Inner .antisymmetric i o length f h vs K
    | _ => False
  | _ => False

/-- The results that are left count more than the weights. -/
def left (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let done := 16*(args.getD 2 0).toNat - (vs.getD 0 0).toNat
  match off with
  | 0x160e => toDo h (args.getD 3 0) (done-1) + 1
  | 0x1652 => toDo h (args.getD 3 0) done
  | 0x177f => toDo h (args.getD 3 0) (done-1) +
      ((field h (args.getD 3 0) 2).toNat - (vs.getD 14 0).toInt).toNat + 2
  | _ => toDo h (args.getD 3 0) (done-1) + (-(vs.getD 15 0).toInt).toNat + 2

abbrev start (regs : Defs) (ret i o length f : W64) : Defs :=
  Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)] [i, o, length, f]

abbrev Goal (X : HCtx) (h : Heap) (i o length f : W64) (off : Nat) (vs : List W64) (K : Heap)
  : Post :=
  MeetsH cfg heads X.base self.call (groupPost [i, o, length, f] h) fun off' us K' =>
    Inv [i, o, length, f] h off' us K' ∧
      left [i, o, length, f] h off' us K' < left [i, o, length, f] h off vs K

theorem ready_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo m z s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Ready i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    readyBody.wpH X (Goal X h i o length f 0x160e
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, s0, s1, s2, s3, s4, s5, s6, s7]) := by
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
    rw [x86_lt (by omega) (by omega), decide_eq_false_iff_not, n'] at z
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, groupDone (by omega) all g.good⟩
  · rename_i z
    wp_vals
    rw [x86_lt (by omega) (by omega), decide_eq_true_eq, n'] at z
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
    (n p q r u fl b a w N fo m z x d s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Inner' i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, d, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    plainBody.wpH X (Goal X h i o length f 0x177f
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, d, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, d, s0, s1, s2, s3, s4, s5, s6, s7]) := by
  obtain ⟨F, t, g, kind, lt', ⟨hx, hd⟩, hs⟩ := inv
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
  obtain rfl := g.hb
  obtain ⟨cn, -⟩ := whole kind
  have A : (x.toNat : Int) = i.toNat + 8*n.toNat + 56 + 128*(t - F.size1 : Int) := by omega
  unfold plainBody
  wp_run
  refine load_weight g.good g.res.out rfl (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) (by omega) fun _ e => ?_
  subst e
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
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more] at z
    replace z : (field h f 2).toInt ≠ (d + 1#64).toInt := fun h => z (BitVec.eq_of_toInt_eq h)
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have s2 : (field h f 2).toInt = (F.size2 : Nat) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), e2]
    have x' : (x + 128#64).toNat = x.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner' sums outer
    wp_ends
    wp_prune
    wp_inline
    simp only [plain_cell fw kind, plain_cell' fw kind]
    have lt2 : t + 1 < F.count := by omega
    refine ⟨⟨F, t+1, g, kind, lt2, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) +
      ((field h f 2).toNat - (d + 1#64).toInt).toNat + 2 <
      toDo h f (16*length.toNat - n.toNat - 1) + ((field h f 2).toNat - d.toInt).toNat + 2
    omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last] at z
    replace z : (field h f 2).toInt = (d + 1#64).toInt := congrArg BitVec.toInt z
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have s2 : (field h f 2).toInt = (F.size2 : Nat) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), e2]
    have x' : (x + 128#64).toNat = x.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold ready sums outer
    wp_ends
    wp_prune
    wp_inline
    simp only [plain_cell fw kind, plain_cell' fw kind]
    have all : t + 1 = F.count := by omega
    rw [all]
    refine ⟨⟨F, g, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + 1 <
      toDo h f (16*length.toNat - n.toNat - 1) + ((field h f 2).toNat - d.toInt).toNat + 2
    omega

theorem even_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo m z x y d s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Inner .symmetric i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    evenBody.wpH X (Goal X h i o length f 0x16a3
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7]) := by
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
  have A : (y.toNat : Int) = i.toNat + 8*n.toNat + 56 + 128*(t - F.size1 : Int) := by omega
  have B : (x.toNat : Int) = i.toNat + 8*n.toNat + 56 + 128*(-(t - F.size1) : Int) := by omega
  unfold evenBody
  wp_run
  refine load_weight g.good g.res.out rfl (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more] at z
    replace z : (d + 1#64).toInt ≠ 0 := fun h => z (BitVec.eq_of_toInt_eq h)
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have x' : (x + 18446744073709551488#64).toNat = x.toNat - 128 := by
      have : (18446744073709551488#64 : W64).toNat = 18446744073709551488 := rfl
      rw [BitVec.toNat_add]; omega
    have y' : (y + 128#64).toNat = y.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner sums outer
    wp_ends
    wp_prune
    wp_inline
    simp only [even_cell fw kind, even_cell' fw kind]
    have lt2 : t + 1 < F.count := by omega
    refine ⟨⟨F, t+1, g, kind, lt2, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + (-(d + 1#64).toInt).toNat + 2 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last] at z
    replace z : (d + 1#64).toInt = 0 := congrArg BitVec.toInt z
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have x' : (x + 18446744073709551488#64).toNat = x.toNat - 128 := by
      have : (18446744073709551488#64 : W64).toNat = 18446744073709551488 := rfl
      rw [BitVec.toNat_add]; omega
    have y' : (y + 128#64).toNat = y.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold ready sums outer
    wp_ends
    wp_prune
    wp_inline
    simp only [even_cell fw kind, even_cell' fw kind]
    have all : t + 1 = F.count := by omega
    rw [all]
    refine ⟨⟨F, g, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + 1 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega

theorem odd_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo m z x y d s0 s1 s2 s3 s4 s5 s6 s7 : W64)
    (inv : Inner .antisymmetric i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) :
    oddBody.wpH X (Goal X h i o length f 0x1800
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z, x, y, d, s0, s1, s2, s3, s4, s5, s6, s7]) := by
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
  have A : (y.toNat : Int) = i.toNat + 8*n.toNat + 56 + 128*(t - F.size1 : Int) := by omega
  have B : (x.toNat : Int) = i.toNat + 8*n.toNat + 56 + 128*(-(t - F.size1) : Int) := by omega
  unfold oddBody
  wp_run
  refine load_weight g.good g.res.out rfl (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 0 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 1 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 2 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 3 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 4 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 5 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 6 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row A (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  refine load_num g.good g.res g.row B (by omega) (by omega) 7 (by wp_far) (by decide)
    (by decide) fun _ e => ?_
  subst e
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more] at z
    replace z : (d + 1#64).toInt ≠ 0 := fun h => z (BitVec.eq_of_toInt_eq h)
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have x' : (x + 18446744073709551488#64).toNat = x.toNat - 128 := by
      have : (18446744073709551488#64 : W64).toNat = 18446744073709551488 := rfl
      rw [BitVec.toNat_add]; omega
    have y' : (y + 128#64).toNat = y.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner sums outer
    wp_ends
    wp_prune
    wp_inline
    simp only [odd_cell fw kind, odd_cell' fw kind]
    have lt2 : t + 1 < F.count := by omega
    refine ⟨⟨F, t+1, g, kind, lt2, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + (-(d + 1#64).toInt).toNat + 2 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last] at z
    replace z : (d + 1#64).toInt = 0 := congrArg BitVec.toInt z
    have d' : (d + 1#64).toInt = (t : Int) + 1 - F.size1 :=
      further (by rw [hd]; show _ + (1:Int) = _; omega) (by omega) (by omega)
    have x' : (x + 18446744073709551488#64).toNat = x.toNat - 128 := by
      have : (18446744073709551488#64 : W64).toNat = 18446744073709551488 := rfl
      rw [BitVec.toNat_add]; omega
    have y' : (y + 128#64).toNat = y.toNat + 128 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show _ + 128 < _; omega)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold ready sums outer
    wp_ends
    wp_prune
    wp_inline
    simp only [odd_cell fw kind, odd_cell' fw kind]
    have all : t + 1 = F.count := by omega
    rw [all]
    refine ⟨⟨F, g, rfl⟩, ?_⟩
    show toDo h f (16*length.toNat - n.toNat - 1) + 1 <
      toDo h f (16*length.toNat - n.toNat - 1) + (-d.toInt).toNat + 2
    omega

theorem outer_wp (X : HCtx) (h K : Heap) (i o length f ret : W64) (regs : Defs)
    (n p q r u fl b a w N fo m z : W64)
    (inv : Outer i o length f h
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z] K) :
    outerBody.wpH X (Goal X h i o length f 0x1652
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z] K) K
      ((start regs ret i o length f).loop 128
      [n, p, q, r, u, fl, b, a, w, N, fo, m, z]) := by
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
    rw [x86_test32 fl', decide_eq_false_iff_not] at z
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [x86_neg32 fl', decide_eq_false_iff_not] at z
      wp_run
      have kind := kd.trans (kind_odd (by omega))
      obtain ⟨cn, -, s2⟩ := half F (by rw [kind]; nofun)
      wp_branch
      · rename_i z
        wp_vals
        rw [x86_pos (by omega), decide_eq_false_iff_not] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold ready sums outer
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
        rw [x86_pos (by omega), decide_eq_true_eq] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold inner sums outer
        wp_ends
        wp_prune
        wp_inline
        simp only [first_cell g.hz hc]
        have some : 0 < F.count := by omega
        have m' := g.hm
        refine ⟨⟨F, 0, g, kind, some, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
        show toDo h f (16*length.toNat - n.toNat - 1) +
          (-m.toInt).toNat + 2 < toDo h f (16*length.toNat - n.toNat)
        omega
    · rename_i z
      wp_vals
      rw [x86_neg32 fl', decide_eq_true_eq] at z
      wp_run
      have kind := kd.trans (kind_plain (by omega))
      obtain ⟨cn, -⟩ := whole kind
      have s2 : (field h f 2).toInt = (F.size2 : Nat) := by
        rw [BitVec.toInt_eq_toNat_of_lt (by omega), e2]
      wp_branch
      · rename_i z
        wp_vals
        rw [x86_gt, s2, g.hm, decide_eq_false_iff_not] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold ready sums outer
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
        rw [x86_gt, s2, g.hm, decide_eq_true_eq] at z
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold inner' sums outer
        wp_ends
        wp_prune
        wp_inline
        simp only [first_cell g.hz hc]
        have some : 0 < F.count := by omega
        have m' := g.hm
        refine ⟨⟨F, 0, g, kind, some, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        show toDo h f (16*length.toNat - n.toNat - 1) +
          ((field h f 2).toNat - m.toInt).toNat + 2 < toDo h f (16*length.toNat - n.toNat)
        omega
  · rename_i z
    wp_vals
    rw [x86_test32 fl', decide_eq_true_eq] at z
    wp_run
    have kind := kd.trans (kind_even z.1 z.2)
    obtain ⟨cn, -, s2⟩ := half F (by rw [kind]; nofun)
    wp_branch
    · rename_i z
      wp_vals
      rw [x86_pos (by omega), decide_eq_false_iff_not] at z
      wp_run
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold ready sums outer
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
      rw [x86_pos (by omega), decide_eq_true_eq] at z
      wp_run
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold inner sums outer
      wp_ends
      wp_prune
      wp_inline
      simp only [first_cell g.hz hc]
      have some : 0 < F.count := by omega
      have m' := g.hm
      refine ⟨⟨F, 0, g, kind, some, ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
      show toDo h f (16*length.toNat - n.toNat - 1) +
          (-m.toInt).toNat + 2 < toDo h f (16*length.toNat - n.toNat)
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
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    wp_run
    unfold Prog.wpH
    exact MeetsH.back rfl
      ⟨[], rfl, trivial, groupDone (n := 0) (by omega) (mem_zero F 16 _ _ ▸ .start) g⟩
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    wp_run
    refine load_field g.fields 0 (by omega) (by wp_addr rfl) fun _ e => ?_
    subst e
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
    have k56 : (56#64 : W64).toNat = 56 := rfl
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
      hm := by rw [minus (by omega)]; omega
      hz := by rw [fw] }

/-- The program behind each head. -/
noncomputable def bodies (off : Nat) : Prog :=
  cond (Nat.beq off 0x160e) readyBody (cond (Nat.beq off 0x1652) outerBody
    (cond (Nat.beq off 0x16a3) evenBody (cond (Nat.beq off 0x177f) plainBody oddBody)))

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
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact ready_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact outer_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact even_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact plain_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
          exact odd_wp X h K i o length f ret regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ inv

end CorrelateGroup

end AsIf.X86.Lines
