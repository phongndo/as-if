import AsIf.Machine.Lines.Correlate
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_correlate_line` in the x86-64 image keep the contract `Correlate.line`: the
array `oline` holds the line that `LineBatch.correlateLine` makes, and nothing else has changed.

There are two loops for each kind of filter, one over the results and one over the weights. This is
about the function in our image, which takes the filter as a struct. SciPy has no function of its
own for one line.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Correlate

namespace CorrelateLine

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.Correlate.line
  (X64.call ImageLoop.as_if_correlate_line.offset
    [(7, .word), (6, .word), (2, .word), (1, .word)] []
    0x10)

/-- What the loops keep. `r14` and `rbx` are on the stack. -/
def kept : List (Nat × Val) := [(7, .node 7), (6, .node 6), (2, .node 2), (4, .plus 4 (2^64-16)),
  (5, .node 5), (12, .node 12), (13, .node 13), (15, .node 15)]
def saved : List (Nat × Val) := [(0, .node 127), (2^64-8, .node 14), (2^64-16, .node 3)]

/-- The next result of a symmetric filter: its number in `r10`, the numbers around it at `r11`, the
weights at `rax`, `size1` in `r8`, `-size1` in `rcx` and the last number for it at `r9`. -/
def outer : Head where
  vars := [(10, .word, 64), (11, .word, 64), (0, .word, 64), (8, .word, 64), (1, .word, 64),
    (9, .word, 64)]
  regs := kept
  saved := saved

/-- The next weight: its distance in `r14`, the number on the other side at `rbx`, and the sum in
`xmm0`. -/
def inner : Head where
  vars := outer.vars ++ [(14, .word, 64), (3, .word, 64), (16, .d, 64)]
  regs := kept
  saved := saved

/-- The next result of another filter: its number in `r9`, the numbers around it at `r10`, `-size1`
in `r8`, `size2` in `rcx` and the weights at `rax`. -/
def outer' : Head where
  vars := [(9, .word, 64), (10, .word, 64), (8, .word, 64), (1, .word, 64), (0, .word, 64)]
  regs := kept
  saved := saved

/-- The next weight: its distance in `r11`, and the sum in `xmm0`. -/
def inner' : Head where
  vars := outer'.vars ++ [(11, .word, 64), (16, .d, 64)]
  regs := kept
  saved := saved

def heads : Heads := [(0x1d5f, outer), (0x1d7a, inner), (0x1dc9, outer'), (0x1de6, inner'),
  (0x1e2d, outer), (0x1e48, inner)]
/-- Where the sum that goes to the array can be any NaN. -/
def nans : List (Nat × Nat) :=
  [(0x1d69, 16), (0x1d8e, 16), (0x1dd8, 16), (0x1df6, 16), (0x1e37, 16), (0x1e5c, 16)]

abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 80
machine_literal evenOuter := run cfg 80 0x1d5f (outer.state cfg)
machine_literal evenInner := run cfg 80 0x1d7a (inner.state cfg)
machine_literal plainOuter := run cfg 80 0x1dc9 (outer'.state cfg)
machine_literal plainInner := run cfg 80 0x1de6 (inner'.state cfg)
machine_literal oddOuter := run cfg 80 0x1e2d (outer.state cfg)
machine_literal oddInner := run cfg 80 0x1e48 (inner.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && evenOuter.all (Exit.goes cfg heads self.call)
  && evenInner.all (Exit.goes cfg heads self.call) && plainOuter.all (Exit.goes cfg heads self.call)
  && plainInner.all (Exit.goes cfg heads self.call) && oddOuter.all (Exit.goes cfg heads self.call)
  && oddInner.all (Exit.goes cfg heads self.call)) = true := by decide +kernel

/-- At a loop over the results, with the registers that change or that come from the struct. -/
def Outer (kind : AsIf.Optimizations.LineBatch.Kind) (i o length f : W64) (h : Heap) (l : List W64)
    (K : Heap) : Prop :=
  match l with
  | [n, p, w, s, m, q] => ∃ F, Good 1 i o length f h F ∧ F.kind = kind ∧
      Results F 1 i o length h n.toNat K ∧ p.toNat = i.toNat + 8*n.toNat ∧ w = field h f 0 ∧
      s = field h f 1 ∧ m.toInt = -(F.size1 : Nat) ∧ q.toNat = i.toNat + 8*F.size1 + 8*n.toNat
  | _ => False

def Inner (kind : AsIf.Optimizations.LineBatch.Kind) (i o length f : W64) (h : Heap) (l : List W64)
    (K : Heap) : Prop :=
  match l with
  | [n, p, w, s, m, q, a, r, z] => ∃ F t, Good 1 i o length f h F ∧ F.kind = kind ∧
      Terms F i o length h n.toNat t z K ∧ p.toNat = i.toNat + 8*n.toNat ∧ w = field h f 0 ∧
      s = field h f 1 ∧ m.toInt = -(F.size1 : Nat) ∧ q.toNat = i.toNat + 8*F.size1 + 8*n.toNat ∧
      a.toInt = (t : Int) - F.size1 ∧ r.toNat + 8*t = q.toNat
  | _ => False

def Outer' (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, m, s, w] => ∃ F, Good 1 i o length f h F ∧ F.kind = .general ∧
      Results F 1 i o length h n.toNat K ∧ p.toNat = i.toNat + 8*n.toNat ∧
      m.toInt = -(F.size1 : Nat) ∧ s = field h f 2 ∧ w = field h f 0
  | _ => False

def Inner' (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, m, s, w, a, z] => ∃ F t, Good 1 i o length f h F ∧ F.kind = .general ∧
      Terms F i o length h n.toNat t z K ∧ p.toNat = i.toNat + 8*n.toNat ∧
      m.toInt = -(F.size1 : Nat) ∧ s = field h f 2 ∧ w = field h f 0 ∧
      a.toInt = (t : Int) - F.size1
  | _ => False

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [i, o, length, f] => match off with
    | 0x1d5f => Outer .symmetric i o length f h vs K
    | 0x1d7a => Inner .symmetric i o length f h vs K
    | 0x1dc9 => Outer' i o length f h vs K
    | 0x1de6 => Inner' i o length f h vs K
    | 0x1e2d => Outer .antisymmetric i o length f h vs K
    | 0x1e48 => Inner .antisymmetric i o length f h vs K
    | _ => False
  | _ => False

/-- The results that are left count more than the weights. -/
def left (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let done := (args.getD 2 0).toNat - (vs.getD 0 0).toNat
  match off with
  | 0x1d5f | 0x1dc9 | 0x1e2d => toDo h (args.getD 3 0) done
  | 0x1de6 => toDo h (args.getD 3 0) (done-1) +
      ((field h (args.getD 3 0) 2).toNat - (vs.getD 5 0).toInt).toNat + 1
  | _ => toDo h (args.getD 3 0) (done-1) + (-(vs.getD 6 0).toInt).toNat + 1

abbrev start (regs : Defs) (ret i o length f : W64) : Defs :=
  Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)] [i, o, length, f]

abbrev Goal (X : HCtx) (h : Heap) (i o length f : W64) (off : Nat) (vs : List W64) (K : Heap)
  : Post :=
  MeetsH cfg heads X.base self.call (linePost [i, o, length, f] h) fun off' us K' =>
    Inv [i, o, length, f] h off' us K' ∧
      left [i, o, length, f] h off' us K' < left [i, o, length, f] h off vs K


theorem evenInner_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m q a r z : W64)
  (regs : Defs)
    (inv : Inner .symmetric i o length f h [n, p, w, s, m, q, a, r, z] K) :
    evenInner.wpH X (Goal X h i o length f 0x1d7a [n, p, w, s, m, q, a, r, z] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m, q, a, r, z]) := by
  obtain ⟨F, t, g, kind, st, hp, rfl, rfl, hm, hq, ha, hr⟩ := inv
  have rl := g.lines.room
  have rw' := g.weights.room
  have ro := g.out.room
  have ab := g.above
  have be := g.before
  have lt := st.lt
  have mo := st.more
  have e1 := g.is.size1
  obtain ⟨cn, fi, s2⟩ := half F (by rw [kind]; nofun)
  unfold evenInner
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + (t - F.size1 : Int) * (1 : Nat))
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + -(t - F.size1 : Int) * (1 : Nat))
    (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) (t+1)) := by
    rw [← part_even kind st.sum, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
  have a' : (a + 1#64).toInt = (t : Int) + 1 - F.size1 :=
    further (by rw [ha]; show _ + (1:Int) = _; omega) (by omega) (by omega)
  have r' : (r + 18446744073709551608#64).toNat = r.toNat - 8 := by wp_addr rfl
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more] at z
    replace z : (a + 1#64).toInt ≠ 0 := fun h => z (BitVec.eq_of_toInt_eq h)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, t+1, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, hq, by omega, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + (-(a + 1#64).toInt).toNat + 1 <
      toDo h f (length.toNat - n.toNat - 1) + (-a.toInt).toNat + 1
    omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last] at z
    replace z : (a + 1#64).toInt = 0 := congrArg BitVec.toInt z
    replace pt := pt.2 (by omega)
    have n' := up1 (a := n) (by omega)
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_false_iff_not, Decidable.not_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, done (by omega) pt g⟩
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer
      wp_ends
      wp_prune
      wp_inline
      have q1 : (q + 8#64).toNat = i.toNat + 8*F.size1 + 8*(n + 1#64).toNat := by
        rw [n', up8 hq (by omega)]; omega
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm, q1⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat - 1) +
        (-a.toInt).toNat + 1
        rw [n', ← Nat.sub_sub]
        omega

theorem evenOuter_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m q : W64) (regs : Defs)
    (inv : Outer .symmetric i o length f h [n, p, w, s, m, q] K) :
    evenOuter.wpH X (Goal X h i o length f 0x1d5f [n, p, w, s, m, q] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m, q]) := by
  obtain ⟨F, g, kind, st, hp, rfl, rfl, hm, hq⟩ := inv
  have rl := g.lines.room
  have rw' := g.weights.room
  have ro := g.out.room
  have ab := g.above
  have be := g.before
  have lt := st.lt
  have e1 := g.is.size1
  obtain ⟨cn, fi, s2⟩ := half F (by rw [kind]; nofun)
  have td := toDo_succ h f (length.toNat - n.toNat - 1)
  rw [show length.toNat - n.toNat - 1 + 1 = length.toNat - n.toNat by omega] at td
  unfold evenOuter
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + (0:Int) * (1 : Nat))
    (by wp_vals; rw [indexed rfl (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat 0 (by wp_vals; omega) (by omega)
    fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) 0) := by
    rw [part_first fi, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    replace pt := pt.2 (by omega)
    have n' := up1 (a := n) (by omega)
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_false_iff_not, Decidable.not_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, done (by omega) pt g⟩
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer
      wp_ends
      wp_prune
      wp_inline
      have q1 : (q + 8#64).toNat = i.toNat + 8*F.size1 + 8*(n + 1#64).toNat := by
        rw [n', up8 hq (by omega)]; omega
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm, q1⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat)
        rw [n', ← Nat.sub_sub]
        omega
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, 0, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, hq, by omega, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + (-m.toInt).toNat + 1 <
      toDo h f (length.toNat - n.toNat)
    omega

theorem plainInner_wp (X : HCtx) (h K : Heap) (i o length f ret n p m s w a z : W64)
    (regs : Defs) (inv : Inner' i o length f h [n, p, m, s, w, a, z] K) :
    plainInner.wpH X (Goal X h i o length f 0x1de6 [n, p, m, s, w, a, z] K) K
      ((start regs ret i o length f).loop 128 [n, p, m, s, w, a, z]) := by
  obtain ⟨F, t, g, kind, st, hp, hm, rfl, rfl, ha⟩ := inv
  have rl := g.lines.room
  have rw' := g.weights.room
  have ro := g.out.room
  have ab := g.above
  have be := g.before
  have lt := st.lt
  have mo := st.more
  have e1 := g.is.size1
  have e2 := g.is.size2
  obtain ⟨cn, fi⟩ := whole kind
  unfold plainInner
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + (t - F.size1 : Int) * (1 : Nat))
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) (t+1)) := by
    rw [← part_plain kind st.sum, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
  have a' : (a + 1#64).toInt = (t : Int) + 1 - F.size1 :=
    further (by rw [ha]; show _ + (1:Int) = _; omega) (by omega) (by omega)
  have s2 : (field h f 2).toInt = (F.size2 : Nat) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), e2]
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more] at z
    replace z : (field h f 2).toInt ≠ (a + 1#64).toInt := fun h => z (BitVec.eq_of_toInt_eq h)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner' outer'
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, t+1, g, kind, pt.1 (by omega), hp, hm, rfl, rfl, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) +
        ((field h f 2).toNat - (a + 1#64).toInt).toNat + 1 <
      toDo h f (length.toNat - n.toNat - 1) + ((field h f 2).toNat - a.toInt).toNat + 1
    omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last] at z
    replace z : (field h f 2).toInt = (a + 1#64).toInt := congrArg BitVec.toInt z
    replace pt := pt.2 (by omega)
    have n' := up1 (a := n) (by omega)
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_false_iff_not, Decidable.not_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, done (by omega) pt g⟩
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer'
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, hm, rfl, rfl⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat - 1) +
        ((field h f 2).toNat - a.toInt).toNat + 1
        rw [n', ← Nat.sub_sub]
        omega

theorem plainOuter_wp (X : HCtx) (h K : Heap) (i o length f ret n p m s w : W64) (regs : Defs)
    (inv : Outer' i o length f h [n, p, m, s, w] K) :
    plainOuter.wpH X (Goal X h i o length f 0x1dc9 [n, p, m, s, w] K) K
      ((start regs ret i o length f).loop 128 [n, p, m, s, w]) := by
  obtain ⟨F, g, kind, st, hp, hm, rfl, rfl⟩ := inv
  have rl := g.lines.room
  have rw' := g.weights.room
  have ro := g.out.room
  have ab := g.above
  have be := g.before
  have lt := st.lt
  have e1 := g.is.size1
  have e2 := g.is.size2
  obtain ⟨cn, fi⟩ := whole kind
  have td := toDo_succ h f (length.toNat - n.toNat - 1)
  rw [show length.toNat - n.toNat - 1 + 1 = length.toNat - n.toNat by omega] at td
  have an := indexed (a := i) (i := n) rfl (by omega)
  have on := indexed (a := o) (i := n) rfl (by omega)
  unfold plainOuter
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + (F.size2 : Int) * (1 : Nat))
    (by wp_vals; rw [indexed an (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat F.size2
    (by wp_vals; rw [indexed rfl (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) 0) := by
    rw [part_first fi, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact on) lt l fun K' out => ?_
  have pt := st.put l out
  wp_run
  have s2 : (field h f 2).toInt = (F.size2 : Nat) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), e2]
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_gt, s2, hm, decide_eq_false_iff_not] at z
    replace pt := pt.2 (by omega)
    have n' := up1 (a := n) (by omega)
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_false_iff_not, Decidable.not_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, done (by omega) pt g⟩
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer'
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, hm, rfl, rfl⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat)
        rw [n', ← Nat.sub_sub]
        omega
  · rename_i z
    wp_vals
    rw [x86_gt, s2, hm, decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner' outer'
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, 0, g, kind, pt.1 (by omega), hp, hm, rfl, rfl, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + ((field h f 2).toNat - m.toInt).toNat + 1 < toDo h
      f (length.toNat - n.toNat)
    omega

theorem oddInner_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m q a r z : W64) (regs : Defs)
    (inv : Inner .antisymmetric i o length f h [n, p, w, s, m, q, a, r, z] K) :
    oddInner.wpH X (Goal X h i o length f 0x1e48 [n, p, w, s, m, q, a, r, z] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m, q, a, r, z]) := by
  obtain ⟨F, t, g, kind, st, hp, rfl, rfl, hm, hq, ha, hr⟩ := inv
  have rl := g.lines.room
  have rw' := g.weights.room
  have ro := g.out.room
  have ab := g.above
  have be := g.before
  have lt := st.lt
  have mo := st.more
  have e1 := g.is.size1
  obtain ⟨cn, fi, s2⟩ := half F (by rw [kind]; nofun)
  unfold oddInner
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + (t - F.size1 : Int) * (1 : Nat))
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + -(t - F.size1 : Int) * (1 : Nat))
    (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat (t - F.size1 : Int)
    (by wp_vals; exact along8 (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) (t+1)) := by
    rw [← part_odd kind st.sum, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
  have a' : (a + 1#64).toInt = (t : Int) + 1 - F.size1 :=
    further (by rw [ha]; show _ + (1:Int) = _; omega) (by omega) (by omega)
  have r' : (r + 18446744073709551608#64).toNat = r.toNat - 8 := by wp_addr rfl
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more] at z
    replace z : (a + 1#64).toInt ≠ 0 := fun h => z (BitVec.eq_of_toInt_eq h)
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, t+1, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, hq, by omega, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + (-(a + 1#64).toInt).toNat + 1 <
      toDo h f (length.toNat - n.toNat - 1) + (-a.toInt).toNat + 1
    omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last] at z
    replace z : (a + 1#64).toInt = 0 := congrArg BitVec.toInt z
    replace pt := pt.2 (by omega)
    have n' := up1 (a := n) (by omega)
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_false_iff_not, Decidable.not_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, done (by omega) pt g⟩
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer
      wp_ends
      wp_prune
      wp_inline
      have q1 : (q + 8#64).toNat = i.toNat + 8*F.size1 + 8*(n + 1#64).toNat := by
        rw [n', up8 hq (by omega)]; omega
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm, q1⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat - 1) +
        (-a.toInt).toNat + 1
        rw [n', ← Nat.sub_sub]
        omega

theorem oddOuter_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m q : W64) (regs : Defs)
    (inv : Outer .antisymmetric i o length f h [n, p, w, s, m, q] K) :
    oddOuter.wpH X (Goal X h i o length f 0x1e2d [n, p, w, s, m, q] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m, q]) := by
  obtain ⟨F, g, kind, st, hp, rfl, rfl, hm, hq⟩ := inv
  have rl := g.lines.room
  have rw' := g.weights.room
  have ro := g.out.room
  have ab := g.above
  have be := g.before
  have lt := st.lt
  have e1 := g.is.size1
  obtain ⟨cn, fi, s2⟩ := half F (by rw [kind]; nofun)
  have td := toDo_succ h f (length.toNat - n.toNat - 1)
  rw [show length.toNat - n.toNat - 1 + 1 = length.toNat - n.toNat by omega] at td
  unfold oddOuter
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + (0:Int) * (1 : Nat))
    (by wp_vals; rw [indexed rfl (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat 0 (by wp_vals; omega) (by omega)
    fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) 0) := by
    rw [part_first fi, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    replace pt := pt.2 (by omega)
    have n' := up1 (a := n) (by omega)
    wp_run
    wp_branch
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_false_iff_not, Decidable.not_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, done (by omega) pt g⟩
    · rename_i z
      wp_vals
      rw [jump_eq, decide_eq_true_eq] at z
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer
      wp_ends
      wp_prune
      wp_inline
      have q1 : (q + 8#64).toNat = i.toNat + 8*F.size1 + 8*(n + 1#64).toNat := by
        rw [n', up8 hq (by omega)]; omega
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm, q1⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat)
        rw [n', ← Nat.sub_sub]
        omega
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, 0, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, hq, by omega, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + (-m.toInt).toNat + 1 <
      toDo h f (length.toNat - n.toNat)
    omega

theorem first_wp (X : HCtx) (h : Heap) (i o length f ret : W64) (regs : Defs)
    (p : pre 1 [i, o, length, f] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (linePost [i, o, length, f] h)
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
  have fl := flag_lt h f
  unfold first
  wp_run
  refine load_field g.fields 0 (by omega) (by wp_addr rfl) fun _ e => ?_
  subst e
  wp_run
  refine load_field g.fields 1 (by omega) (by wp_addr rfl) fun _ e => ?_
  subst e
  wp_run
  refine load_flag g.fields (by wp_addr rfl) fun _ e => ?_
  subst e
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_pos32 fl, decide_eq_false_iff_not] at z
    wp_run
    wp_branch
    · rename_i y
      wp_vals
      rw [x86_sign fl, decide_eq_false_iff_not] at y
      wp_run
      wp_branch
      · rename_i y
        wp_vals
        rw [x86_pos (by omega), decide_eq_false_iff_not] at y
        wp_run
        unfold Prog.wpH
        exact MeetsH.back rfl
          ⟨[], rfl, trivial, done (n := 0) (by omega) (mem_zero F 1 _ _ ▸ .start) g⟩
      · rename_i y
        wp_vals
        rw [x86_pos (by omega), decide_eq_true_eq] at y
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold outer
        wp_ends
        wp_prune
        wp_inline
        have k := kd.trans (kind_odd (by omega))
        obtain ⟨-, -, s2⟩ := half F (by rw [k]; nofun)
        have m := minus (s := field h f 1) (by omega)
        have q1 := indexed (a := i) (i := field h f 1) rfl (by omega)
        rw [← e1] at m q1
        exact ⟨F, g, k, .start (by omega), rfl, rfl, rfl, m, q1⟩
    · rename_i y
      wp_vals
      rw [x86_sign fl, decide_eq_true_eq] at y
      wp_run
      wp_branch
      · rename_i y
        wp_vals
        rw [x86_pos (by omega), decide_eq_false_iff_not] at y
        wp_run
        unfold Prog.wpH
        exact MeetsH.back rfl
          ⟨[], rfl, trivial, done (n := 0) (by omega) (mem_zero F 1 _ _ ▸ .start) g⟩
      · rename_i y
        wp_vals
        rw [x86_pos (by omega), decide_eq_true_eq] at y
        wp_run
        refine load_field g.fields 2 (by omega) (by wp_addr rfl) fun _ e => ?_
        subst e
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold outer'
        wp_ends
        wp_prune
        wp_inline
        have k := kd.trans (kind_plain (by omega))
        have m := minus (s := field h f 1) (by omega)
        rw [← e1] at m
        exact ⟨F, g, k, .start (by omega), rfl, m, rfl, rfl⟩
  · rename_i z
    wp_vals
    rw [x86_pos32 fl, decide_eq_true_eq] at z
    wp_run
    wp_branch
    · rename_i y
      wp_vals
      rw [x86_pos (by omega), decide_eq_false_iff_not] at y
      wp_run
      unfold Prog.wpH
      exact MeetsH.back rfl
        ⟨[], rfl, trivial, done (n := 0) (by omega) (mem_zero F 1 _ _ ▸ .start) g⟩
    · rename_i y
      wp_vals
      rw [x86_pos (by omega), decide_eq_true_eq] at y
      wp_run
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer
      wp_ends
      wp_prune
      wp_inline
      have k := kd.trans (kind_even z.1 z.2)
      obtain ⟨-, -, s2⟩ := half F (by rw [k]; nofun)
      have m := minus (s := field h f 1) (by omega)
      have q1 := indexed (a := i) (i := field h f 1) rfl (by omega)
      rw [← e1] at m q1
      exact ⟨F, g, k, .start (by omega), rfl, rfl, rfl, m, q1⟩

/-- The program behind each head. -/
noncomputable def bodies (off : Nat) : Prog :=
  cond (Nat.beq off 0x1d5f) evenOuter (cond (Nat.beq off 0x1d7a) evenInner
    (cond (Nat.beq off 0x1dc9) plainOuter (cond (Nat.beq off 0x1de6) plainInner
      (cond (Nat.beq off 0x1e2d) oddOuter oddInner))))

/-- **The machine code of `as_if_correlate_line` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := bodies) Inv left first.eq (by decide +kernel)
    ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨evenOuter.eq, by decide +kernel⟩
    · exact ⟨evenInner.eq, by decide +kernel⟩
    · exact ⟨plainOuter.eq, by decide +kernel⟩
    · exact ⟨plainInner.eq, by decide +kernel⟩
    · exact ⟨oddOuter.eq, by decide +kernel⟩
    · exact ⟨oddInner.eq, by decide +kernel⟩
  · intro X K args regs ret hl p
    match args, hl with
    | [i, o, length, f], _ => exact first_wp X K i o length f ret regs p
  · intro X h K args regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match args, hl with
    | [i, o, length, f], _ =>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · match vs, hv with
        | [_, _, _, _, _, _], _ => exact evenOuter_wp X h K i o length f ret _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _], _ =>
          exact evenInner_wp X h K i o length f ret _ _ _ _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _], _ =>
          exact plainOuter_wp X h K i o length f ret _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _], _ =>
          exact plainInner_wp X h K i o length f ret _ _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _], _ => exact oddOuter_wp X h K i o length f ret _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _], _ =>
          exact oddInner_wp X h K i o length f ret _ _ _ _ _ _ _ _ _ regs inv

end CorrelateLine

end AsIf.X86.Lines
