import AsIf.Machine.Lines.Correlate
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_correlate_line` in the AArch64 image keep the contract `Correlate.line`: the
array `oline` holds the line that `LineBatch.correlateLine` makes, and nothing else has changed.

There are two loops for each kind of filter, one over the results and one over the weights. This is
about the function in our image, which takes the filter as a struct. SciPy has no function of its
own for one line.
-/

namespace AsIf.AArch64.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Correlate

namespace CorrelateLine

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.Correlate.line
  (A64.call ImageLoop.as_if_correlate_line.offset
    [(0, .word), (1, .word), (2, .word), (3, .word)] [])

def kept : List (Nat × Val) := [(0, .node 0), (1, .node 1), (2, .node 2), (30, .node 30),
  (31, .node 31)] ++ A64.keep.map fun r => (r, .node r)

/-- The next result of a symmetric filter: its number in `x10`, the numbers around it at `x12`, the
weights at `x8`, `size1` in `x9` and `-8*size1` in `x11`. -/
def outer : Head where
  vars := [(10, .word, 64), (12, .word, 64), (8, .word, 64), (9, .word, 64), (11, .word, 64)]
  regs := kept

/-- The next weight: its distance in `x13`, `x14` weights to do, and the sum in `d0`. -/
def inner : Head where
  vars := outer.vars ++ [(13, .word, 64), (14, .word, 64), (32, .d, 64)]
  regs := kept

/-- The next result of another filter: its number in `x10`, the first number for it at `x14`, the
weights at `x8` and the first of them at `x13`, `-size1` in `x12`, `size2` in `x11` and the number
of terms in `x9`. -/
def outer' : Head where
  vars := [(10, .word, 64), (14, .word, 64), (13, .word, 64), (12, .word, 64), (11, .word, 64),
    (9, .word, 64), (8, .word, 64)]
  regs := kept

/-- The next weight at `x16`, the next number at `x15`, `x17` weights to do, and the sum in `d0`. -/
def inner' : Head where
  vars := outer'.vars ++ [(15, .word, 64), (16, .word, 64), (17, .word, 64), (32, .d, 64)]
  regs := kept

def heads : Heads := [(0x39b4, outer), (0x39d4, inner), (0x3a3c, outer'), (0x3a68, inner'),
  (0x3aac, outer), (0x3acc, inner)]
/-- Where the sum that goes to the array can be any NaN. -/
def nans : List (Nat × Nat) :=
  [(0x39c4, 32), (0x39f4, 32), (0x3a54, 32), (0x3a7c, 32), (0x3abc, 32), (0x3aec, 32)]

abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 80
machine_literal evenOuter := run cfg 80 0x39b4 (outer.state cfg)
machine_literal evenInner := run cfg 80 0x39d4 (inner.state cfg)
machine_literal plainOuter := run cfg 80 0x3a3c (outer'.state cfg)
machine_literal plainInner := run cfg 80 0x3a68 (inner'.state cfg)
machine_literal oddOuter := run cfg 80 0x3aac (outer.state cfg)
machine_literal oddInner := run cfg 80 0x3acc (inner.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && evenOuter.all (Exit.goes cfg heads self.call)
  && evenInner.all (Exit.goes cfg heads self.call) && plainOuter.all (Exit.goes cfg heads self.call)
  && plainInner.all (Exit.goes cfg heads self.call) && oddOuter.all (Exit.goes cfg heads self.call)
  && oddInner.all (Exit.goes cfg heads self.call)) = true := by decide +kernel

/-- At a loop over the results, with the registers that change or that come from the struct. -/
def Outer (kind : AsIf.Optimizations.LineBatch.Kind) (i o length f : W64) (h : Heap) (l : List W64)
  (K : Heap) : Prop :=
  match l with
  | [n, p, w, s, m] => ∃ F, Good 1 i o length f h F ∧ F.kind = kind ∧ Results F 1 i o length h
    n.toNat K ∧
      p.toNat = i.toNat + 8*n.toNat ∧ w = field h f 0 ∧ s = field h f 1 ∧ m.toInt =
        -(8*F.size1 : Nat)
  | _ => False

def Inner (kind : AsIf.Optimizations.LineBatch.Kind) (i o length f : W64) (h : Heap) (l : List W64)
  (K : Heap) : Prop :=
  match l with
  | [n, p, w, s, m, a, r, z] => ∃ F t, Good 1 i o length f h F ∧ F.kind = kind ∧
      Terms F i o length h n.toNat t z K ∧
      p.toNat = i.toNat + 8*n.toNat ∧ w = field h f 0 ∧ s = field h f 1 ∧
      m.toInt = -(8*F.size1 : Nat) ∧ a.toInt = 8*((t : Int) - F.size1) ∧ r.toNat + t = F.size1
  | _ => False

def Outer' (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, q, m, s, c, w] => ∃ F, Good 1 i o length f h F ∧ F.kind = .general ∧
      Results F 1 i o length h n.toNat K ∧ p.toNat + 8*F.size1 = i.toNat + 8*n.toNat ∧
      q.toNat + 8*F.size1 = w.toNat ∧ m.toInt = -(F.size1 : Nat) ∧ s = field h f 2 ∧
      c.toNat = F.size1 + F.size2 ∧ w = field h f 0
  | _ => False

def Inner' (i o length f : W64) (h : Heap) (l : List W64) (K : Heap) : Prop :=
  match l with
  | [n, p, q, m, s, c, w, a, b, r, z] => ∃ F t, Good 1 i o length f h F ∧ F.kind = .general ∧
      Terms F i o length h n.toNat t z K ∧ p.toNat + 8*F.size1 = i.toNat + 8*n.toNat ∧
      q.toNat + 8*F.size1 = w.toNat ∧ m.toInt = -(F.size1 : Nat) ∧ s = field h f 2 ∧
      c.toNat = F.size1 + F.size2 ∧ w = field h f 0 ∧
      a.toNat + 8*F.size1 = i.toNat + 8*n.toNat + 8*t ∧ b.toNat + 8*F.size1 = w.toNat + 8*t ∧
      r.toNat + t = F.size1 + F.size2
  | _ => False

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [i, o, length, f] => match off with
    | 0x39b4 => Outer .symmetric i o length f h vs K
    | 0x39d4 => Inner .symmetric i o length f h vs K
    | 0x3a3c => Outer' i o length f h vs K
    | 0x3a68 => Inner' i o length f h vs K
    | 0x3aac => Outer .antisymmetric i o length f h vs K
    | 0x3acc => Inner .antisymmetric i o length f h vs K
    | _ => False
  | _ => False

/-- The results that are left count more than the weights. -/
def left (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  let done := (args.getD 2 0).toNat - (vs.getD 0 0).toNat
  match off with
  | 0x39b4 | 0x3a3c | 0x3aac => toDo h (args.getD 3 0) done
  | 0x3a68 => toDo h (args.getD 3 0) (done-1) + (vs.getD 9 0).toNat + 1
  | _ => toDo h (args.getD 3 0) (done-1) + (vs.getD 6 0).toNat + 1

abbrev start (regs : Defs) (ret i o length f : W64) : Defs :=
  Defs.start regs ret [(0, .word), (1, .word), (2, .word), (3, .word)] [i, o, length, f]

abbrev Goal (X : HCtx) (h : Heap) (i o length f : W64) (off : Nat) (vs : List W64) (K : Heap)
  : Post :=
  MeetsH cfg heads X.base self.call (linePost [i, o, length, f] h) fun off' us K' =>
    Inv [i, o, length, f] h off' us K' ∧
      left [i, o, length, f] h off' us K' < left [i, o, length, f] h off vs K


theorem evenInner_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m a r z : W64) (regs : Defs)
    (inv : Inner .symmetric i o length f h [n, p, w, s, m, a, r, z] K) :
    evenInner.wpH X (Goal X h i o length f 0x39d4 [n, p, w, s, m, a, r, z] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m, a, r, z]) := by
  obtain ⟨F, t, g, kind, st, hp, rfl, rfl, hm, ha, hr⟩ := inv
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
    (by wp_vals; exact along (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + -(t - F.size1 : Int) * (1 : Nat))
    (by wp_vals; rw [indexed hp (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat (t - F.size1 : Int)
    (by wp_vals; exact along (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) (t+1)) := by
    rw [← part_even kind st.sum, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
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
    rw [less_one]
    have d := down (c := r) (by omega)
    refine ⟨⟨F, t+1, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, ?_, by omega⟩, ?_⟩
    · exact further (by rw [ha]; show _ + (8:Int) = _; omega) (by omega) (by omega)
    · show toDo h f (length.toNat - n.toNat - 1) + (r - 1#64).toNat + 1 <
        toDo h f (length.toNat - n.toNat - 1) + r.toNat + 1
      omega
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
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
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat - 1) +
        r.toNat + 1
        rw [n', ← Nat.sub_sub]
        omega

theorem evenOuter_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m : W64) (regs : Defs)
    (inv : Outer .symmetric i o length f h [n, p, w, s, m] K) :
    evenOuter.wpH X (Goal X h i o length f 0x39b4 [n, p, w, s, m] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m]) := by
  obtain ⟨F, g, kind, st, hp, rfl, rfl, hm⟩ := inv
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
    rw [arm_one (by omega), decide_eq_false_iff_not] at z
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
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat)
        rw [n', ← Nat.sub_sub]
        omega
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, 0, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, by omega, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + (field h f 1).toNat + 1 <
      toDo h f (length.toNat - n.toNat)
    omega

theorem plainInner_wp (X : HCtx) (h K : Heap) (i o length f ret n p q m s c w a b r z : W64)
    (regs : Defs) (inv : Inner' i o length f h [n, p, q, m, s, c, w, a, b, r, z] K) :
    plainInner.wpH X (Goal X h i o length f 0x3a68 [n, p, q, m, s, c, w, a, b, r, z] K) K
      ((start regs ret i o length f).loop 128 [n, p, q, m, s, c, w, a, b, r, z]) := by
  obtain ⟨F, t, g, kind, st, hp, hq, hm, rfl, hc, rfl, ha, hb, hr⟩ := inv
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
    (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat (t - F.size1 : Int)
    (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) (t+1)) := by
    rw [← part_plain kind st.sum, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner' outer'
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have d := down (c := r) (by omega)
    refine ⟨⟨F, t+1, g, kind, pt.1 (by omega), hp, hq, hm, rfl, hc, rfl, ?_, ?_, by omega⟩, ?_⟩
    · rw [up8 rfl (by omega)]; omega
    · rw [up8 rfl (by omega)]; omega
    · show toDo h f (length.toNat - n.toNat - 1) + (r - 1#64).toNat + 1 <
        toDo h f (length.toNat - n.toNat - 1) + r.toNat + 1
      omega
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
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
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, hq, hm, rfl, hc, rfl⟩, ?_⟩
      · rw [n', up8 rfl (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat - 1) +
        r.toNat + 1
        rw [n', ← Nat.sub_sub]
        omega

theorem plainOuter_wp (X : HCtx) (h K : Heap) (i o length f ret n p q m s c w : W64) (regs : Defs)
    (inv : Outer' i o length f h [n, p, q, m, s, c, w] K) :
    plainOuter.wpH X (Goal X h i o length f 0x3a3c [n, p, q, m, s, c, w] K) K
      ((start regs ret i o length f).loop 128 [n, p, q, m, s, c, w]) := by
  obtain ⟨F, g, kind, st, hp, hq, hm, rfl, hc, rfl⟩ := inv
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
  refine load_at st.out g.weights g.apart' (field h f 0).toNat F.size2
    (by wp_vals; rw [indexed rfl (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + (F.size2 : Int) * (1 : Nat))
    (by wp_vals; rw [indexed an (by omega)]; omega) (by omega) fun _ e => ?_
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
    rw [arm_gt, s2, hm, decide_eq_false_iff_not] at z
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
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, hq, hm, rfl, hc, rfl⟩, ?_⟩
      · rw [n', up8 rfl (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat)
        rw [n', ← Nat.sub_sub]
        omega
  · rename_i z
    wp_vals
    rw [arm_gt, s2, hm, decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner' outer'
    wp_ends
    wp_prune
    wp_inline
    refine
      ⟨⟨F, 0, g, kind, pt.1 (by omega), hp, hq, hm, rfl, hc, rfl, by omega, by omega, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + c.toNat + 1 < toDo h f (length.toNat - n.toNat)
    omega

theorem oddInner_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m a r z : W64) (regs : Defs)
    (inv : Inner .antisymmetric i o length f h [n, p, w, s, m, a, r, z] K) :
    oddInner.wpH X (Goal X h i o length f 0x3acc [n, p, w, s, m, a, r, z] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m, a, r, z]) := by
  obtain ⟨F, t, g, kind, st, hp, rfl, rfl, hm, ha, hr⟩ := inv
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
    (by wp_vals; exact along (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.lines g.apart'' i.toNat (n.toNat + -(t - F.size1 : Int) * (1 : Nat))
    (by wp_vals; rw [indexed hp (by omega)]; omega) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine load_at st.out g.weights g.apart' (field h f 0).toNat (t - F.size1 : Int)
    (by wp_vals; exact along (by omega) (by omega) (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_run
  refine any_nan fun v l => ?_
  replace l : Like v (part F (around (view h i.toNat) 1 n.toNat) (t+1)) := by
    rw [← part_odd kind st.sum, g.is.fw]; wp_vals; exact l
  wp_run
  refine store_at st.out g.out n.toNat (by wp_vals; exact indexed rfl (by omega)) lt l fun K'
    out => ?_
  have pt := st.put l out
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
    rw [less_one]
    have d := down (c := r) (by omega)
    refine ⟨⟨F, t+1, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, ?_, by omega⟩, ?_⟩
    · exact further (by rw [ha]; show _ + (8:Int) = _; omega) (by omega) (by omega)
    · show toDo h f (length.toNat - n.toNat - 1) + (r - 1#64).toNat + 1 <
        toDo h f (length.toNat - n.toNat - 1) + r.toNat + 1
      omega
  · rename_i z
    wp_vals
    rw [arm_done, decide_eq_true_eq] at z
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
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat - 1) +
        r.toNat + 1
        rw [n', ← Nat.sub_sub]
        omega

theorem oddOuter_wp (X : HCtx) (h K : Heap) (i o length f ret n p w s m : W64) (regs : Defs)
    (inv : Outer .antisymmetric i o length f h [n, p, w, s, m] K) :
    oddOuter.wpH X (Goal X h i o length f 0x3aac [n, p, w, s, m] K) K
      ((start regs ret i o length f).loop 128 [n, p, w, s, m]) := by
  obtain ⟨F, g, kind, st, hp, rfl, rfl, hm⟩ := inv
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
    rw [arm_one (by omega), decide_eq_false_iff_not] at z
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
      refine ⟨⟨F, g, kind, ⟨by omega, n' ▸ pt⟩, ?_, rfl, rfl, hm⟩, ?_⟩
      · rw [n', up8 hp (by omega)]; omega
      · show toDo h f (length.toNat - (n + 1#64).toNat) < toDo h f (length.toNat - n.toNat)
        rw [n', ← Nat.sub_sub]
        omega
  · rename_i z
    wp_vals
    rw [arm_one (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold inner outer
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨F, 0, g, kind, pt.1 (by omega), hp, rfl, rfl, hm, by omega, by omega⟩, ?_⟩
    show toDo h f (length.toNat - n.toNat - 1) + (field h f 1).toNat + 1 <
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
  refine load_flag g.fields (by wp_addr rfl) fun _ e => ?_
  subst e
  wp_run
  refine load_field g.fields 0 (by omega) (by wp_addr rfl) fun _ e => ?_
  subst e
  wp_run
  refine load_field g.fields 1 (by omega) (by wp_addr rfl) fun _ e => ?_
  subst e
  wp_run
  wp_branch
  · rename_i z
    wp_vals
    rw [arm_pos fl, decide_eq_false_iff_not] at z
    wp_run
    wp_branch
    · rename_i y
      wp_vals
      rw [sign_bit fl, decide_eq_false_iff_not] at y
      wp_run
      wp_branch
      · rename_i y
        wp_vals
        rw [arm_one (by omega), decide_eq_false_iff_not] at y
        wp_run
        unfold Prog.wpH
        exact MeetsH.back rfl
          ⟨[], rfl, trivial, done (n := 0) (by omega) (mem_zero F 1 _ _ ▸ .start) g⟩
      · rename_i y
        wp_vals
        rw [arm_one (by omega), decide_eq_true_eq] at y
        wp_run
        unfold Prog.wpH
        refine MeetsH.head rfl rfl ?_
        unfold outer
        wp_ends
        wp_prune
        wp_inline
        have k := kd.trans (kind_odd (by omega))
        obtain ⟨-, -, s2⟩ := half F (by rw [k]; nofun)
        have m := minus (s := Bi.shl.eval (field h f 1) 3#64) (by rw [shl3 (by omega)]; omega)
        rw [shl3 (by omega), ← e1] at m
        exact ⟨F, g, k, .start (by omega), rfl, rfl, rfl, m⟩
    · rename_i y
      wp_vals
      rw [sign_bit fl, decide_eq_true_eq] at y
      wp_run
      wp_branch
      · rename_i y
        wp_vals
        rw [arm_one (by omega), decide_eq_false_iff_not] at y
        wp_run
        unfold Prog.wpH
        exact MeetsH.back rfl
          ⟨[], rfl, trivial, done (n := 0) (by omega) (mem_zero F 1 _ _ ▸ .start) g⟩
      · rename_i y
        wp_vals
        rw [arm_one (by omega), decide_eq_true_eq] at y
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
        have q1 := behind (a := i) (s := field h f 1) (by omega)
        have q2 := behind (a := field h f 0) (s := field h f 1) (by omega)
        have q3 := apart (a := field h f 1) (c := field h f 2) rfl rfl (by omega)
        rw [← e1] at m
        exact
          ⟨F, g, k, .start (by omega), by show _ = _ + 8*0; omega, by omega, m, rfl, by omega, rfl⟩
  · rename_i z
    wp_vals
    rw [arm_pos fl, decide_eq_true_eq] at z
    wp_run
    wp_branch
    · rename_i y
      wp_vals
      rw [arm_one (by omega), decide_eq_false_iff_not] at y
      wp_run
      unfold Prog.wpH
      exact MeetsH.back rfl
        ⟨[], rfl, trivial, done (n := 0) (by omega) (mem_zero F 1 _ _ ▸ .start) g⟩
    · rename_i y
      wp_vals
      rw [arm_one (by omega), decide_eq_true_eq] at y
      wp_run
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold outer
      wp_ends
      wp_prune
      wp_inline
      have k := kd.trans (kind_even z.1 z.2)
      obtain ⟨-, -, s2⟩ := half F (by rw [k]; nofun)
      have m := minus (s := Bi.shl.eval (field h f 1) 3#64) (by rw [shl3 (by omega)]; omega)
      rw [shl3 (by omega), ← e1] at m
      exact ⟨F, g, k, .start (by omega), rfl, rfl, rfl, m⟩

/-- The program behind each head. -/
noncomputable def bodies (off : Nat) : Prog :=
  cond (Nat.beq off 0x39b4) evenOuter (cond (Nat.beq off 0x39d4) evenInner
    (cond (Nat.beq off 0x3a3c) plainOuter (cond (Nat.beq off 0x3a68) plainInner
      (cond (Nat.beq off 0x3aac) oddOuter oddInner))))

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
        | [_, _, _, _, _], _ => exact evenOuter_wp X h K i o length f ret _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _], _ =>
          exact evenInner_wp X h K i o length f ret _ _ _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _], _ =>
          exact plainOuter_wp X h K i o length f ret _ _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _, _, _, _], _ =>
          exact plainInner_wp X h K i o length f ret _ _ _ _ _ _ _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _], _ => exact oddOuter_wp X h K i o length f ret _ _ _ _ _ regs inv
      · match vs, hv with
        | [_, _, _, _, _, _, _, _], _ =>
          exact oddInner_wp X h K i o length f ret _ _ _ _ _ _ _ _ regs inv

end CorrelateLine

end AsIf.AArch64.Lines
