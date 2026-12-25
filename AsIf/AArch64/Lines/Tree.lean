import AsIf.Machine.Lines.Square
import AsIf.AArch64.Lines.Image

/-!
The bytes of `as_if_mean_tree` in the AArch64 image keep the contract `Square.treed`: they add the
squares in 32 lanes, merge the lanes in pairs, and add the rest of the row one after the other.
-/

namespace AsIf.AArch64.Lines.Tree

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Square

set_option maxRecDepth 100000

abbrev args : List (Nat × Tag) := [(0, .word), (1, .word)]

def self : HCallee :=
  treed (A64.call ImageLoop.as_if_mean_tree.offset args [(32, .d, 64)] 0xb0)

/-- The middle of the next stripe in `x8`, `x9` floats to do, and the lanes in registers and on the
stack. -/
def stripe : Head where
  vars :=
    [(8, .word, 64), (9, .word, 32), (68, .d, 64), (70, .d, 64), (72, .d, 64), (74, .d, 64),
    (76, .d, 64), (78, .d, 64), (80, .d, 64), (82, .d, 64), (84, .d, 64), (86, .d, 64),
    (88, .d, 64), (90, .d, 64), (92, .d, 64), (94, .d, 64), (48, .d, 64), (50, .d, 64),
    (52, .d, 64), (54, .d, 64), (60, .d, 64), (56, .d, 64), (58, .d, 64), (62, .d, 64)]
  slots :=
    [(2^64-72, .d, 64), (2^64-80, .d, 64), (2^64-88, .d, 64), (2^64-96, .d, 64), (2^64-104, .d, 64),
    (2^64-112, .d, 64), (2^64-120, .d, 64), (2^64-128, .d, 64), (2^64-136, .d, 64),
    (2^64-144, .d, 64)]
  regs := [(0, .node 0), (1, .node 1), (30, .node 30), (31, .plus 31 (2^64-176))] ++
    [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map fun r => (r, .node r)
  saved := [(2^64-64, .node 62), (2^64-56, .node 60), (2^64-48, .node 58), (2^64-40, .node 56),
    (2^64-32, .node 54), (2^64-24, .node 52), (2^64-16, .node 50), (2^64-8, .node 48)]

/-- The next float at `x8`, `x9` floats to do, and the sum in `d0`. -/
def rest : Head where
  vars := [(8, .word, 64), (9, .word, 64), (32, .d, 64)]
  regs := [(30, .node 30), (31, .plus 31 (2^64-176))] ++
    [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map fun r => (r, .node r)
  saved := stripe.saved

def heads : Heads := [(0x2fd0, stripe), (0x3354, rest)]

/-- Where the code puts squares on the stack that can be any NaN: `s0` and `s6`, and `s0`. -/
def nans : List (Nat × Nat) := [(0x30f8, 32), (0x30f8, 44), (0x3120, 32)]
abbrev cfg : Cfg := Lines.cfg self.call heads nans

machine_literal first := cfg.prog self.call.args 400
machine_literal stripeB := run cfg 400 0x2fd0 (stripe.state cfg)
machine_literal restB := run cfg 400 0x3354 (rest.state cfg)

example :
  (first.all (Exit.goes cfg heads self.call) && stripeB.all (Exit.goes cfg heads self.call)
  && restB.all (Exit.goes cfg heads self.call)) = true := by decide +kernel

/-- The lanes in the order of `stripe`. -/
def list (v : Nat → W64) : List W64 :=
  [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17,
    v 19, v 20, v 21, v 22, v 18, v 23, v 24, v 25, v 26, v 27, v 28, v 29, v 30, v 31]

/-- `k` stripes are done, or all of them and `n - c` floats. -/
def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [x, n] => K = h ∧ match off with
    | 0x2fd0 => ∃ a c k, vs = a::c::list (lanes h x.toNat k) ∧ a.toNat = x.toNat + 64 + 128*k ∧
        c.toNat + 32*k = (count n).toNat ∧ 32 ≤ c.toNat
    | _ => ∃ a c z i, vs = [a, c, z] ∧ i < (count n).toNat % 32 ∧ a.toNat = x.toNat +
      4*(32*((count n).toNat/32) + i) ∧ c.toNat + i = (count n).toNat % 32 ∧
        z = sum h x.toNat (merge (lanes h x.toNat ((count n).toNat/32))) (32*((count n).toNat/32)) i
  | _ => False

def left (_ : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  match off with
  | 0x2fd0 => (vs.getD 1 0).toNat
  | _ => (vs.getD 1 0).toNat

/-- The next load, of the place `j` of the stripe. -/
local macro "wp_load " p:ident k:ident ha:ident j:num : tactic => `(tactic| (
  refine load4 $p (32*$k + $j) (by wp_defs; first | exact at_ $ha (by omega) |
    exact Eq.trans $ha (by omega)) (by omega) fun _ e => ?_
  subst e
  wp_go))

/-- A square that can be any NaN on the stack. -/
local macro "wp_single " s:ident : tactic => `(tactic| (
  refine any_single fun _ $s => ?_
  wp_defs at $s:ident
  wp_go))

theorem first_wp (X : HCtx) (h : Heap) (x n ret : W64) (regs : Defs) (p : self.pre [x, n] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (self.post [x, n] h) (Inv [x, n] h)) h
      (Defs.start regs ret args [x, n]) := by
  have cn := count_lt n
  have rx := Heap.Array.room p
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    replace z : (count n).toNat < 32 := Limb.arm_lt.1 z
    wp_go
    wp_branch
    · rename_i g
      wp_vals
      replace g : (count n).toNat ≤ 0 := above_zero.1 g
      have g : count n = 0#64 := BitVec.eq_of_toNat_eq (Nat.le_zero.1 g)
      wp_go
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨.inl rfl, BitVec.isLt _⟩, trivial⟩,
        by rw [g, tree_short (by decide)]; rfl, rfl⟩
    · rename_i g
      wp_vals
      replace g : ¬ (count n).toNat ≤ 0 := fun q =>
        absurd (g.symm.trans (above_zero.2 q)) (by decide)
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold rest
      wp_ends
      wp_prune
      wp_inline
      refine ⟨rfl, _, _, _, 0, rfl, by omega, ?_, ?_, ?_⟩
      · show x.toNat = x.toNat + 4*(32*((count n).toNat/32) + 0)
        omega
      · show (count n).toNat + 0 = (count n).toNat % 32
        omega
      · rw [Nat.div_eq_of_lt z, merge_zero]; rfl
  · rename_i z
    wp_vals
    replace z : 32 ≤ (count n).toNat := Limb.arm_le.1 z
    wp_go
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold stripe
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, _, _, 0, rfl, at_ rfl (by omega), rfl, z⟩

/-- One stripe later, with the pointer `b` and the count `d`. -/
theorem again {K : Heap} {x n a b c d : W64} {k : Nat} (hb : b.toNat = x.toNat + 64 + 128*(k+1))
    (hc : c.toNat + 32*k = (count n).toNat) (lt : 32 ≤ c.toNat) (hd : d.toNat = c.toNat - 32)
    (g : ¬ c.toNat - 32 ≤ 31) :
    Inv [x, n] K 0x2fd0 (b::d::list (lanes K x.toNat (k+1))) K ∧
      left [x, n] K 0x2fd0 (b::d::list (lanes K x.toNat (k+1))) K <
        left [x, n] K 0x2fd0 (a::c::list (lanes K x.toNat k)) K :=
  ⟨⟨rfl, _, _, k+1, rfl, hb, by omega, by omega⟩, show d.toNat < c.toNat by omega⟩

set_option maxHeartbeats 1600000 in
theorem stripe_wp (X : HCtx) (K : Heap) (x n ret a c : W64) (regs : Defs) (k : Nat)
    (p : self.pre [x, n] K) (ha : a.toNat = x.toNat + 64 + 128*k)
    (hc : c.toNat + 32*k = (count n).toNat) (lt : 32 ≤ c.toNat) :
    stripeB.wpH X (MeetsH cfg heads X.base self.call (self.post [x, n] K) fun off us K' =>
      Inv [x, n] K off us K' ∧ left [x, n] K off us K' <
        left [x, n] K 0x2fd0 (a::c::list (lanes K x.toNat k)) K) K
      ((Defs.start regs ret args [x, n]).loop 128 (a::c::list (lanes K x.toNat k))) := by
  have cn := count_lt n
  have rx := Heap.Array.room p
  replace p : K.Array 4 x.toNat (count n).toNat false := p
  unfold list stripeB args
  wp_go
  wp_load p k ha 0
  wp_load p k ha 1
  wp_load p k ha 2
  wp_load p k ha 3
  wp_load p k ha 4
  wp_load p k ha 5
  wp_load p k ha 6
  wp_load p k ha 7
  wp_cut
  wp_load p k ha 8
  wp_load p k ha 9
  wp_load p k ha 10
  wp_load p k ha 11
  wp_load p k ha 12
  wp_load p k ha 13
  wp_load p k ha 14
  wp_load p k ha 15
  wp_cut
  wp_load p k ha 16
  wp_load p k ha 17
  wp_load p k ha 18
  wp_load p k ha 19
  wp_load p k ha 20
  wp_load p k ha 21
  wp_load p k ha 22
  wp_load p k ha 23
  wp_single s0
  wp_single s6
  wp_cut
  wp_load p k ha 28
  wp_load p k ha 29
  wp_single s1
  wp_load p k ha 30
  wp_load p k ha 31
  wp_load p k ha 24
  wp_load p k ha 25
  wp_load p k ha 26
  wp_load p k ha 27
  wp_cut
  wp_vals
  wp_branch
  · rename_i g
    wp_vals
    rw [arm_above, decide_eq_false_iff_not, low_add (m := c.toNat - 32) (by omega),
      show (31#64 : W64).toNat = 31 from rfl] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold stripe
    wp_ends
    wp_prune
    wp_inline
    simp only [s0, s6, s1, lanes_succ]
    exact again (at_ ha (by omega)) hc lt (low_add (by omega)) g
  · rename_i g
    wp_vals
    rw [arm_above, decide_eq_true_eq, low_add (m := c.toNat - 32) (by omega),
      show (31#64 : W64).toNat = 31 from rfl] at g
    have kk : (count n).toNat / 32 = k+1 := by omega
    have an := and_stripes cn (m := 0xffffffe0) (by decide) (by decide)
    wp_go
    wp_branch
    · rename_i z
      wp_vals
      replace z := Limb.arm_lt.1 z
      replace z : 32*((count n).toNat/32) < (count n).toNat :=
        Nat.lt_of_le_of_lt (Nat.le_of_eq an.symm) z
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold rest
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨rfl, _, _, _, 0, rfl, by omega, ?_, ?_, ?_⟩, ?_⟩
      · have e := indexed4 (a := x) (i := Bi.and.eval (count n) 0xffffffe0#64) rfl
          (by rw [an]; omega)
        rw [an] at e
        exact e
      · exact sub_and an
      · simp only [s0, s6, s1, lanes_succ]
        rw [kk]
        show _ = merge (lanes K x.toNat (k+1))
        generalize lanes K x.toNat (k+1) = v
        wp_merge
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (sub_and an))
          (show (count n).toNat % 32 < c.toNat by omega)
    · rename_i z
      wp_vals
      replace z := Limb.arm_le.1 z
      replace z : (count n).toNat ≤ 32*((count n).toNat/32) := Nat.le_trans z (Nat.le_of_eq an)
      wp_go
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[merge (lanes K x.toNat (k+1))], rfl,
        ⟨⟨.inl ?_, BitVec.isLt _⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        simp only [s0, s6, s1, lanes_succ]
        generalize lanes K x.toNat (k+1) = v
        wp_merge <;> rfl
      · unfold tree
        rw [kk, show (count n).toNat % 32 = 0 by omega]; rfl

theorem rest_wp (X : HCtx) (h K : Heap) (x n ret a c z : W64) (regs : Defs)
    (p : self.pre [x, n] h) (inv : Inv [x, n] h 0x3354 [a, c, z] K) :
    restB.wpH X (MeetsH cfg heads X.base self.call (self.post [x, n] h) fun off us K' =>
      Inv [x, n] h off us K' ∧ left [x, n] h off us K' < left [x, n] h 0x3354 [a, c, z] K) K
      ((Defs.start regs ret args [x, n]).loop 128 [a, c, z]) := by
  obtain ⟨rfl, _, _, _, i, e, lt, ha, hc, rfl⟩ := inv
  injection e with e1 e
  injection e with e2 e
  injection e with e3 e
  subst e1 e2 e3
  have cn := count_lt n
  have rx := Heap.Array.room p
  replace p : K.Array 4 x.toNat (count n).toNat false := p
  unfold restB
  wp_go
  refine load4 p (32*((count n).toNat/32) + i) (by wp_vals; exact ha) (by omega) fun _ e => ?_
  subst e
  wp_go
  wp_branch
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_false_iff_not] at g
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold rest
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    have dn := down (c := c) (by omega)
    have ha' := up4 ha (by omega)
    refine ⟨⟨rfl, _, _, _, i+1, rfl, by omega, ha', by omega, ?_⟩,
      by show (c - 1#64).toNat < c.toNat; omega⟩
    rw [sum, term]
  · rename_i g
    wp_vals
    rw [arm_done, decide_eq_true_eq] at g
    have e1 : (count n).toNat % 32 = i+1 := by omega
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[sum K x.toNat (merge (lanes K x.toNat ((count n).toNat/32)))
      (32*((count n).toNat/32)) (i+1)], rfl, ⟨⟨.inl ?_, BitVec.isLt _⟩, trivial⟩,
      by rw [tree, e1], rfl⟩
    rw [sum, term]
    rfl

/-- The program from each head on. -/
noncomputable def bodies (off : Nat) : Prog := cond (Nat.beq off 0x2fd0) stripeB restB

set_option maxHeartbeats 1600000 in
/-- **The machine code of `as_if_mean_tree` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := nans) (q := bodies) Inv left first.eq (by decide +kernel)
    ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨stripeB.eq, by decide +kernel⟩
    · exact ⟨restB.eq, by decide +kernel⟩
  · intro X K as regs ret hl p
    match as, hl with
    | [x, n], _ => exact first_wp X K x n ret regs p
  · intro X h K as regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match as, hl with
    | [x, n], _ =>
      rcases hd with rfl | rfl
      · obtain ⟨rfl, a, c, k, rfl, ha, hc, lt⟩ := inv
        exact stripe_wp X K x n ret a c regs k p ha hc lt
      · match vs, hv with
        | [a, c, z], _ => exact rest_wp X h K x n ret a c z regs p inv

end AsIf.AArch64.Lines.Tree
