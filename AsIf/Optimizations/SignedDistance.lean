import AsIf.Float.GridRise
import AsIf.Optimizations.Add
import AsIf.Optimizations.OrderDistance

/-!
Two signed summations and a possibly different summation of absolute
values. All three operate on finite interchange words in the same
format, with gradual underflow and nearest-even rounding at every
addition. The guard checks overflow using only the magnitude sum.
All absolute errors are measured in units of the least subnormal.
-/

namespace AsIf.Optimizations.SignedDistance
open Format Grid IEEE754 EFT
open Fused (negative)

variable {f : Format} {a b s t u v : Nat} {xs ys : List Nat}

def magnitude (f : Format) (x : Nat) := x % f.sign

def valid (f : Format) (x : Nat) := x < 2 * f.sign ∧ magnitude f x < f.inf

private theorem signed_magnitude (f : Format) (x : Nat) :
    (signedVal f x).natAbs = value f.n (magnitude f x) := by
  unfold signedVal magnitude
  split <;> simp

private theorem signed_add (ha : valid f a) (hb : valid f b) :
    let z := signedVal f a + signedVal f b
    ∃ neg, fadd f .rn 0 a b = f.pack (negative z neg) (round f 1 z.natAbs) := by
  rw [fadd, read_finite_eq ha.1 ha.2, read_finite_eq hb.1 hb.2]
  refine ⟨negative (signedVal f a) (decide (f.sign ≤ a)) &&
    negative (signedVal f b) (decide (f.sign ≤ b)), ?_⟩
  exact AsIf.Sum.write_scaled f 0 _ _

/-- This also describes the exact case of folding zero padding,
regardless of the input zero sign. -/
private theorem local_error (ha : valid f a) (hb : valid f b) :
    let z := signedVal f a + signedVal f b
    let y := fadd f .rn 0 a b
    y < 2 * f.sign ∧ magnitude f y = round f 1 z.natAbs ∧
      (signedVal f y - z).natAbs = Grid.distance (value f.n (magnitude f y)) z.natAbs := by
  let z := signedVal f a + signedVal f b
  let r := round f 1 z.natAbs
  have h : r < f.sign := Nat.lt_of_le_of_lt (round_correct f (by decide) _).1 f.room
  obtain ⟨neg, hword⟩ := signed_add ha hb
  dsimp only
  rw [hword, signedVal_pack f _ h, magnitude, (Format.packed _ h).1]
  refine ⟨?_, rfl, ?_⟩
  · change f.pack _ r < _
    unfold Format.pack
    split <;> omega
  · change ((if negative z neg then -↑(value f.n r) else ↑(value f.n r)) - z).natAbs =
      Grid.distance (value f.n r) z.natAbs
    unfold negative Grid.distance
    split <;> rename_i hn <;> simp at hn <;> omega

/-- Reduction trees may have any shape, arbitrary zero padding and
either sign of input zero. The second result is a proof witness from
the same tree of magnitudes. The program need not compute it. -/
inductive Tree (f : Format) : List Nat → Nat → Nat → Prop
  | empty : Tree f [] 0 0
  | leaf {x} (h : valid f x) : Tree f [x] x (magnitude f x)
  | join {l r a b u v} (left : Tree f l a u) (right : Tree f r b v) :
      Tree f (l ++ r) (fadd f .rn 0 a b) (fadd f .rn 0 u v)

theorem Tree.unsigned (h : Tree f xs a u) :
    OrderDistance.Sum f (xs.map (magnitude f)) u := by
  induction h with
  | empty => exact .empty
  | leaf hx => exact .leaf (Nat.le_of_lt hx.2)
  | join _ _ l r =>
    rw [List.map_append]
    exact .join l r

theorem serial (h : ∀ x ∈ xs, valid f x) :
    Tree f xs (xs.foldl (fadd f .rn 0) 0)
      ((xs.map (magnitude f)).foldl (fadd f .rn 0) 0) := by
  suffices ∀ l a u, Tree f l a u →
      Tree f (l ++ xs) (xs.foldl (fadd f .rn 0) a)
        ((xs.map (magnitude f)).foldl (fadd f .rn 0) u) from
    this [] 0 0 .empty
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro l a u prev
    have tail := ih (fun z hz => h z (by simp [hz])) (l ++ [x]) _ _
      (.join prev (.leaf (h x (by simp))))
    simpa using tail

def total (f : Format) (l : List Nat) : Int := (l.map (signedVal f)).sum

private theorem zero_tree (tree : Tree f [] a u) : a = 0 ∧ u = 0 := by
  generalize he : ([] : List Nat) = l at tree
  induction tree with
  | empty => simp
  | leaf => simp at he
  | @join l r a b u v _ _ left right =>
    obtain ⟨hl, hr⟩ := List.append_eq_nil_iff.mp he.symm
    obtain ⟨rfl, rfl⟩ := left hl.symm
    obtain ⟨rfl, rfl⟩ := right hr.symm
    have hz := OrderDistance.add_eq (Nat.zero_le f.inf) (Nat.zero_le f.inf)
    have he := round_exact f (by decide : 0 < 1) (Nat.zero_le f.inf)
    simp [hz, value] at he ⊢
    exact he

private theorem round_abs (h : valid f a) :
    round f 1 (signedVal f a).natAbs = magnitude f a := by
  simpa [signed_magnitude] using round_exact f (by decide : 0 < 1) (Nat.le_of_lt h.2)

private theorem zero_val (f : Format) : signedVal f 0 = 0 := by
  have := f.pos
  have := f.room
  simp [signedVal, value, show ¬ f.sign ≤ 0 by omega]

private theorem exact_pad (ha : valid f a) (hb : valid f b) (hz : a = 0 ∨ b = 0) :
    signedVal f (fadd f .rn 0 a b) = signedVal f a + signedVal f b := by
  have ⟨_, hm, h⟩ := local_error ha hb
  rw [hm] at h
  rcases hz with rfl | rfl
  · rw [zero_val, Int.zero_add, round_abs hb, signed_magnitude, Grid.distance] at h
    rw [zero_val]
    omega
  · rw [zero_val, Int.add_zero, round_abs ha, signed_magnitude, Grid.distance] at h
    rw [zero_val]
    omega

private theorem total_bound (f : Format) (xs : List Nat) :
    (total f xs).natAbs ≤ ((xs.map (magnitude f)).map (value f.n)).sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [show total f (x :: xs) = signedVal f x + total f xs by simp [total],
      List.map_cons, List.map_cons, List.sum_cons, ← signed_magnitude]
    omega

/-- A bound on every sublist in terms of *one* observed sum of
magnitudes, with no common ordering requirement. -/
private def Budget (f : Format) (xs : List Nat) (w : Nat) : Prop :=
  ∀ ys, ys.Sublist xs →
    2 * (total f ys).natAbs ≤ 2 * value f.n w + (ys.length - 1) * spacing f.n w

private theorem budget {zs : List Nat} {w : Nat}
    (B : OrderDistance.Sum f zs w) (hw : w < f.inf)
    (p : (xs.map (magnitude f)).Perm zs) : Budget f xs w := by
  intro ys sub
  obtain ⟨t, perm, inB⟩ := List.exists_perm_sublist (sub.map (magnitude f))
    p
  have h := B.submass hw inB
  rw [(perm.map (value f.n)).sum_nat, perm.length_eq, List.length_map] at h
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (total_bound f ys)) h

private theorem Budget.drop {w : Nat} (bound : Budget f xs w) (sub : ys.Sublist xs) :
    Budget f ys w := fun l q => bound l (q.trans sub)

private theorem pad_valid (ha : valid f a) (hb : valid f b) (hz : a = 0 ∨ b = 0) :
    valid f (fadd f .rn 0 a b) := by
  obtain ⟨hw, hm, _⟩ := local_error ha hb
  refine ⟨hw, ?_⟩
  rw [hm]
  rcases hz with rfl | rfl
  · rw [zero_val, Int.zero_add, round_abs hb]
    exact hb.2
  · rw [zero_val, Int.add_zero, round_abs ha]
    exact ha.2

/-- At a join with d nontrivial additions, the two children have
used at most the first d−1 steps together. Their signed sum before
rounding is therefore at most the value at the end of the dth step
in absolute value. Charge just that last gap for the new rounding. -/
private theorem stepped {w : Nat} (tree : Tree f xs a u)
    (bound : Budget f xs w) (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ 2 * (signedVal f a - total f xs).natAbs ≤ rise f.n w (xs.length - 1) := by
  induction tree with
  | empty =>
    have := f.room
    simp [valid, magnitude, total, zero_val]
    omega
  | leaf h => simp [h, total]
  | @join l r a b u v left right L R =>
    rw [List.length_append] at safe
    obtain ⟨ha, ea⟩ := L (bound.drop (List.sublist_append_left ..)) (by omega)
    obtain ⟨hb, eb⟩ := R (bound.drop (List.sublist_append_right ..)) (by omega)
    by_cases el : l = []
    · subst l
      have hx := (zero_tree left).1
      refine ⟨pad_valid ha hb (.inl hx), ?_⟩
      rw [exact_pad ha hb (.inl hx), hx, zero_val, Int.zero_add, List.nil_append]
      exact eb
    by_cases er : r = []
    · subst r
      have hx := (zero_tree right).1
      refine ⟨pad_valid ha hb (.inr hx), ?_⟩
      rw [exact_pad ha hb (.inr hx), hx, zero_val, Int.add_zero, List.append_nil]
      exact ea
    let d := (l.length-1)+(r.length-1)
    have len : l.length + r.length - 1 = d + 1 := by
      have := List.length_pos_iff.mpr el
      have := List.length_pos_iff.mpr er
      unfold d
      omega
    have inner : 2 * ((signedVal f a + signedVal f b) - total f (l ++ r)).natAbs ≤
        rise f.n w d := by
      have h := rise_join f.nt w (l.length-1) (r.length-1)
      rw [show total f (l ++ r) = total f l + total f r by simp [total, List.sum_append]]
      unfold d
      omega
    have near : (signedVal f a + signedVal f b).natAbs ≤ value f.n (w+d+1) := by
      have h := bound (l ++ r) (List.Sublist.refl _)
      rw [List.length_append, len] at h
      have step := (rise_bounds f.nt w (d+1)).1
      rw [rise, ← Nat.add_assoc] at step
      have mono := monotone f.nt (Nat.le_add_right w d)
      have next := monotone f.nt (show w+d ≤ w+d+1 by omega)
      unfold rise at inner
      omega
    rw [len, ← Nat.add_assoc] at safe
    obtain ⟨endpt, loc⟩ := Grid.local_error f near safe
    obtain ⟨hw, hm, he⟩ := local_error ha hb
    rw [hm] at he
    rw [← he] at loc
    refine ⟨⟨hw, ?_⟩, ?_⟩
    · rw [hm]
      exact Nat.lt_of_le_of_lt endpt safe
    · rw [List.length_append, len, rise_succ f.nt]
      omega

private theorem total_perm (hp : xs.Perm ys) : total f xs = total f ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢; exact ih
  | swap => simp [total]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

variable {zs : List Nat} {w : Nat}

/-- Twice the absolute forward error of any signed tree is at most
the value difference across d successive grid steps starting from
any rounded sum of the magnitudes. The only size restriction here
is the overflow check. -/
theorem enclosure (A : Tree f xs a u) (C : OrderDistance.Sum f zs w)
    (p : (xs.map (magnitude f)).Perm zs) (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ 2 * (signedVal f a - total f xs).natAbs ≤ rise f.n w (xs.length - 1) :=
  stepped A (budget C (by omega) p) safe

/-- The signed tree and the magnitude reduction may have different
orders. For p-bit precision, f.n = 2^(p-1), so this gives (length−1)
times unit roundoff times the *computed* 1-norm. -/
theorem forward (A : Tree f xs a u) (C : OrderDistance.Sum f zs w)
    (p : (xs.map (magnitude f)).Perm zs)
    (normal : f.n ≤ w) (limit : xs.length-1 ≤ f.n)
    (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ 2 * f.n * (signedVal f a - total f xs).natAbs ≤
      (xs.length-1) * value f.n w := by
  obtain ⟨ha, ea⟩ := enclosure A C p safe
  rw [Nat.mul_comm 2 f.n, Nat.mul_assoc]
  exact ⟨ha, Nat.le_trans (Nat.mul_le_mul_left _ ea) (rise_relative f.nt normal limit)⟩

private theorem pair (A : Tree f xs a u) (B : Tree f ys b v) (p : xs.Perm ys)
    (L : Budget f xs w) (R : Budget f ys w) (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧ (signedVal f a - signedVal f b).natAbs ≤
      rise f.n w (xs.length - 1) := by
  obtain ⟨ha, ea⟩ := stepped A L safe
  have e := stepped B R (by rwa [← p.length_eq])
  rw [← p.length_eq, ← total_perm p] at e
  exact ⟨ha, e.1, by have := e.2; omega⟩

/-- Exact sum of absolute values in least-subnormal units. -/
def mass (f : Format) (l : List Nat) :=
  ((l.map (magnitude f)).map (value f.n)).sum

private theorem mass_budget (bound : mass f xs ≤ value f.n w) : Budget f xs w := by
  intro l sub
  have le : mass f l ≤ mass f xs := by
    clear bound
    induction sub with
    | slnil => exact Nat.le_refl _
    | cons => simp [mass] at *; omega
    | cons_cons => simp [mass] at *; omega
  have h := Nat.le_trans (total_bound f l) (Nat.le_trans le bound)
  omega

theorem upper_rise (A : Tree f xs a u) (B : Tree f ys b v) (p : xs.Perm ys)
    (bound : mass f xs ≤ value f.n w) (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧ (signedVal f a - signedVal f b).natAbs ≤
      rise f.n w (xs.length - 1) := by
  have eq : mass f xs = mass f ys := ((p.map _).map _).sum_nat
  exact pair A B p (mass_budget bound) (mass_budget (eq ▸ bound)) safe

/-- Allow a representable upper bound for the exact 1-norm, even if
obtained from a different algorithm or precision. -/
theorem upper (A : Tree f xs a u) (B : Tree f ys b v) (p : xs.Perm ys)
    (bound : mass f xs ≤ value f.n w) (normal : f.n ≤ w) (limit : xs.length - 1 ≤ f.n)
    (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧
      f.n * (signedVal f a - signedVal f b).natAbs ≤ (xs.length - 1) * value f.n w := by
  obtain ⟨ha, hb, he⟩ := upper_rise A B p bound safe
  exact ⟨ha, hb, Nat.le_trans (Nat.mul_le_mul_left _ he) (rise_relative f.nt normal limit)⟩

/-- Any two signed summations, certified by a third, independent
summation of the magnitudes. -/
theorem distance (A : Tree f xs a u) (B : Tree f ys b v)
    (C : OrderDistance.Sum f zs w) (p : xs.Perm ys) (q : (xs.map (magnitude f)).Perm zs)
    (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧ (signedVal f a - signedVal f b).natAbs ≤
      rise f.n w (xs.length - 1) := by
  exact pair A B p (budget C (by omega) q)
    (budget C (by omega) ((p.symm.map _).trans q)) safe

theorem relative (A : Tree f xs a u) (B : Tree f ys b v)
    (C : OrderDistance.Sum f zs w) (p : xs.Perm ys) (q : (xs.map (magnitude f)).Perm zs)
    (normal : f.n ≤ w) (limit : xs.length - 1 ≤ f.n)
    (safe : w + (xs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧
      f.n * (signedVal f a - signedVal f b).natAbs ≤ (xs.length - 1) * value f.n w := by
  obtain ⟨ha, hb, he⟩ := distance A B C p q safe
  exact ⟨ha, hb, Nat.le_trans (Nat.mul_le_mul_left _ he) (rise_relative f.nt normal limit)⟩

/-!
Why the error bound uses the spacing after a word increment. This
two-bit precision format has five exponent bits and bias 15. The
serial tree starts at 1 and absorbs 504 copies of 1/4. Regrouping
the same list produces 256. The difference exceeds 504 times the
spacing at the *smaller* root. No cancellations or infinities occur.
-/

namespace Witness
open IEEE754 Grid OrderDistance

def tiny : Format := ⟨2, 15, 62, 64, by decide, by decide, by decide, by decide⟩

private def Q (m k : Nat) := OrderDistance.Sum tiny (List.replicate m 26) k

/-- Exact 1.5 times a power of two, then a midpoint rounding up. -/
private theorem step {i j k a b c d : Nat} (x : Q i a) (y : Q j b) (z : Q k c)
    (hr : fadd tiny .rn 0 (fadd tiny .rn 0 a b) c = d) : Q (i+j+k) d := by
  rw [Q, ← List.replicate_append_replicate, ← List.replicate_append_replicate, ← hr]
  exact .join (.join x y) z

private theorem padded (n : Nat) :
    OrderDistance.Sum tiny (30 :: List.replicate n 26) 30 := by
  induction n with
  | zero => exact .leaf (by decide)
  | succ n ih =>
    have he : fadd tiny .rn 0 30 26 = 30 := by decide +kernel
    have h := OrderDistance.Sum.join ih (.leaf (x := 26) (by decide))
    rw [he] at h
    simpa only [← List.replicate_append_replicate, List.replicate_one, List.cons_append] using h

private theorem huge : Q 504 46 := by
  have t0 : Q 1 26 := .leaf (by decide)
  have t1 : Q 2 28 := by
    rw [show 28 = fadd tiny .rn 0 26 26 by decide +kernel]
    exact OrderDistance.Sum.join t0 t0
  have t2 : Q 4 30 := by
    rw [show 30 = fadd tiny .rn 0 28 28 by decide +kernel]
    exact OrderDistance.Sum.join t1 t1
  have t3 := step (d := 32) t2 t1 t0 (by decide +kernel)
  have t4 := step (d := 34) t3 t2 t1 (by decide +kernel)
  have t5 := step (d := 36) t4 t3 t2 (by decide +kernel)
  have t6 := step (d := 38) t5 t4 t3 (by decide +kernel)
  have t7 := step (d := 40) t6 t5 t4 (by decide +kernel)
  have t8 := step (d := 42) t7 t6 t5 (by decide +kernel)
  have t9 := step (d := 44) t8 t7 t6 (by decide +kernel)
  exact step (d := 46) t9 t8 t7 (by decide +kernel)

theorem absorbed :
    let xs := 30 :: List.replicate 504 26
    OrderDistance.Sum tiny xs 30 ∧ OrderDistance.Sum tiny xs 46 ∧
    30 < tiny.inf ∧ 46 < tiny.inf ∧
    (xs.length - 1) * spacing tiny.n 30 < value tiny.n 46 - value tiny.n 30 := by
  refine ⟨padded 504, ?_, by decide, by decide, ?_⟩
  · rw [show 46 = fadd tiny .rn 0 30 46 by decide +kernel]
    exact .join (.leaf (x := 30) (by decide)) huge
  · rw [List.length_cons, List.length_replicate]
    decide

/-- Rump (Computable backward error bounds, Lemma 2) gives this
tie family. In binary64 it attains the coefficient in
`forward` for every permitted length. Folding from one swallows
each 2⁻⁵³. This witnesses sharpness for one forward error. The optimal
two-tree coefficient is a separate question. -/
theorem equality (d : Nat) (limit : d ≤ binary64.n) :
    let one := 0x3ff0000000000000
    let xs := one :: List.replicate d 0x3ca0000000000000
    Tree binary64 xs one one ∧ binary64.n ≤ one ∧
    one + (xs.length - 1) < binary64.inf ∧ xs.length - 1 ≤ binary64.n ∧
    2 * binary64.n * (signedVal binary64 one - total binary64 xs).natAbs =
      (xs.length - 1) * value binary64.n one := by
  let f := binary64
  let c := 0x3ff0000000000000
  let h := 0x3ca0000000000000
  have add : fadd f .rn 0 c h = c := by decide +kernel
  have append (j : Nat) :
      c :: List.replicate (j+1) h = (c :: List.replicate j h) ++ [h] := by
    simp only [← List.replicate_append_replicate, List.replicate_one, List.cons_append]
  have both (j : Nat) :
      Tree f (c :: List.replicate j h) c c ∧
      total f (c :: List.replicate j h) = signedVal f c + ↑j * signedVal f h := by
    induction j with
    | zero =>
      have t := Tree.leaf (show valid f c by unfold valid; decide +kernel)
      rw [show magnitude f c = c by decide +kernel] at t
      exact ⟨t, by simp [total]⟩
    | succ j ih =>
      rw [append j]
      have t := ih.1.join (Tree.leaf (show valid f h by unfold valid; decide +kernel))
      rw [show magnitude f h = h by decide +kernel, add] at t
      refine ⟨t, ?_⟩
      rw [show total f ((c :: List.replicate j h) ++ [h]) =
          total f (c :: List.replicate j h) + signedVal f h by simp [total, List.sum_append, Int.add_assoc],
        ih.2, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  dsimp only
  refine ⟨(both d).1, by decide, ?_, ?_, ?_⟩
  · rw [List.length_cons, List.length_replicate, Nat.add_sub_cancel]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left limit _)
      (by decide)
  · simpa using limit
  · rw [(both d).2, List.length_cons, List.length_replicate, Nat.add_sub_cancel,
      (show ∀ a b : Int, a - (a + b) = -b by intros; omega), Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.mul_left_comm]
    exact congrArg (d * ·) (show 2 * binary64.n * (signedVal f h).natAbs =
      value binary64.n c by decide +kernel)

set_option exponentiation.threshold 4096 in
/-- Rump, Computable backward error bounds, Lemma 1. With u=2⁻⁵³
the inputs are 1−4u, four copies of u(1+8u)/2, and u(1+8u).
Summing in reverse gives a norm just below one. Five copies
of the gap there are too small for twice the forward error.
The interval crossing one gives a valid upper bound. -/
theorem crossing :
    let f := binary64
    let x := 0x3c90000000000004
    let xs := [0x3feffffffffffffc, x, x, x, x, 0x3ca0000000000004]
    let a := xs.foldl (fadd f .rn 0) 0
    let w := (xs.reverse.map (magnitude f)).foldl (fadd f .rn 0) 0
    let error := (signedVal f a - total f xs).natAbs
    a = 0x3ff0000000000001 ∧ w = 0x3fefffffffffffff ∧
    5 * spacing f.n w < 2 * error ∧ 2 * error ≤ rise f.n w 5 := by
  decide +kernel

end Witness

end AsIf.Optimizations.SignedDistance
