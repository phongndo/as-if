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

private theorem grows (ha : a ≤ f.inf) (hb : b ≤ f.inf) :
    max a b ≤ fadd f .rn 0 a b := by
  rw [OrderDistance.add_eq ha hb]
  have grow (i : Nat) (hi : i ≤ f.inf)
      (hz : value f.n i ≤ value f.n a + value f.n b) :
      i ≤ round f 1 (value f.n a + value f.n b) := by
    have h := round_mono f (by decide : 0 < 1) (by decide : 0 < 1)
      (a := 1 * value f.n i) (b := value f.n a + value f.n b) (by omega)
    rwa [round_exact f (by decide) hi] at h
  exact Nat.max_le.mpr ⟨grow a ha (by omega), grow b hb (by omega)⟩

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

theorem Tree.error (tree : Tree f xs a u) (hu : u < f.inf) :
    valid f a ∧ magnitude f a ≤ u ∧
    2 * (signedVal f a - total f xs).natAbs ≤ (xs.length - 1) * spacing f.n u := by
  induction tree with
  | empty =>
    have := f.room
    simp [valid, magnitude, total, zero_val]
    omega
  | leaf h =>
    simp [h, total]
  | @join l r a b u v left right L R =>
    have h := grows left.unsigned.bound right.unsigned.bound
    obtain ⟨hl, hr⟩ := Nat.max_le.mp h
    obtain ⟨ha, ma, ea⟩ := L (by omega)
    obtain ⟨hb, mb, eb⟩ := R (by omega)
    let z := signedVal f a + signedVal f b
    let y := fadd f .rn 0 u v
    obtain ⟨hw, hm, he⟩ := local_error ha hb
    have hz : z.natAbs ≤ value f.n u + value f.n v := by
      have x := monotone f.nt ma
      have y := monotone f.nt mb
      rw [← signed_magnitude] at x y
      unfold z
      omega
    have hm' : round f 1 z.natAbs ≤ y := by
      rw [show y = _ from OrderDistance.add_eq left.unsigned.bound right.unsigned.bound]
      exact round_mono f (by decide) (by decide) (by omega)
    have bound := Nat.le_trans (Nat.le_of_eq hm) hm'
    refine ⟨⟨hw, Nat.lt_of_le_of_lt bound hu⟩, bound, ?_⟩
    have el := Nat.le_trans ea
      (Nat.mul_le_mul_left _ (EFT.spacing_mono (n := f.n) hl))
    have er := Nat.le_trans eb
      (Nat.mul_le_mul_left _ (EFT.spacing_mono (n := f.n) hr))
    have hadd : total f (l ++ r) = total f l + total f r := by
      simp [total, List.sum_append]
    rw [hadd, List.length_append]
    by_cases le : l = []
    · subst l
      rw [exact_pad ha hb (.inl (zero_tree left).1)]
      simp only [List.length_nil, Nat.zero_add, Nat.zero_sub, Nat.zero_mul] at el ⊢
      omega
    by_cases re : r = []
    · subst r
      rw [exact_pad ha hb (.inr (zero_tree right).1)]
      simp only [List.length_nil, Nat.add_zero, Nat.zero_sub, Nat.zero_mul] at er ⊢
      omega
    have hrnd := round_error f (by decide : 0 < 1) z.natAbs
      (Nat.lt_of_le_of_lt hm' hu)
    simp only [Nat.one_mul] at hrnd
    rw [hm] at he
    have loc := Nat.le_trans hrnd (EFT.spacing_mono hm')
    rw [← he] at loc
    have len : l.length + r.length - 1 = (l.length - 1) + (r.length - 1) + 1 := by
      have := List.length_pos_iff.mpr le
      have := List.length_pos_iff.mpr re
      omega
    rw [len, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    unfold y at loc
    omega

private theorem total_perm (hp : xs.Perm ys) : total f xs = total f ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢; exact ih
  | swap => simp [total]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- A single reduction of the magnitudes bounds any signed tree,
provided the word margin stays below the overflow encoding. -/
theorem enclosure {zs : List Nat} {w : Nat} (A : Tree f xs a u)
    (B : OrderDistance.Sum f (zs.map (magnitude f)) w) (p : zs.Perm xs)
    (safe : w + (zs.length - 1) < f.inf) :
    valid f a ∧ 2 * (signedVal f a - total f zs).natAbs ≤
      (zs.length - 1) * spacing f.n (w + (zs.length - 1)) := by
  have h := (OrderDistance.distance B A.unsigned (p.map (magnitude f))).2
  rw [List.length_map] at h
  obtain ⟨ha, _, he⟩ := A.error (Nat.lt_of_le_of_lt h safe)
  rw [← p.length_eq, ← total_perm p] at he
  exact ⟨ha, Nat.le_trans he (Nat.mul_le_mul_left _ (EFT.spacing_mono h))⟩

/-- The checked magnitude tree may have a completely different
order from both signed trees. -/
theorem distance {zs : List Nat} {w : Nat} (A : Tree f xs a u) (B : Tree f ys b v)
    (C : OrderDistance.Sum f (zs.map (magnitude f)) w)
    (p : zs.Perm xs) (q : zs.Perm ys) (safe : w + (zs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧ (signedVal f a - signedVal f b).natAbs ≤
      (zs.length - 1) * spacing f.n (w + (zs.length - 1)) := by
  obtain ⟨ha, ea⟩ := enclosure A C p safe
  obtain ⟨hb, eb⟩ := enclosure B C q safe
  exact ⟨ha, hb, by omega⟩

/-- Save half a spacing when the checked tree matches the speculative
one and its interval crosses a spacing boundary. -/
theorem paired (A : Tree f xs a u) (B : Tree f ys b v)
    (p : xs.Perm ys) (safe : u + (xs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧ 2 * (signedVal f a - signedVal f b).natAbs ≤
      (xs.length - 1) * (spacing f.n u + spacing f.n (u + (xs.length - 1))) := by
  obtain ⟨ha, _, ea⟩ := A.error (by omega)
  obtain ⟨hb, eb⟩ := enclosure B A.unsigned p safe
  rw [Nat.mul_add]
  exact ⟨ha, hb, by omega⟩

variable {m d : Nat}

/-- After at most half a binade of steps, the *average* of the
two endpoint spacings is at most one relative spacing of the lower
endpoint. In the crossing case a factor 3/2 is absorbed by how high
within the first binade the lower endpoint must already be. -/
theorem spacing_pair (hm : 0 < m) (hu : m ≤ u) (hd : 2*d ≤ m) :
    m * (spacing m u + spacing m (u+d)) ≤ 2 * value m u := by
  have base := Nat.div_add_mod u m
  have below := Nat.mod_lt u hm
  have hp : 0 < u / m := (Nat.div_pos hu hm)
  have low : u+d = m * (u/m) + (u%m + d) := by omega
  have grid : value m u = (m + u % m) * spacing m u := by
    simp [value, Nat.ne_of_gt hp]
  rw [grid, ← Nat.mul_assoc]
  by_cases h : u % m + d < m
  · have eq : spacing m (u+d) = spacing m u := by
      rw [spacing, low, Nat.mul_add_div hm, Nat.div_eq_of_lt h, Nat.add_zero, spacing]
    rw [eq, ← Nat.two_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hi : u+d = m * (u/m+1) + (u%m + d - m) := by
      rw [Nat.mul_succ]
      omega
    have eq : spacing m (u+d) = 2 * spacing m u := by
      rw [spacing, hi, Nat.mul_add_div hm, Nat.div_eq_of_lt (show u%m+d-m < m by omega),
        Nat.add_zero, Nat.add_sub_cancel, spacing, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    rw [eq, show spacing m u + 2 * spacing m u = 3 * spacing m u by omega,
      ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Normal magnitude sums give a guard with a coefficient independent
of the row's data. For binary64, d = length-1 and m = 2^52. -/
theorem relative (A : Tree f xs a u) (B : Tree f ys b v)
    (p : xs.Perm ys) (normal : f.n ≤ u)
    (limit : 2 * (xs.length - 1) ≤ f.n) (safe : u + (xs.length - 1) < f.inf) :
    valid f a ∧ valid f b ∧
      f.n * (signedVal f a - signedVal f b).natAbs ≤ (xs.length - 1) * value f.n u := by
  obtain ⟨ha, hb, he⟩ := paired A B p safe
  have left := Nat.mul_le_mul_left f.n he
  have right := Nat.mul_le_mul_left (xs.length-1) (spacing_pair f.nt normal limit)
  rw [Nat.mul_left_comm _ 2, Nat.mul_left_comm f.n (xs.length - 1)] at left
  rw [Nat.mul_left_comm (xs.length - 1) 2] at right
  exact ⟨ha, hb, by omega⟩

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

end Witness

end AsIf.Optimizations.SignedDistance
