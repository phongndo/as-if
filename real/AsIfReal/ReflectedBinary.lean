import AsIfReal.ReflectedCounts
import AsIf.Semantics.Observation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Retained state for a size-five reflected filter

The rows are independent. Each has length 5t and holds binary32 words
for +0 and +1. A visit must reproduce every rounded output word. A
message may depend jointly on the entire input, but it is the only
input-dependent information available when producing these outputs.

We count distinct results by keeping one row from each indistinguishable
pair. Only the middle bit of each five-slot block is free in such a pair.
-/

namespace AsIfReal.ReflectedBinary

open AsIfReal.ReflectedCounts AsIf.Observation Finset
open AsIf.Optimizations.LineBatch AsIf.Machine.Lines.UniformPulse

abbrev Row (n : Nat) := Fin n → Bool

variable {t k : Nat}

private theorem stripe_five (i : Nat) :
    stripe 5 i = if i%5 = 0 ∨ i%5 = 4 then 1 else if i%5 = 1 ∨ i%5 = 3 then -1 else 0 := by
  unfold stripe
  rw [← Int.natCast_emod]
  dsimp only
  omega

private theorem middle (i : Nat) : stripe 5 i = 0 ↔ i%5 = 2 := by
  rw [stripe_five]
  omega

/-- The two orientations have outer ones or inner ones. -/
def pattern (outer : Bool) (z : Row t) (i : Fin (5*t)) : Bool :=
  if stripe 5 i.val = 0 then z ⟨i.val / 5, by omega⟩
  else decide (stripe 5 i.val = if outer then 1 else -1)

private def center (j : Fin t) : Fin (5*t) := ⟨5*j.val+2, by omega⟩

private theorem recover (z : Row t) (j : Fin t) : pattern true z (center j) = z j := by
  have h : stripe 5 (center j).val = 0 := (middle _).mpr (by dsimp [center]; omega)
  rw [pattern, ite_eq_left h]
  exact congrArg z (Fin.ext (by dsimp [center]; omega))

private def kept (t : Nat) : Finset (Row (5*t)) :=
  univ \ univ.image (pattern (t := t) true)

private theorem kept_card : (kept t).card = 2^(5*t) - 2^t := by
  have inj : Function.Injective (pattern (t := t) true) := by
    intro x y eq
    funext j
    exact (recover x j).symm.trans ((congrFun eq (center j)).trans (recover y j))
  rw [kept, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ inj]
  simp only [card_univ, Row, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private def delta (x y : Row (5*t)) (i : Fin (5*t)) : Int :=
  ((x i).toNat : Int) - (y i).toNat

/-- For a positive swap the first row must be one of the omitted rows.
All noncentral positions are forced by differences of magnitude one. -/
private theorem omitted {x y : Row (5*t)}
    (step : ∀ i, delta x y i = stripe 5 i.val) : x ∉ kept t := by
  have eq : pattern true (x ∘ center) = x := by
    funext i
    rw [pattern]
    split
    · rename_i mid
      rw [middle] at mid
      exact congrArg x (Fin.ext (by dsimp [center]; omega))
    · have d := step i
      unfold delta at d
      cases a : x i <;> cases b : y i <;> simp [a,b] at d ⊢ <;> omega
  exact fun hx => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨_,mem_univ _,eq⟩)

variable (hn : 0 < 5*t)

private theorem bound (x y : Row (5*t)) (i : Int) :
    -1 ≤ difference hn x y i ∧ difference hn x y i ≤ 1 := by
  unfold difference signal
  cases x (sourceIndex hn i) <;> cases y (sourceIndex hn i) <;> decide

/-- Reflection gives differences a,b,c,b,a. From 2a+2b+c = 0 and
the binary alphabet it follows that c = 0 and b = -a. -/
private theorem stripe_only {f : Int → Int} (lost : Lost 5 f) (rev : Symmetric f)
    (b : -1 ≤ f 2 ∧ f 2 ≤ 1) (i : Nat) : f i = f 0 * stripe 5 i := by
  obtain ⟨p,z⟩ := lost
  have far : f 4 = f 0 := (p (-1-0)).trans (rev 0)
  have near : f 3 = f 1 := (p (-1-1)).trans (rev 1)
  have mid : f 2 = 0 ∧ f 1 = -f 0 := by
    change 0 + f 0 + f 1 + f 2 + f 3 + f 4 = 0 at z
    omega
  rw [p.reduce i, ← Int.natCast_emod, stripe_five]
  rcases show i%5 = 0 ∨ i%5 = 1 ∨ i%5 = 2 ∨ i%5 = 3 ∨ i%5 = 4 by
    omega with h | h | h | h | h <;> rw [h] <;> simp [near, far, mid.1, mid.2]

private theorem shape {x y : Row (5*t)} (lost : Lost 5 (difference hn x y)) (i : Fin (5*t)) :
    delta x y i = difference hn x y 0 * stripe 5 i.val := by
  have read : sourceIndex hn i.val = i := by
    apply Fin.ext
    change (repeated (2*↑(5*t)) (5*t) 1 i.val).toNat = i.val
    rw [repeated_mid 1 (by omega) _ (by omega) (by omega), Int.toNat_natCast]
  rw [← stripe_only lost (reverse_diff hn x y) (bound hn x y 2)]
  simp only [delta, difference, signal, read]

variable (width : Nat) (out out' : Int → BitVec 64) (value : BitVec 64)

private theorem same (x y : Row (5*t)) :
    filtered hn 2 width out out' value x = filtered hn 2 width out out' value y ↔
      Lost 5 (difference hn x y) := by
  have g : Nat.gcd (5*t) 5 = 5 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ⟨t,rfl⟩ (Nat.dvd_refl _))
  rw [onWords_eq_iff _ _ _ _ _ _ (by decide : 2 ≤ 3), counts_eq_iff,
    show 2*2+1 = 5 by decide, g]

private theorem unique {x y : Row (5*t)} (hx : x ∈ kept t) (hy : y ∈ kept t)
    (eq : filtered hn 2 width out out' value x = filtered hn 2 width out out' value y) : x = y := by
  have step := shape hn ((same hn width out out' value x y).mp eq)
  have b := bound hn x y 0
  rcases show difference hn x y 0 = 1 ∨ difference hn x y 0 = -1 ∨ difference hn x y 0 = 0 by
    omega with h | h | h
  · exact False.elim (omitted (y := y) (fun i => by simpa [h] using step i) hx)
  · apply False.elim
    refine omitted (y := x) (fun i => ?_) hy
    have d := step i
    rw [h, neg_one_mul] at d
    unfold delta at d ⊢
    omega
  · funext i
    have d := step i
    rw [h, zero_mul] at d
    unfold delta at d
    cases a : x i <;> cases b : y i <;> simp [a,b] at d ⊢

private theorem representative (x : Row (5*t)) :
    ∃ y : ↥(kept t), filtered hn 2 width out out' value y.val =
      filtered hn 2 width out out' value x := by
  by_cases hx : x ∈ kept t
  · exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨z,_,rfl⟩ := mem_image.mp (show x ∈ univ.image (pattern true) from
    Classical.byContradiction fun no => hx (mem_sdiff.mpr ⟨mem_univ _,no⟩))
  have keep : pattern false z ∈ kept t := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun bad => ?_⟩
    obtain ⟨u,_,eq⟩ := mem_image.mp bad
    have clash := congrFun eq ⟨0,hn⟩
    simp [pattern, stripe] at clash
  refine ⟨⟨pattern false z,keep⟩, Eq.symm ((same hn width out out' value _ _).mpr ?_)⟩
  have swap := (swap_pairs hn (g := 5) ⟨t,rfl⟩ (by decide)).2
  have e : difference hn (pattern true z) (pattern false z) =
      difference hn (fun i => decide (stripe 5 i.val = 1))
        (fun i => decide (stripe 5 i.val = -1)) := by
    funext i
    simp only [difference, signal, pattern, Bool.false_eq_true, ite_false, ite_true]
    split
    · rename_i zero
      simp [zero]
    · rfl
  rw [e]
  exact swap

private theorem count_image {X Y R : Type} [Fintype X] [Fintype R] [DecidableEq Y]
    (f : X → Y) (read : R → X) (inj : Function.Injective (f ∘ read))
    (cover : ∀ x, ∃ r, f (read r) = f x) : (univ.image f).card = Fintype.card R := by
  have all : univ.image f = univ.image (f ∘ read) := by
    ext y
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨x,h⟩ => h ▸ cover x, fun ⟨r,h⟩ => ⟨read r,h⟩⟩
  rw [all, card_image_of_injective _ inj, card_univ]

/-- From 2^(5t) binary rows, exactly 2^t alternatives are redundant. -/
theorem line_count :
    (univ.image (filtered hn 2 width out out' value)).card = 2^(5*t) - 2^t := by
  refine (count_image _ (fun x : ↥(kept t) => x.val) ?_
    (representative hn width out out' value)).trans ?_
  · exact fun x y h => Subtype.ext (unique hn width out out' value x.property y.property h)
  · rw [Fintype.card_coe, kept_card]

/-- One independent call per row. The observer sees every stored word. -/
def visit (k : Nat) (x : Fin k → Row (5*t)) :=
  fun j => filtered hn 2 width out out' value (x j)

private def rows (x : Fin k → ↥(kept t)) : Fin k → Row (5*t) := fun j => (x j).val

private theorem restricted :
    Function.Injective (visit hn width out out' value k ∘ rows) := by
  intro x y h
  funext j
  exact Subtype.ext (unique hn width out out' value (x j).property (y j).property (congrFun h j))

/-- A complete transversal for the output vectors gives an exact count. -/
theorem visit_count (k : Nat) :
    (univ.image (visit hn width out out' value k)).card = (2^(5*t) - 2^t)^k := by
  refine (count_image _ rows (restricted hn width out out' value) ?_).trans ?_
  · intro x
    have pick := fun j => representative hn width out out' value (x j)
    exact ⟨fun j => (pick j).choose, funext fun j => (pick j).choose_spec⟩
  · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, kept_card]

/-- Even a joint encoding of all rows must distinguish every output. -/
theorem storage {M : Type} [Fintype M] {save : (Fin k → Row (5*t)) → M}
    (ok : Sufficient save (visit hn width out out' value k)) :
    (2^(5*t) - 2^t)^k ≤ Fintype.card M := by
  have inj : Function.Injective (save ∘ rows) := fun _ _ e =>
    restricted hn width out out' value (ok _ _ e)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, kept_card] using
    Fintype.card_le_of_injective _ inj

/-- The bound is attainable with an unrestricted encoder. Assign a
different message to each output vector. This places no cost on encoding. -/
theorem storage_iff (k : Nat) (M : Type) [Fintype M] :
    (∃ save : (Fin k → Row (5*t)) → M, Sufficient save (visit hn width out out' value k)) ↔
      (2^(5*t) - 2^t)^k ≤ Fintype.card M := by
  constructor
  · exact fun ⟨_,ok⟩ => storage hn width out out' value ok
  · intro fits
    let v := visit hn width out out' value k
    let tag (x) : ↥(univ.image v) := ⟨v x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
    have room : Fintype.card ↥(univ.image v) ≤ Fintype.card M := by
      rw [Fintype.card_coe, visit_count]
      exact fits
    obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le room
    exact ⟨pack ∘ tag,fun _ _ e => congrArg Subtype.val (pack.injective e)⟩

/-- A union bound on the k chances to hit one of b excluded rows out of a.
Multiplying through by a keeps the case k = 0 uniform. -/
private theorem excluded {a b : Nat} (le : b ≤ a) (k : Nat) :
    a * a^k ≤ a * (a-b)^k + k*b*a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      a * a^(k+1) = a * a^k * a := by ring
      _ ≤ (a * (a-b)^k + k*b*a^k) * a := Nat.mul_le_mul_right a ih
      _ = a * (a-b)^(k+1) + k*b*a^(k+1) + (a-b)^k*(b*a) := by
        have split : a*(a-b)^k*a = a*(a-b)^k*((a-b)+b) := by rw [Nat.sub_add_cancel le]
        rw [Nat.add_mul, split]
        ring
      _ ≤ a * (a-b)^(k+1) + k*b*a^(k+1) + a^k*(b*a) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) _
      _ = _ := by ring

/-- When fewer than half of all arrays are lost, no fixed-length encoding
can save even one bit. The condition on k is sufficient. -/
theorem visit_bits {M : Type} [Fintype M] {save : (Fin k → Row (5*t)) → M} {bits : Nat}
    (few : 2*k < 2^(4*t)) (capacity : Fintype.card M ≤ 2^bits)
    (ok : Sufficient save (visit hn width out out' value k)) : 5*t*k ≤ bits := by
  let a := 2^(5*t)
  let b := 2^t
  have le : b ≤ a := Nat.pow_le_pow_right (by decide) (by omega)
  have rare : 2*k*b < a := by
    unfold a b
    rw [show 5*t = 4*t+t by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right few (Nat.two_pow_pos _)
  have half : a^k < 2*(a-b)^k := by
    have pos : 0 < a^k := Nat.pow_pos (Nat.two_pow_pos _)
    have small := Nat.mul_lt_mul_of_pos_right rare pos
    rw [Nat.mul_assoc 2 k, Nat.mul_assoc 2] at small
    have total := excluded le k
    have lt : a * a^k < a * (2*(a-b)^k) := by rw [Nat.mul_left_comm a 2]; omega
    exact Nat.lt_of_mul_lt_mul_left lt
  apply Nat.le_of_not_lt
  intro short
  apply Nat.not_le_of_lt half
  calc
    2*(a-b)^k ≤ 2*2^bits := Nat.mul_le_mul_left 2
      ((storage hn width out out' value ok).trans capacity)
    _ = 2^(bits+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2^(5*t*k) := Nat.pow_le_pow_right (by decide) short
    _ = a^k := Nat.pow_mul 2 (5*t) k

theorem visit_15x2000 {bits : Nat} {save : (Fin 15 → Row 2000) → Fin bits → Bool}
    (ok : Sufficient save (visit (t := 400) (by decide) width out out' value 15)) :
    30000 ≤ bits := by
  have few (m : Nat) (big : 5 ≤ m) : 2*15 < 2^m :=
    Nat.lt_of_lt_of_le (by decide : 2*15 < 2^5) (Nat.pow_le_pow_right (by decide) big)
  exact visit_bits (t := 400) (by decide) width out out' value (few _ (by decide))
    (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, le_refl]) ok

end AsIfReal.ReflectedBinary
