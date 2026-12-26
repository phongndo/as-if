import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
The public observation is a fixed function applied separately at each
position. A private message may depend on the entire input. Count the
packets compatible with each public vector, for an arbitrary finite
alphabet with a distinguished ordinary symbol and a budget on exceptions.
-/

namespace AsIfReal.SparseCode

open Fintype (card)

variable {α V : Type} {n : Nat}

def push (head : α) (tail : Fin n → α) : Fin (n+1) → α :=
  Fin.cases head tail

@[simp] theorem push_zero (a : α) (x : Fin n → α) : push a x 0 = a := rfl

@[simp] theorem push_succ (a : α) (x : Fin n → α) (i : Fin n) :
    push a x i.succ = x i := by simp [push]

@[simp] theorem push_eta (x : Fin (n+1) → α) :
    push (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> simp

def weight : {n : Nat} → (Fin n → Option α) → Nat
  | 0, _ => 0
  | _+1, x => (x 0).isSome.toNat + weight (fun i => x i.succ)

@[simp] theorem weight_push (a : Option α) (x : Fin n → Option α) :
    weight (push a x) = a.isSome.toNat + weight x := by
  simp [weight]

theorem weight_eq {β : Type} {x : Fin n → Option α} {y : Fin n → Option β}
    (same : ∀ i, (x i).isSome = (y i).isSome) : weight x = weight y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight, weight, same 0, ih (fun i => same i.succ)]

@[simp] theorem weight_zero (x : Fin n → Option α) :
    weight x = 0 ↔ ∀ i, x i = none := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight, Nat.add_eq_zero_iff, ih, Fin.forall_fin_succ]
    cases x 0 <;> simp

/-- At most r exceptions, each of b kinds, among n positions. -/
def sparse (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, r+1 => sparse b n (r+1) + b * sparse b n r

@[simp] theorem sparse_zero (b n : Nat) : sparse b n 0 = 1 := by
  cases n <;> rfl

theorem no_tags (n r : Nat) : sparse 0 n r = 1 := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r => rw [sparse, Nat.zero_mul, Nat.add_zero, ih]

theorem sparse_mono {a b : Nat} (le : a ≤ b) (n r : Nat) :
    sparse a n r ≤ sparse b n r := by
  induction n generalizing r with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    cases r with
    | zero => exact Nat.le_refl 1
    | succ r =>
      rw [sparse, sparse]
      exact Nat.add_le_add (ih _) (Nat.mul_le_mul le (ih _))

theorem sparse_length (b r : Nat) {n m : Nat} (le : n ≤ m) :
    sparse b n r ≤ sparse b m r := by
  induction m, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ m _ ih =>
    cases r with
    | zero => simp
    | succ r =>
      change sparse b n (r+1) ≤ sparse b m (r+1) + b * sparse b m r
      exact ih.trans (Nat.le_add_right _ _)

theorem sparse_one (b n : Nat) : sparse b n 1 = 1 + n * b := by
  induction n with
  | zero => simp [sparse]
  | succ n ih =>
    rw [sparse, ih, sparse_zero, Nat.mul_one, Nat.succ_mul, Nat.add_assoc]

theorem sparse_full (b : Nat) {r : Nat} (h : n ≤ r) : sparse b n r = (1+b)^n := by
  induction n generalizing r with
  | zero => simp [sparse]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [sparse, ih (by omega), ih (by omega), Nat.pow_succ, Nat.mul_add,
        Nat.mul_one, Nat.mul_comm b]

/-- All packets behind the same public label vector. -/
abbrev Class (v : Option α → V) (r : Nat) (y : Fin n → V) :=
  {x : Fin n → Option α // weight x ≤ r ∧ ∀ i, v (x i) = y i}

abbrev Bucket (v : Option α → V) (u : V) := {a : α // v (some a) = u}

variable (v : Option α → V)

private abbrev Skip (y : Fin (n+1) → V) := {_x : Unit // v none = y 0}

private abbrev Cases (r : Nat) (y : Fin (n+1) → V) :=
  (Skip v y × Class v (r+1) (fun i => y i.succ)) ⊕
  (Bucket v (y 0) × Class v r (fun i => y i.succ))

private def prepend (r : Nat) (y : Fin (n+1) → V) : Cases v r y → Class v (r+1) y
  | .inl (u,x) =>
    ⟨push none x.val, by simpa using x.property.1, by
      intro i
      cases i using Fin.cases with
      | zero => exact u.property
      | succ j => simpa using x.property.2 j⟩
  | .inr (a,x) =>
    ⟨push (some a.val) x.val, by
      rw [weight_push]
      change 1 + weight x.val ≤ r + 1
      have := x.property.1
      omega, by
      intro i
      cases i using Fin.cases with
      | zero => exact a.property
      | succ j => simpa using x.property.2 j⟩

private theorem split_head (r : Nat) (y : Fin (n+1) → V) :
    Function.Bijective (prepend v r y) := by
  constructor
  · rintro (⟨u,x⟩ | ⟨a,x⟩) (⟨w,z⟩ | ⟨b,z⟩) same <;>
      have e := congrArg Subtype.val same <;> simp only [prepend] at e
    · have h : x = z := Subtype.ext (funext fun i => by simpa using congrFun e i.succ)
      rw [h, Subsingleton.elim u w]
    · exact False.elim (by have := congrFun e 0; simp at this)
    · exact False.elim (by have := congrFun e 0; simp at this)
    · have h : x = z := Subtype.ext (funext fun i => by simpa using congrFun e i.succ)
      have g : a = b := Subtype.ext (by simpa using congrFun e 0)
      rw [h, g]
  · rintro ⟨x, hx, eq⟩
    have head := eq 0
    have tail := fun i : Fin n => eq i.succ
    rw [weight] at hx
    cases h : x 0 with
    | none =>
      rw [h] at head hx
      refine ⟨.inl (⟨(), head⟩, ⟨_, by simpa using hx, tail⟩), ?_⟩
      exact Subtype.ext (by simp only [prepend, ← h, push_eta])
    | some a =>
      rw [h] at head hx
      refine ⟨.inr (⟨a, head⟩, ⟨_, ?_, tail⟩), ?_⟩
      · change 1 + weight (fun i : Fin n => x i.succ) ≤ r + 1 at hx
        omega
      · exact Subtype.ext (by simp only [prepend, ← h, push_eta])

section Count

variable [Fintype α] [DecidableEq V]

/-- The number of private symbols needed at one public observation. -/
def count (r : Nat) (y : Fin n → V) := card (Class v r y)

theorem count_step (r : Nat) (y : Fin (n+1) → V) :
    count v (r+1) y =
      (if v none = y 0 then count v (r+1) (fun i => y i.succ) else 0) +
      card (Bucket v (y 0)) * count v r (fun i => y i.succ) := by
  unfold count
  rw [← Fintype.card_congr (Equiv.ofBijective _ (split_head v r y)),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  by_cases h : v none = y 0
  · have card₁ : card (Skip v y) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨(), h⟩, fun _ => Subsingleton.elim _ _⟩
    rw [ite_eq_left h, card₁, Nat.one_mul]
  · have card₀ : card (Skip v y) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun p => h p.property⟩
    rw [ite_eq_right h, card₀, Nat.zero_mul]

theorem count_zero (y : Fin n → V) :
    count v 0 y = if ∀ i, v none = y i then 1 else 0 := by
  unfold count
  split
  · rename_i h
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨fun _ => none, Nat.le_of_eq ((weight_zero _).mpr (fun _ => rfl)), h⟩, ?_⟩
    exact fun p => Subtype.ext (funext ((weight_zero _).mp (Nat.eq_zero_of_le_zero p.property.1)))
  · rename_i h
    refine Fintype.card_eq_zero_iff.mpr ⟨fun p => h ?_⟩
    intro i
    have hi := p.property.2 i
    rwa [(weight_zero _).mp (Nat.eq_zero_of_le_zero p.property.1) i] at hi

theorem count_nil (r : Nat) (y : Fin 0 → V) : count v r y = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => none, Nat.zero_le r, fun i => i.elim0⟩,
    fun _ => Subtype.ext (funext fun i => i.elim0)⟩

end Count

section Formula

variable [DecidableEq V]

/-- Every label different from that of the ordinary symbol spends one
unit of the budget. -/
def forced : {n : Nat} → (Fin n → V) → Nat
  | 0, _ => 0
  | _+1, y =>
    if v none = y 0 then forced (fun i => y i.succ)
    else forced (fun i => y i.succ) + 1

theorem forced_le (y : Fin n → V) : forced v y ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := ih (fun i => y i.succ)
    rw [forced]
    split <;> omega

theorem forced_zero (y : Fin n → V) :
    forced v y = 0 ↔ ∀ i, v none = y i := by
  induction n with
  | zero => simp [forced]
  | succ n ih =>
    by_cases e : v none = y 0 <;> simp [forced, e, ih, Fin.forall_fin_succ]

variable [Fintype α]

/-- Product of the independent multiplicities at forced positions. -/
def choices : {n : Nat} → (Fin n → V) → Nat
  | 0, _ => 1
  | _+1, y =>
    if v none = y 0 then choices (fun i => y i.succ)
    else card (Bucket v (y 0)) * choices (fun i => y i.succ)

theorem choices_one (y : Fin n → V) (h : ∀ i, v none = y i) : choices v y = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choices, ite_eq_left (h 0), ih _ (fun i => h i.succ)]

/-- Exact size of every class, including infeasible public vectors.
There is no assumption that the public map is balanced. -/
theorem count_eq (r : Nat) (y : Fin n → V) :
    count v r y =
    if forced v y ≤ r then
      choices v y * sparse (card (Bucket v (v none))) (n - forced v y) (r - forced v y)
    else 0 := by
  induction n generalizing r with
  | zero =>
    rw [count_nil]
    simp [forced, choices, sparse]
  | succ n ih =>
    cases r with
    | zero =>
      rw [count_zero]
      by_cases h : ∀ i, v none = y i
      · rw [ite_eq_left h, (forced_zero v y).mpr h, ite_eq_left (Nat.le_refl 0), choices_one _ _ h]
        simp
      · rw [ite_eq_right h, ite_eq_right (fun e => h ((forced_zero v y).mp (Nat.eq_zero_of_le_zero e)))]
    | succ r =>
      let z := fun i : Fin n => y i.succ
      have le := forced_le v z
      by_cases h : v none = y 0
      · rw [count_step, ite_eq_left h, forced, ite_eq_left h, choices, ite_eq_left h, ih, ih, ← h]
        have hn : n + 1 - forced v z = (n - forced v z) + 1 := by omega
        rw [hn]
        by_cases low : forced v z ≤ r
        · have hr : r + 1 - forced v z = (r - forced v z) + 1 := by omega
          rw [ite_eq_left low, ite_eq_left (Nat.le_succ_of_le low), ite_eq_left (Nat.le_succ_of_le low),
            hr, sparse, Nat.mul_add, Nat.mul_left_comm (card (Bucket v (v none)))]
        · rw [ite_eq_right low, Nat.mul_zero, Nat.add_zero]
          by_cases eq : forced v z ≤ r+1
          · rw [ite_eq_left eq, ite_eq_left eq, show r + 1 - forced v z = 0 by omega, sparse_zero, sparse_zero]
          · rw [ite_eq_right eq, ite_eq_right eq]
      · rw [count_step, ite_eq_right h, Nat.zero_add, forced, ite_eq_right h, choices, ite_eq_right h, ih]
        simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
        split
        · rw [Nat.mul_assoc]
        · rw [Nat.mul_zero]

theorem count_ordinary (r n : Nat) :
    count v r (fun _ : Fin n => v none) = sparse (card (Bucket v (v none))) n r := by
  rw [count_eq, (forced_zero _ _).mpr (fun _ => rfl), choices_one _ _ (fun _ => rfl),
    ite_eq_left (Nat.zero_le _), Nat.one_mul, Nat.sub_zero, Nat.sub_zero]

/-- Worst-case public vector for a specified number of forced positions. -/
theorem count_mixed (r a : Nat) (u : V) (ne : v none ≠ u) (fit : a ≤ n) (cost : a ≤ r) :
    ∃ y : Fin n → V, count v r y =
      card (Bucket v u)^a * sparse (card (Bucket v (v none))) (n-a) (r-a) := by
  induction a generalizing n r with
  | zero =>
    exact ⟨fun _ => v none, by rw [count_ordinary, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, Nat.sub_zero]⟩
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases r with
      | zero => omega
      | succ r =>
        obtain ⟨y, h⟩ := ih r (n := n) (by omega) (by omega)
        refine ⟨push u y, ?_⟩
        simp only [count_step, push_zero, push_succ, ite_eq_right ne, Nat.zero_add, h,
          Nat.succ_sub_succ_eq_sub, Nat.pow_succ', Nat.mul_assoc]
        rfl

theorem choices_le {m : Nat} (bound : ∀ u, v none ≠ u → card (Bucket v u) ≤ m)
    (y : Fin n → V) : choices v y ≤ m ^ forced v y := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [choices, forced]
    split
    · exact ih _
    · rename_i h
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul (bound _ h) (ih _)

end Formula

/-- Packets without public labels. -/
abbrev Pattern (α : Type) (n r : Nat) := {x : Fin n → Option α // weight x ≤ r}

theorem pattern_card [Fintype α] (n r : Nat) :
    card (Pattern α n r) = sparse (card α) n r := by
  let trivial : Option α → Unit := fun _ => ()
  let e : Pattern α n r ≃ Class trivial r (fun _ => ()) :=
    ⟨fun x => ⟨x.val, x.property, fun _ => rfl⟩, fun x => ⟨x.val, x.property.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  let f : Bucket trivial () ≃ α :=
    ⟨Subtype.val, fun a => ⟨a, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  change count trivial r (fun _ : Fin n => trivial none) = _
  rw [count_ordinary, Fintype.card_congr f]

end AsIfReal.SparseCode
