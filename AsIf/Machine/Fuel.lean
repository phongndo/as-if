import AsIf.Math64.C

/-!
Lean definitions with a loop that has no proved bound take a number of steps, and return `none` when
it is too small. The machine code has no such number: it computes the value for every number of steps
that is enough. `limit g` is that value, and `Ends g` says that there is one. A contract for such a
function has `Ends` as its precondition and `limit` as its result.
-/

namespace AsIf.Machine

open AsIf.Math64

variable {α β : Type} {g h : Nat → Option α}

/-- Some number of steps is enough. -/
def Ends (g : Nat → Option α) : Prop := ∃ r n, g n = some r

/-- More steps do not change a result. -/
def Mono (g : Nat → Option α) : Prop := ∀ ⦃n m r⦄, g n = some r → n ≤ m → g m = some r

open Classical in
/-- The result for enough steps. -/
noncomputable def limit [Inhabited α] (g : Nat → Option α) : α :=
  if h : Ends g then choose h else default

theorem limit_eq [Inhabited α] (m : Mono g) {n : Nat} {r : α} (e : g n = some r) :
    limit g = r := by
  have h : Ends g := ⟨r, n, e⟩
  obtain ⟨k, hk⟩ := Classical.choose_spec h
  have : limit g = Classical.choose h := by simp only [limit, h, dite_true]
  rw [this]
  have a := m hk (Nat.le_max_left k n)
  have b := m e (Nat.le_max_right k n)
  exact Option.some.inj (a.symm.trans b)

/-- The value, with a number of steps that gives it. -/
theorem Ends.limit [Inhabited α] (h : Ends g) (m : Mono g) : ∃ n, g n = some (limit g) := by
  obtain ⟨r, n, e⟩ := h
  exact ⟨n, by rw [limit_eq m e]; exact e⟩

/-! What the definitions are made of -/

theorem Mono.some (r : α) : Mono fun _ => Option.some r := fun _ _ _ e _ => e

theorem Mono.search {σ : Type} (body : σ → Option (Option α)) (next : σ → σ) (s : σ) :
    Mono fun n => searchM body next n s := fun _ _ _ e le => searchM_mono e le

theorem Mono.while {σ : Type} (c : σ → Bool) (f : σ → σ) (s : σ) :
    Mono fun n => whileM c f n s := fun _ _ _ e le => whileM_mono e le

theorem Mono.cond {b : Bool} (hg : Mono g) (hh : Mono h) :
    Mono fun n => cond b (g n) (h n) := by
  cases b
  · exact hh
  · exact hg

/-- A way without the loop. -/
theorem limit_some [Inhabited α] {r : α} (e : ∀ n, g n = some r) : limit g = r :=
  limit_eq (fun n m x a _ => by rw [e n] at a; rw [e m]; exact a) (e 0)

theorem Mono.bind {f : α → Nat → Option β} (hg : Mono g) (hf : ∀ a, Mono (f a)) :
    Mono fun n => (g n).bind fun a => f a n := by
  intro n m r e le
  dsimp only at e ⊢
  cases a : g n with
  | none => rw [a] at e; cases e
  | some x =>
    rw [a] at e
    rw [hg a le]
    exact hf x e le

/-- The first part of a definition that ends has ended. -/
theorem Ends.of_bind {f : α → Nat → Option β} (h : Ends fun n => (g n).bind fun a => f a n) :
    Ends g := by
  obtain ⟨r, n, e⟩ := h
  dsimp only at e
  cases a : g n with
  | none => rw [a] at e; cases e
  | some x => exact ⟨x, n, a⟩

/-- The value of a definition in two parts. -/
theorem limit_bind [Inhabited α] [Inhabited β] {f : α → Nat → Option β} (hg : Mono g)
    (hf : ∀ a, Mono (f a)) (h : Ends fun n => (g n).bind fun a => f a n) :
    Ends (f (limit g)) ∧ limit (fun n => (g n).bind fun a => f a n) = limit (f (limit g)) := by
  obtain ⟨r, n, e⟩ := h
  have e' := e
  dsimp only at e'
  cases a : g n with
  | none => rw [a] at e'; cases e'
  | some x =>
    rw [a] at e'
    rw [limit_eq hg a]
    exact ⟨⟨r, n, e'⟩, (limit_eq (Mono.bind hg hf) e).trans (limit_eq (hf x) e').symm⟩

end AsIf.Machine
