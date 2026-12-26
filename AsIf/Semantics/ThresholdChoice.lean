import AsIf.Semantics.SharedChoice

/-!
Specialize the sharing criterion to nested predicates. Thresholds on
a common ordered result have this property even when the function that
produces that result is nonmonotone. All varying comparisons must share
a choice. The rule holds for any number of uses.
-/

namespace AsIf.Observation.Shared

variable {X I G : Type} {allowed : X → Prop} {read : X → I → Bool}
  {i j : I} {group : I → G}

def Varies (allowed : X → Prop) (read : X → I → Bool) (i : I) :=
  ∃ x y, allowed x ∧ allowed y ∧ read x i = true ∧ read y i = false

theorem fixed (same : ¬ Varies allowed read i) {x y : X} (hx : allowed x) (hy : allowed y) :
    read x i = read y i := by
  cases a : read x i <;> cases b : read y i
  · rfl
  · exact False.elim (same ⟨y,x,hy,hx,b,a⟩)
  · exact False.elim (same ⟨x,y,hx,hy,a,b⟩)
  · rfl

def Implies (allowed : X → Prop) (read : X → I → Bool) (i j : I) :=
  ∀ x, allowed x → read x i = true → read x j = true

def Nested (allowed : X → Prop) (read : X → I → Bool) :=
  ∀ i j, Implies allowed read i j ∨ Implies allowed read j i

theorem Implies.linked (le : Implies allowed read i j) (a : Varies allowed read i)
    (b : Varies allowed read j) : Linked allowed read i j := by
  obtain ⟨x, _, hx, _, yes, _⟩ := a
  obtain ⟨_, y, _, hy, _, no⟩ := b
  have block (q : I → Bool) (cut : Cut allowed read q) (left : q i = true)
      (right : q j = false) : False := by
    obtain ⟨z,hz,eq⟩ := cut x y hx hy
    have hit := le z hz (by rw [eq i, ite_eq_left left, yes])
    simp [eq j, right, no] at hit
  intro q cut
  cases a : q i <;> cases b : q j
  · rfl
  · exact False.elim (block _ cut.flip (by simp [a]) (by simp [b]))
  · exact False.elim (block _ cut a b)
  · rfl

/-- All observed bits are kept. The converse for a coarser observer
requires a separate argument. -/
theorem nested (inhabited : ∃ x, allowed x) (order : Nested allowed read) :
    Refines (choices allowed) (split read group) allowed read ↔
      ∀ i j, Varies allowed read i → Varies allowed read j → group i = group j := by
  constructor
  · intro ok i j a b
    rcases order i j with le | ge
    · exact necessary ok i j (le.linked a b)
    · exact (necessary ok j i (ge.linked b a)).symm
  intro keep f ok
  by_cases any : ∃ i, Varies allowed read i
  · obtain ⟨i,hi⟩ := any
    refine ⟨_,ok (group i),funext fun j => ?_⟩
    unfold split
    by_cases hj : Varies allowed read j
    · rw [keep i j hi hj]
    · exact fixed hj (ok _) (ok _)
  · obtain ⟨x,hx⟩ := inhabited
    exact ⟨x,hx,funext fun j => fixed (fun hj => any ⟨j,hj⟩) (ok _) hx⟩

/-- A lower and upper attainable rank make the rule decidable without
enumerating all the possible choices. -/
theorem thresholds {value : X → Nat} {lo hi : X} (low : allowed lo) (high : allowed hi)
    (bounds : ∀ x, allowed x → value lo ≤ value x ∧ value x ≤ value hi) (edge : I → Nat) :
    let test := fun x i => decide (value x ≤ edge i)
    let changes := fun i => value lo ≤ edge i ∧ edge i < value hi
    Refines (choices allowed) (split test group) allowed test ↔
      ∀ i j, changes i → changes j → group i = group j := by
  let test := fun x i => decide (value x ≤ edge i)
  have chain : Nested allowed test := by
    intro i j
    rcases Nat.le_total (edge i) (edge j) with le | le
    · exact .inl fun _ _ yes => decide_eq_true (Nat.le_trans (of_decide_eq_true yes) le)
    · exact .inr fun _ _ yes => decide_eq_true (Nat.le_trans (of_decide_eq_true yes) le)
  have varies (i : I) : Varies allowed test i ↔ value lo ≤ edge i ∧ edge i < value hi := by
    simp only [Varies, test, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨x,y,hx,hy,a,b⟩
      have := (bounds x hx).1
      have := (bounds y hy).2
      omega
    · exact fun h => ⟨lo,hi,low,high,h.1,Nat.not_le.mpr h.2⟩
  exact (nested (group := group) ⟨_,low⟩ chain).trans (by simp only [varies])

end AsIf.Observation.Shared
