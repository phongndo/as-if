/-!
Comparison expressions on a totally ordered rank with an additional
unordered class. An expression has a finite set of edges, so checking
equivalence needs just one representative from each interval between
consecutive edges, plus an explicit test for the unordered class.
-/

namespace AsIf

inductive Filter where
  | lit (b : Bool)
  | ord
  | le (k : Nat)
  | gt (k : Nat)
  | branch (c yes no : Filter)
  deriving Repr

namespace Filter

def both (a b : Filter) := branch a b (.lit false)
def either (a b : Filter) := branch a (.lit true) b
def invert (a : Filter) := branch a (.lit false) (.lit true)

def eval (x : Option Nat) : Filter → Bool
  | .lit b => b
  | .ord => x.isSome
  | .le k => x.any fun r => decide (r ≤ k)
  | .gt k => x.any fun r => decide (k < r)
  | .branch c yes no => if eval x c then eval x yes else eval x no

def edges : Filter → List Nat
  | .lit _ | .ord => []
  | .le k | .gt k => [k]
  | .branch c yes no => edges c ++ edges yes ++ edges no

private theorem stable (e : Filter) {x y : Nat}
    (h : ∀ k ∈ edges e, x ≤ k ↔ y ≤ k) :
    eval (some x) e = eval (some y) e := by
  induction e with
  | lit _ | ord => rfl
  | le k =>
    have := h k (by simp [edges])
    simp [eval, this]
  | gt k =>
    have := h k (by simp [edges])
    have eq : k < x ↔ k < y := by omega
    simp [eval, eq]
  | branch c yes no ic iy ineg =>
    rw [eval, eval, ic, iy, ineg]
    all_goals intro k hk; exact h k (by simp [edges, hk])

private theorem representative (ks : List Nat) (x : Nat) :
    ∃ y, (y = 0 ∨ ∃ k ∈ ks, y = k+1) ∧ y ≤ x ∧
      ∀ k ∈ ks, x ≤ k ↔ y ≤ k := by
  induction ks with
  | nil => exact ⟨0, .inl rfl, Nat.zero_le _, by simp⟩
  | cons k ks ih =>
    obtain ⟨y, member, le, agree⟩ := ih
    by_cases h : y ≤ k ∧ k < x
    · refine ⟨k+1, .inr ⟨k, by simp, rfl⟩, h.2, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq | hj
      · omega
      have := agree j hj
      omega
    · refine ⟨y, ?_, le, ?_⟩
      · rcases member with zero | ⟨j, hj, eq⟩
        · exact .inl zero
        · exact .inr ⟨j, List.mem_cons_of_mem _ hj, eq⟩
      · intro j hj
        rcases List.mem_cons.mp hj with eq | hj
        · omega
        · exact agree j hj

/-- Decidable equality of the two Boolean functions, even if their
expressions use different sets of comparisons. -/
def agrees (a b : Filter) : Bool :=
  (eval none a == eval none b) && (eval (some 0) a == eval (some 0) b) &&
  (edges a ++ edges b).all fun k => eval (some (k+1)) a == eval (some (k+1)) b

theorem agrees_iff (a b : Filter) :
    agrees a b = true ↔ ∀ x, eval x a = eval x b := by
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨nan, zero⟩, next⟩ (_ | x)
    · exact nan
    obtain ⟨y, member, _, eq⟩ := representative (edges a ++ edges b) x
    rw [stable a (y := y) (fun k h => eq k (List.mem_append_left _ h)),
        stable b (y := y) (fun k h => eq k (List.mem_append_right _ h))]
    rcases member with rfl | ⟨k, hk, rfl⟩
    · exact zero
    · exact next k hk
  · intro h
    exact ⟨⟨h _, h _⟩, fun _ _ => h _⟩

/-- Restrict to the actual rank range; `none` remains observable. -/
def bounded (last : Nat) (e : Filter) : Filter :=
  .branch (.gt last) (.lit false) e

theorem bounded_eval {x : Option Nat} {last : Nat} (e : Filter)
    (h : ∀ r, x = some r → r ≤ last) : eval x (bounded last e) = eval x e := by
  cases x with
  | none => rfl
  | some r => simp [bounded, eval, Nat.not_lt.mpr (h r rfl)]

end Filter
end AsIf
