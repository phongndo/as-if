import AsIf.Semantics.Crop

/-!
Verification, rollback, then a handoff to a reader. Rejection is safe
even for a diagnostic call with more guesses than the remaining budget
if the first guess is known to have failed.
-/

namespace AsIf.Causal.Sequence

variable {X R : Type} {k n : Nat}

/-- The accepted block leaves a rectangular cache of exactly the
expected size and the serialized handoff recovers every layer. -/
theorem accepted (m : Model X R) (p : Policy R) (writer reader : Network X (Entry k))
    (prev : R) (ts : List Nat) (same : Retained.clear writer = Retained.clear reader)
    (valid : Fits (Retained.save writer) n) :
    let (live,b) := m.verify p writer prev ts
    handoff reader writer.length (n+b.rows.length) live = some live := by
  have eq := m.committed p writer prev ts
  have le := (p.kept_prefix prev (m.evaluate writer ts).2).length_le
  rw [Model.evaluate_length] at le
  cases h : m.verify p writer prev ts with
  | mk live b =>
    rw [h] at eq
    dsimp only at eq ⊢
    rw [← Model.evaluate_teacher] at eq
    have l : b.rows.length ≤ ts.length := by
      rw [← show (m.verify p writer prev ts).2 = b by rw [h]]
      exact le
    have e : live = (m.evaluate writer (ts.take b.rows.length)).1 := congrArg Prod.fst eq
    have inv := handoff_batch m writer reader (ts.take b.rows.length) same valid
    rw [List.length_take, Nat.min_eq_left l, ← e] at inv
    exact inv

/-- Resume using an arbitrary proposer in the reader. Includes a
terminal token in the accepted block, an empty block and no budget. -/
theorem resume (m : Model X R) (p : Policy R) (writer reader : Network X (Entry k))
    (prev : R) (ts : List Nat) (same : Retained.clear writer = Retained.clear reader)
    (valid : Fits (Retained.save writer) n) (budget : Nat) (le : ts.length ≤ budget)
    (draft : List Nat → List Nat) (history : List Nat) :
    let (live,b) := m.verify p writer prev ts
    let left := Model.remaining budget b
    (handoff reader writer.length (n+b.rows.length) live).map
      (fun v => Model.addRows b.rows (m.speculate p draft left left history v b.next)) =
        some (m.serial p budget writer prev) := by
  have back := accepted m p writer reader prev ts same valid
  have correct := m.resume p writer prev budget ts le
  cases h : m.verify p writer prev ts with
  | mk live b =>
    rw [h] at back correct
    dsimp only at back correct ⊢
    rw [back, Option.map_some, Model.greedy _ _ _ _ _ (Nat.le_refl _), correct]

/-- If the first guess after the known ID fails, a single new row
and its cache entries commit, independently of every rejected token. -/
theorem rejected (m : Model X R) (p : Policy R) (writer reader : Network X (Entry k))
    (prev : R) (guess : Nat) (rest : List Nat)
    (same : Retained.clear writer = Retained.clear reader) (valid : Fits (Retained.save writer) n)
    (go : p.stop (p.choose prev) = false)
    (wrong : guess ≠ p.choose (m.consume writer (p.choose prev)).2)
    (draft : List Nat → List Nat) (history : List Nat) (budget : Nat) :
    let first := p.choose prev
    let (live,b) := m.verify p writer prev (first::guess::rest)
    b.rows = [(first, (m.consume writer first).2)] ∧
    (handoff reader writer.length (n+1) live).map
      (fun v => Model.addRows b.rows (m.speculate p draft budget budget history v b.next)) =
        some (m.serial p (budget+1) writer prev) := by
  let ts := p.choose prev :: guess :: rest
  have back := accepted m p writer reader prev ts same valid
  have eq : m.verify p writer prev ts =
      ((m.consume writer (p.choose prev)).1,
       ⟨[(p.choose prev, (m.consume writer (p.choose prev)).2)],
          (m.consume writer (p.choose prev)).2, false⟩) := by
    have failed :
        p.accept (m.consume writer (p.choose prev)).2
          (m.evaluate (m.consume writer (p.choose prev)).1 (guess :: rest)).2 =
        ⟨[], (m.consume writer (p.choose prev)).2, false⟩ := by
      rw [Model.evaluate_cons]
      simp only [Policy.accept, wrong, ↓reduceIte]
    rw [Model.verify, Model.evaluate_cons]
    simp only [Policy.accept, go, Bool.false_eq_true, ↓reduceIte, failed, Block.push,
      ts, List.length_cons, List.length_nil, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    exact congrArg (fun live => (live, _)) (m.rollback _ (guess::rest))
  rw [eq] at back
  dsimp only [List.length_cons, List.length_nil] at back ⊢
  unfold ts at eq
  rw [eq]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [back, Option.map_some, Model.greedy _ _ _ _ _ (Nat.le_refl _), Model.serial]
  simp only [go, Bool.false_eq_true, ↓reduceIte]

end AsIf.Causal.Sequence
