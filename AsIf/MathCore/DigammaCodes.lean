import AsIf.MathCore.DigammaPoint

/-! `codes` in several parts, because the kernel needs about 25 MiB for the code at one input. -/

namespace AsIf.Digamma

/-- The inputs number `i` to `j` of every row. -/
def someMarks (i j : Nat) (cuts : Marks) : Marks := cuts.map fun ex => (ex.1, (ex.2.take j).drop i)

theorem codes_iff {neg : Bool} {b o : Nat} {cuts : Marks} : codes neg b o cuts = true ↔ ∀ ex ∈ cuts, ∀ h ∈ ex.2, codes neg b o [([], [h])] = true := by
  unfold codes
  simp only [List.all_eq_true, List.all_cons, List.all_nil, Bool.and_true]

theorem codes_join {neg : Bool} {b o n m : Nat} {cuts : Marks} (h : codes neg b o (someMarks 0 n cuts) = true)
    (h' : codes neg b o (someMarks n m cuts) = true) : codes neg b o (someMarks 0 m cuts) = true := by
  rw [codes_iff] at *
  intro ex he y hy
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  have hy : y ∈ u.2.take m := hy
  rw [← List.take_append_drop n (u.2.take m)] at hy
  rcases List.mem_append.mp hy with k | k
  · refine h _ (List.mem_map.mpr ⟨u, hu, rfl⟩) y ?_
    change y ∈ u.2.take n
    rw [List.take_take, Nat.min_comm, ← List.take_take] at k
    exact List.mem_of_mem_take k
  · exact h' _ (List.mem_map.mpr ⟨u, hu, rfl⟩) y k

theorem codes_whole {neg : Bool} {b o m : Nat} {cuts : Marks} (h : codes neg b o (someMarks 0 m cuts) = true)
    (len : (cuts.all fun ex => Nat.ble ex.2.length m) = true) : codes neg b o cuts = true := by
  rw [codes_iff] at *
  intro ex he y hy
  refine h _ (List.mem_map.mpr ⟨ex, he, rfl⟩) y ?_
  change y ∈ ex.2.take m
  rw [List.take_of_length_le (Nat.le_of_ble_eq_true (List.all_eq_true.mp len ex he))]
  exact hy

end AsIf.Digamma
