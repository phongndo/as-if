import AsIf.Machine.Lines.Mean
import AsIf.Machine.Lines.Witness

/-!
The hypotheses of the contracts for the square mean of a row hold together, for each length.
-/

namespace AsIf.Machine.Lines.Witness

open AsIf.Math64 Sym Square

/-- **Two rows for each length below `2^32`.** They are one row, or they do not meet. -/
theorem rows_met (same : Bool) (n : W64) : ∃ (h : Heap) (x y : W64),
    Rows h x y (count n).toNat ∧ (x = y ↔ same = true) ∧ ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (count n).toNat := ⟨_, rfl⟩
  have lt : N < 2^32 := by rw [hN]; exact count_lt n
  obtain ⟨x, hx⟩ := word (n := b) (by omega)
  obtain ⟨y, hy⟩ := word (n := b + 4*N + 8) (by omega)
  have top : b + (8*N + 8) ≤ 2^64 := by omega
  rw [← hN]
  cases same with
  | true =>
    refine ⟨(ones b (8*N + 8)).fill 8 b [], x, x, ⟨?_, ?_, .inl rfl⟩, by simp, above hb⟩ <;>
      rw [hx] <;> exact (inside (Nat.le_refl _) (by omega) top).fill
  | false =>
    refine ⟨(ones b (8*N + 8)).fill 8 b [], x, y, ⟨?_, ?_, .inr ?_⟩, ⟨fun e => ?_, nofun⟩, above hb⟩
    · rw [hx]; exact (inside (Nat.le_refl _) (by omega) top).fill
    · rw [hy]; exact (inside (by omega) (by omega) top).fill
    · rw [hx, hy]; exact .inl (by omega)
    · have := congrArg BitVec.toNat e
      omega

end AsIf.Machine.Lines.Witness
