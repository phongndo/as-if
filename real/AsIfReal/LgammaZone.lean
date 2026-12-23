import AsIfReal.LgammaSweep

/-! The joints of the lanes: `-1/2` and its neighbor, and a binade from all its fractions. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Stirling
open AsIf.Digamma (word)
open AsIfReal.Digamma (word_nat)

variable {n c f0 f1 g E : ℕ}

/-- The inputs `-1/2` and `-1/2 - 2^-24`, by a direct run. -/
theorem half_first (T : hardAll n true 63 (2^23) [2^23, 2^23+1] = true) : Zone 63 (2^23) 24 (2^23) (2^23+2) 0 (2^23) := by
  intro i _ i1 _ t
  rw [Nat.mod_eq_of_lt (by omega)] at t
  have m : i + 2^23 ∈ [2^23, 2^23+1] := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  have h := hardAll_neg T m (x := word true 63 i) (by rw [Nat.add_sub_cancel])
  have w := word_nat (neg := true) (b := 63) (by decide) i1
  rw [Bool.cond_true] at w
  by_cases a : word true 63 i ∈ hardWords
  · exact .inl a
  refine .inr (h.resolve_left a |>.imp id fun R => ?_)
  rwa [next_neg (by omega) (by omega) (by omega) a (not_int (by decide) i1)]

/-- The binade at `-1/2` from all its parts. -/
theorem Zone.half' (h : Zone 63 (2^23) 24 f0 f1 0 (2^23)) (e : (Nat.beq f0 (2^23) && Nat.beq f1 (2^24)) = true) : On 63 0 (2^23) := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact h.half

/-- A binade below `-1` from all its fractions. -/
theorem Zone.on' (h : Zone c 0 g 1 f1 0 (2^23)) (e : (Nat.beq (g+E) 23 && Nat.beq f1 (2^g) && Nat.beq c (64+E)) = true) : On c 0 (2^23) := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at e
  obtain ⟨⟨e1, rfl⟩, rfl⟩ := e
  exact h.on e1

end AsIfReal.Lgamma
