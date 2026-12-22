import AsIf.MathCore.LogfOdd

/-!
Rounding when the exact result is far from every midpoint. `P/2^(200+q)` is the exact result, and
`P` is of the size of `2^200`.
-/

namespace AsIf.Cauchy
open MathCore EFT EFT.Lane Grid Fused

/-- `P/2^(200+q)` differs from every midpoint by at least `D/2^(200+q)`. -/
def Far (q D : Nat) (P : Int) : Prop :=
  ∀ i < 0x7f800000, D ≤ (P - ((mid i*2^(q+50) : Nat) : Int)).natAbs

variable {P : Int} {q a s D E V : Nat} {y : W}

/-- A normal result: the midpoints near it are odd multiples of `2^(200-a)`. -/
theorem far_normal (a150 : q + a ≤ 150) (small : 4*D ≤ 2^(200-a))
    (low : ((2^24*2^(200-a) : Nat) : Int) ≤ P + D) (high : P ≤ ((2^25*2^(200-a) : Nat) : Int))
    (odd : ∀ z : Int, z % 2 = 1 → D ≤ (P - z*((2^(200-a) : Nat) : Int)).natAbs) : Far q D P := by
  intro i _
  obtain ⟨M, E, em, m24, -, m23⟩ := mid_spec i
  have e : mid i*2^(q+50) = (2*M+1)*2^(E+(q+50)) := by rw [em, Nat.pow_add 2 E, Nat.mul_assoc]
  rw [e]
  rcases Nat.lt_trichotomy (E+(q+50)) (200-a) with lt | eq | gt
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt lt
    have : 2*((2*M+1)*2^(E+(q+50))) ≤ (2^25-1)*2^(200-a) := by
      rw [ht, Nat.pow_succ 2 (E+(q+50)+t), Nat.pow_add 2 (E+(q+50)) t]
      have := Nat.mul_le_mul (show 2*M+1 ≤ 2^25-1 by omega)
        (Nat.le_mul_of_pos_right (2^(E+(q+50))) (Nat.pow_pos (n := t) (show 0 < 2 by decide)))
      omega
    generalize (2*M+1)*2^(E+(q+50)) = A at *
    generalize 2^(200-a) = H at *
    omega
  · rw [eq]
    have := odd (2*M+1) (by omega)
    rwa [show ((((2*M+1)*2^(200-a) : Nat)) : Int) = (2*(M:Int)+1)*((2^(200-a) : Nat) : Int) by
      rw [Int.natCast_mul]; rfl]
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt gt
    have big : 2^23 ≤ M := by omega
    have : (2^25+2)*2^(200-a) ≤ (2*M+1)*2^(E+(q+50)) := by
      have k := Nat.mul_le_mul (show 2^24+1 ≤ 2*M+1 by omega)
        (Nat.le_mul_of_pos_right (2^(200-a)) (Nat.pow_pos (n := t) (show 0 < 2 by decide)))
      rw [ht, Nat.pow_succ 2 (200-a+t), Nat.pow_add 2 (200-a) t, ← Nat.mul_assoc]
      omega
    generalize (2*M+1)*2^(E+(q+50)) = A at *
    generalize 2^(200-a) = H at *
    omega

/-- A result below `2^-125`: the midpoints near it are the odd multiples of `2^-150`. -/
theorem far_low (small : 2*D ≤ 2^(q+50)) (low : 0 ≤ P) (high : P ≤ ((2^25*2^(q+50) : Nat) : Int))
    (odd : ∀ z : Int, z % 2 = 1 → D ≤ (P - z*((2^(q+50) : Nat) : Int)).natAbs) : Far q D P := by
  intro i _
  by_cases h : i < 2^24
  · have e : mid i = 2*i+1 := by
      unfold mid
      rcases Nat.lt_or_ge (i+1) (2^24) with l | l
      · rw [value_low (by omega), value_low (by omega)]; omega
      · rw [show i = 2^24-1 by omega]; decide +kernel
    have := odd (2*i+1) (by omega)
    rwa [e, show ((((2*i+1)*2^(q+50) : Nat)) : Int) = (2*(i:Int)+1)*((2^(q+50) : Nat) : Int) by
      rw [Int.natCast_mul]; rfl]
  · have m := mid_mono (show 2^24 ≤ i by omega)
    have e : mid (2^24) = 2^25+2 := by decide +kernel
    have := Nat.mul_le_mul_right (2^(q+50)) (e ▸ m)
    generalize mid i*2^(q+50) = A at *
    generalize 2^(q+50) = H at *
    omega

/-- Rounding a number close to `P` gives the word on the right side of every midpoint. -/
theorem right_of_far (far : Far q D P) (hy : y.toNat = round F (2^s) V)
    (near : (((V*2^(51+q) : Nat) : Int) - P*((2^s : Nat) : Int)).natAbs ≤ E*2^s)
    (room : E + 2^120 < D) : Right P 0 0 q y := by
  have cut := round_correct F (show 0 < 2^s from Nat.pow_pos (by decide)) V
  rw [F_inf] at cut
  refine ⟨by rw [hy]; exact cut.1, fun i hi => ?_⟩
  have c := cut.2 i hi
  rw [← hy] at c
  have f := far i hi
  unfold Above at c
  rw [← Nat.mul_add, show value F.n i + value F.n (i+1) = mid i from rfl] at c
  rw [show q+50+8*0 = q+50 by omega, show 120+8*0+0 = 120 by omega, Nat.pow_zero, Int.natCast_one,
    Int.mul_one]
  have S : 0 < 2^s := Nat.pow_pos (by decide)
  have Q : 0 < 2^(q+50) := Nat.pow_pos (by decide)
  -- Both sides of the comparison, times `2^(q+50)`.
  have l : 2^s*mid i*2^(q+50) = mid i*2^(q+50)*2^s := by
    rw [Nat.mul_assoc, Nat.mul_comm (2^s)]
  have r : 2*V*2^(q+50) = V*2^(51+q) := by
    rw [show 51+q = q+50+1 by omega, Nat.pow_succ 2 (q+50)]
    generalize 2^(q+50) = H
    grind
  have c' : i < y.toNat ↔ mid i*2^(q+50)*2^s < V*2^(51+q) ∨
      (mid i*2^(q+50)*2^s = V*2^(51+q) ∧ i % 2 = 1) := by
    rw [c, ← l, ← r, Nat.mul_lt_mul_right Q, Nat.mul_left_inj (by omega)]
  clear c l r cut far hy
  generalize mid i*2^(q+50) = A at *
  generalize V*2^(51+q) = V at *
  have key (n m : Int) (h : n ≤ m) : n*((2^s : Nat) : Int) ≤ m*((2^s : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  generalize 2^120 = t at *
  by_cases side : (A:Int) + D ≤ P
  · left
    have := key _ _ (show (A:Int) + (E+1) ≤ P by omega)
    rw [Int.add_mul, Int.add_mul, Int.one_mul] at this
    refine ⟨c'.mpr (.inl ?_), by omega⟩
    have e : ((A*2^s : Nat) : Int) = (A:Int)*((2^s : Nat) : Int) := Int.natCast_mul _ _
    have e' : ((E*2^s : Nat) : Int) = (E:Int)*((2^s : Nat) : Int) := Int.natCast_mul _ _
    omega
  · right
    have := key _ _ (show P + (E+1) ≤ (A:Int) by omega)
    rw [Int.add_mul, Int.add_mul, Int.one_mul] at this
    have e : ((A*2^s : Nat) : Int) = (A:Int)*((2^s : Nat) : Int) := Int.natCast_mul _ _
    have e' : ((E*2^s : Nat) : Int) = (E:Int)*((2^s : Nat) : Int) := Int.natCast_mul _ _
    refine ⟨Nat.le_of_not_lt fun h => ?_, by omega⟩
    have := c'.mp h
    omega

/-- Two numbers close to `P` round to the same word. -/
theorem same_of_far (far : Far q D P) {V W : Nat}
    (hv : (((V*2^(51+q) : Nat) : Int) - P).natAbs < D)
    (hw : (((W*2^(51+q) : Nat) : Int) - P).natAbs < D) : round F 1 V = round F 1 W := by
  refine LogTools.round_same fun i hi => ?_
  have f := far i hi
  have Q : 0 < 2^(q+50) := Nat.pow_pos (by decide)
  have r (V : Nat) : V*2^(51+q) = 2*V*2^(q+50) := by
    rw [show 51+q = q+50+1 by omega, Nat.pow_succ 2 (q+50)]
    generalize 2^(q+50) = H
    grind
  rw [r] at hv hw
  have cut (a b : Nat) : a < b ↔ a*2^(q+50) < b*2^(q+50) := (Nat.mul_lt_mul_right Q).symm
  rw [cut (mid i), cut (mid i), cut (2*V), cut (2*W)]
  generalize 2*V*2^(q+50) = V at *
  generalize 2*W*2^(q+50) = W at *
  generalize mid i*2^(q+50) = A at *
  omega

end AsIf.Cauchy
