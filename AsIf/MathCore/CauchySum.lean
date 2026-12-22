import AsIf.MathCore.CauchyDenom
import AsIf.MathCore.CauchyGrid

/-! The three digits of `cauchy_pdff` against `1/pi` over the exact denominator. -/

namespace AsIf.Cauchy
open MathCore Real32 Model EFT EFT.Lane Alg Tanpi Grid Fused

set_option exponentiation.threshold 700

variable {d0 d1 d2 q1 q2 q3 : W} {T : Rat}

/-- The three words miss `1/pi` by less than `2^-76`. -/
theorem words_near : Within (rv p0 + rv p1 + rv p2 - (invPi:Rat)/2^200) (1/2^76) := by
  rw [p0_val.2.2, p1_val.2, p2_val.2]; constructor <;> decide +kernel

theorem pos_of_mul {x y : Rat} (hy : 0 < y) (h : 0 < x*y) : 0 < x := by
  apply Rat.not_le.mp
  intro le
  have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt hy)
  grind

/-- The second and the third digit are small. -/
theorem digits_order {y : Rat} (y0 : 1/2^31 ≤ y) (h1 : Within (y*rv q1 - rv p0) (319/1000/2^24))
    (h2 : Within (y*rv q2) (1178/1000/2^24)) (h3 : Within (y*rv q3) (66/10/2^48)) :
    32*((val q2).natAbs + (val q3).natAbs) ≤ (val q1).natAbs ∧ val q1 ≠ 0 ∧
      (val q1).natAbs ≤ 2^240 ∧ 0 < rv q1 + rv q2 + rv q3 ∧
      Within (rv q3) (21/2^48*(rv q1 + rv q2 + rv q3)) := by
  rw [p0_val.2.2] at h1
  have yp : 0 < y := by grind
  have low (s t : Rat) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
      0 < rv q1 - 32*(s*rv q2 + t*rv q3) := by
    apply pos_of_mul yp
    unfold Within at *
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> grind
  have a := low 1 1 (.inl rfl) (.inl rfl)
  have b := low 1 (-1) (.inl rfl) (.inr rfl)
  have c := low (-1) 1 (.inr rfl) (.inl rfl)
  have d := low (-1) (-1) (.inr rfl) (.inr rfl)
  have p1 : 0 < rv q1 := by grind
  have up : rv q1 ≤ 2^31 := by
    have := Rat.mul_le_mul_of_nonneg_right y0 (Rat.le_of_lt p1)
    unfold Within at *; grind
  have key : ((32*((val q2).natAbs + (val q3).natAbs) : Nat) : Rat) ≤ ((val q1).natAbs : Nat) ∧
      (((val q1).natAbs : Nat) : Rat) ≤ ((2^240 : Nat) : Rat) := by
    rw [show ((2^240 : Nat) : Rat) = 2^240 by decide +kernel, Rat.natCast_mul, Rat.natCast_add,
      show ((32 : Nat) : Rat) = 32 from rfl]
    unfold rv at a b c d p1 up
    rcases abs_cases (val q1) with e | e <;> rcases abs_cases (val q2) with f | f <;>
      rcases abs_cases (val q3) with g | g <;> rw [e, f, g] <;> constructor <;> grind
  refine ⟨Rat.natCast_le_natCast.mp key.1, fun z => ?_, Rat.natCast_le_natCast.mp key.2, by grind, ?_⟩
  rotate_left
  · have r (s : Rat) (hs : s = 1 ∨ s = -1) : 0 < 21/2^48*(rv q1 + rv q2 + rv q3) - s*rv q3 := by
      apply pos_of_mul yp
      unfold Within at *
      rcases hs with rfl | rfl <;> grind
    have r1 := r 1 (.inl rfl)
    have r2 := r (-1) (.inr rfl)
    constructor <;> grind
  unfold rv at p1
  rw [z] at p1
  exact absurd p1 (by decide +kernel)

/-- The sum of the digits, for a denominator close to `T`. -/
theorem digits_close (f0 : finite d0) (f1 : finite d1) (f2 : finite d2) (lo : 1/2^31 ≤ rv d0)
    (hi : rv d0 ≤ 2^68) (l1 : 1000*2^24*(val d1).natAbs ≤ 2001*(val d0).natAbs)
    (l2 : 2^24*(val d2).natAbs ≤ (val d1).natAbs) (T0 : 0 < T)
    (dev : Within (rv d0 + rv d1 + rv d2 - T) (T*(1/2^66 + 1/2^100))) :
    let q := digits d0 d1 d2
    finite q.1 ∧ finite q.2.1 ∧ finite q.2.2 ∧
      32*((val q.2.1).natAbs + (val q.2.2).natAbs) ≤ (val q.1).natAbs ∧ val q.1 ≠ 0 ∧
      (val q.1).natAbs ≤ 2^240 ∧ 0 < rv q.1 + rv q.2.1 + rv q.2.2 ∧
      Within ((rv q.1 + rv q.2.1 + rv q.2.2)*T - (invPi:Rat)/2^200) (71/2^72) ∧
      Within (rv q.2.2) (21/2^48*(rv q.1 + rv q.2.1 + rv q.2.2)) := by
  have h := digits_near f0 f1 f2 lo hi l1 l2
  dsimp only at h ⊢
  generalize digits d0 d1 d2 = q at *
  obtain ⟨g1, g2, g3, -, n1, n2, n3, n4⟩ := h
  obtain ⟨o1, o2, o3, o4, o5⟩ := digits_order lo n1 n2 n3
  refine ⟨g1, g2, g3, o1, o2, o3, o4, ?_, o5⟩
  have w := words_near
  generalize rv q.1 + rv q.2.1 + rv q.2.2 = S at *
  generalize rv d0 + rv d1 + rv d2 = D at *
  have sum : rv p0 + rv p1 + rv p2 ≤ 3184/10000 := by
    rw [p0_val.2.2, p1_val.2, p2_val.2]; decide +kernel
  have sum0 : 0 ≤ rv p0 + rv p1 + rv p2 := by
    rw [p0_val.2.2, p1_val.2, p2_val.2]; decide +kernel
  generalize rv p0 + rv p1 + rv p2 = p at *
  have e1 := Rat.mul_le_mul_of_nonneg_left dev.1 (Rat.le_of_lt o4)
  have e2 := Rat.mul_le_mul_of_nonneg_left dev.2 (Rat.le_of_lt o4)
  have st : 0 < S*T := Rat.mul_pos o4 T0
  clear dev o1 o2 o3 o5 n1 n2 n3
  unfold Within at *
  constructor <;> grind

end AsIf.Cauchy
