import AsIf.Float.Grid
import AsIf.Float.EFT

/-!
Measure a nonnegative grid index by summing its preceding steps with each
step capped at `u` integer units. Beyond a chosen grid spacing this measure
grows linearly in the index. The lower midpoint cut for a rounded sum
bounds the excess over the two input measures by half of `u`.
-/

namespace AsIf.Optimizations.CappedGrid
open Grid

/-- Sum of `min u (spacing n k)` over `0 ≤ k < i`. -/
def cap (n u : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cap n u i + min u (spacing n i)

theorem cap_le_value {n : Nat} (hn : 0 < n) (u i : Nat) :
    cap n u i ≤ value n i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [cap, step hn]
    exact Nat.add_le_add ih (Nat.min_le_right _ _)

/-- The fraction retained by capping is nonincreasing in the step size.
Cross multiplication keeps the comparison in integer units. -/
private theorem ratio (u : Nat) {x y : Nat} (h : x ≤ y) :
    x * min u y ≤ min u x * y := by
  rcases Nat.le_total u x with hu | hu
  · rw [Nat.min_eq_left hu, Nat.min_eq_left (Nat.le_trans hu h), Nat.mul_comm x]
    exact Nat.mul_le_mul_left u h
  · rw [Nat.min_eq_right hu]
    exact Nat.mul_le_mul_left x (Nat.min_le_right _ _)

/-- If `b ≤ a`, each step before `b` retains at least the fraction at `a`. -/
private theorem prefix_bound {n a b : Nat} (hn : 0 < n) (u : Nat) (hba : b ≤ a) :
    min u (spacing n a) * value n b ≤ spacing n a * cap n u b := by
  induction b with
  | zero => simp [value, cap]
  | succ b ih =>
    have h : b ≤ a := by omega
    rw [cap, step hn, Nat.mul_add, Nat.mul_add]
    apply Nat.add_le_add (ih h)
    rw [Nat.mul_comm, Nat.mul_comm (spacing n a)]
    exact ratio u (EFT.spacing_mono h)

theorem cap_eq_value {n : Nat} (hn : 0 < n) (l : Nat) :
    cap n (spacing n l) l = value n l := by
  apply Nat.le_antisymm (cap_le_value hn _ _)
  apply Nat.le_of_mul_le_mul_left _ (spacing_pos n l)
  simpa using prefix_bound hn (spacing n l) (Nat.le_refl l)

theorem cap_linear {n l h : Nat} (hn : 0 < n) (hlh : l ≤ h) :
    cap n (spacing n l) h = value n l + (h - l) * spacing n l := by
  induction hlh with
  | refl => simp [cap_eq_value hn]
  | step hle ih =>
    rw [cap, ih, Nat.min_eq_left (EFT.spacing_mono hle), Nat.succ_sub hle,
      Nat.succ_mul, Nat.add_assoc]

/-- From `a` onwards each step retains at most the fraction at `a`.
Keep both starting terms to avoid truncated subtraction. -/
private theorem interval_bound {n a i : Nat} (hn : 0 < n) (u : Nat) (hai : a ≤ i) :
    spacing n a * cap n u i + min u (spacing n a) * value n a ≤
      spacing n a * cap n u a + min u (spacing n a) * value n i := by
  induction hai with
  | refl => exact Nat.le_refl _
  | step hle ih =>
    rw [cap, step hn, Nat.mul_add, Nat.mul_add, Nat.add_right_comm, ← Nat.add_assoc]
    exact Nat.add_le_add ih (ratio u (EFT.spacing_mono hle))

private theorem cap_add_ordered {n a b t : Nat} (hn : 0 < n) (u : Nat)
    (hba : b ≤ a) (hat : a ≤ t)
    (hmid : 0 < t → value n (t - 1) + value n t ≤ 2 * (value n a + value n b)) :
    2 * cap n u t ≤ 2 * cap n u a + 2 * cap n u b + u := by
  by_cases heq : a = t
  · subst t
    omega
  have ht : 0 < t := by omega
  -- Bound both sides of the final step at the common scale of index a.
  have pair : cap n u (t - 1) + cap n u t ≤ 2 * cap n u a + 2 * cap n u b := by
    have left := interval_bound hn u (show a ≤ t - 1 by omega)
    have right := interval_bound hn u hat
    have small := prefix_bound hn u hba
    have cut := Nat.mul_le_mul_left (min u (spacing n a)) (hmid ht)
    rw [Nat.mul_add, Nat.mul_left_comm _ 2, Nat.mul_add (min u (spacing n a))] at cut
    apply Nat.le_of_mul_le_mul_left _ (spacing_pos n a)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ 2, Nat.mul_left_comm _ 2]
    omega
  have last : cap n u t ≤ cap n u (t - 1) + u := by
    conv => lhs; rw [← Nat.sub_add_cancel ht, cap]
    exact Nat.add_le_add_left (Nat.min_le_left _ _) _
  omega

/-- A nonnegative sum that reaches the lower midpoint of index `t` can
gain at most half of `u` in capped units. Either tie choice is allowed.
Only the lower cut and the bound on the two input indices are required. -/
theorem cap_add {n a b t : Nat} (hn : 0 < n) (u : Nat) (ht : max a b ≤ t)
    (hmid : 0 < t → value n (t - 1) + value n t ≤ 2 * (value n a + value n b)) :
    2 * cap n u t ≤ 2 * cap n u a + 2 * cap n u b + u := by
  rcases Nat.le_total b a with hba | hab
  · exact cap_add_ordered hn u hba (by omega) hmid
  · rw [Nat.add_comm (2 * cap n u a)]
    apply cap_add_ordered hn u hab (by omega)
    rw [Nat.add_comm (value n b)]
    exact hmid

end AsIf.Optimizations.CappedGrid
