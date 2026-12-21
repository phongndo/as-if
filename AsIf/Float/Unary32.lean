import AsIf.Float.Nearest
import AsIf.Float.Radix

/-!
A binary32 integer normalizer and the affine intervals it uses on the
nonnegative magnitude grid. The exponent field has an offset of 32.
This makes the subnormal case an ordinary unsigned integer equality.
All values are magnitudes in units of 2⁻¹⁴⁹, including the virtual point
immediately beyond the finite range.
-/
namespace AsIf.Unary32
open Grid Format

local notation "H" => (0x800000 : Nat)
abbrev inf : Nat := 0x7f800000
abbrev sign : Nat := 0x80000000
abbrev nan : Nat := 0x7fc00000
abbrev one : Nat := 0x3f800000

structure Parts where
  m : Nat
  e : Nat

def normalize (x : Nat) : Parts :=
  let exp := x / H
  let frac := x % H
  if exp = 0 then
    let k := 23 - frac.log2
    ⟨frac * 2^k, 33 - k⟩
  else ⟨H + frac, exp + 32⟩

/-- One equation covers all positive finite encodings, including subnormals. -/
theorem normalize_spec {x : Nat} (pos : 0 < x) (fin : x < inf) :
    let p := normalize x
    H ≤ p.m ∧ p.m < 2*H ∧ 10 ≤ p.e ∧ p.e ≤ 286 ∧
    value H x * 2^33 = p.m * 2^p.e := by
  unfold inf at fin
  dsimp only [normalize, value, spacing]
  by_cases z : x / H = 0
  · have small : x < H := by omega
    simp only [z, ite_true, Nat.mod_eq_of_lt small, Nat.zero_add, Nat.zero_sub, Nat.pow_zero,
      Nat.mul_one]
    have lx : x.log2 < 23 := (Nat.log2_lt (by omega)).mpr small
    have low := Nat.mul_le_mul_right (2^(23-x.log2)) (Nat.log2_self_le (by omega : x ≠ 0))
    have high := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := x))
      (Nat.pow_pos (n := 23-x.log2) (by decide : 0 < 2))
    rw [← Nat.pow_add, show x.log2 + (23-x.log2) = 23 by omega] at low
    rw [← Nat.pow_add, show x.log2+1 + (23-x.log2) = 24 by omega] at high
    refine ⟨low, high, by omega, by omega, ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_add, show 23-x.log2+(33-(23-x.log2)) = 33 by omega]
  · simp only [z, ite_false]
    have := Nat.mod_lt x (by decide : 0 < H)
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_add, show x/H - 1 + 33 = x/H + 32 by omega]

/-- Represent a code as an exponent base plus a significand. At base 0
the spacing also covers the whole subnormal region. -/
theorem cell {j q : Nat} (lo : j = 0 ∨ H ≤ q) (hi : q < 2*H) :
    value H (j*H+q) = q*2^j ∧ spacing H (j*H+q) = 2^j := by
  by_cases small : q < H
  · have z := lo.resolve_right (by omega)
    subst j
    simp [value, spacing, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
  · have e : (j*H+q)/H = j+1 := by omega
    have m : H + (j*H+q)%H = q := by omega
    simp only [value, spacing, e, Nat.succ_ne_zero, ite_false, m, Nat.add_sub_cancel,
      and_self]

theorem endpoints {j q : Nat} (lo : j = 0 ∨ H ≤ q) (hi : q < 2*H) :
    value H (j*H+q) = q*2^j ∧
    value H (j*H+q+1) = (q+1)*2^j := by
  have ⟨v, s⟩ := cell lo hi
  exact ⟨v, by rw [step (by decide), v, s, Nat.succ_mul]⟩

theorem upper_edge (j : Nat) :
    value H (j*H+2*H) = 2*H*2^j := by
  have h := endpoints (j := j) (q := 2*H-1) (by right; decide) (by decide)
  rw [Nat.add_assoc] at h
  exact h.2

end AsIf.Unary32
