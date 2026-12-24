import AsIf.Math64.Parts
import AsIf.Float.Hypot

/-!
The code nearest to the root of a sum of two squares, from a comparison of squares. The root has the
significand `y` for the unit `2^K` if it lies between `y - 1/2` and `y + 1/2` units.
-/

namespace AsIf.Math64.Hypot
open Grid Format Parts Widen
open AsIf.Hypot (AboveSq mag mag_correct midpoint4_lt mag_ge_of_sq_le)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem sq_lt {a b : Nat} : a^2 < b^2 ↔ a < b := Nat.pow_lt_pow_iff_left (by decide)

theorem sq_le {a b : Nat} : a^2 ≤ b^2 ↔ a ≤ b := Nat.pow_le_pow_iff_left (by decide)

/-- `(y - 1/2) * 2^K` is below the root of `S`, or equal to it for an even `y`. -/
def Above (S K y : Nat) : Prop :=
  ((2*y-1)*2^K)^2 < 4*S ∨ (((2*y-1)*2^K)^2 = 4*S ∧ y % 2 = 0)

/-- What a correct `y` satisfies. -/
def Right (S K y : Nat) : Prop := 0 < y ∧ y < 2^54 ∧ Above S K y ∧ ¬ Above S K (y+1)

/-- `value_join` also at the next power of two. -/
theorem value_code {k y : Nat} (lo : k = 0 ∨ 2^52 ≤ y) (hi : y ≤ 2^53) :
    value (2^52) (k * 2^52 + y) = y * 2^k := by
  rcases Nat.lt_or_ge y (2^53) with lt | ge
  · exact value_join lo lt
  · have e : y = 2^53 := by omega
    rw [e, show k * 2^52 + 2^53 = (k+1) * 2^52 + 2^52 by omega,
      value_join (.inr (Nat.le_refl _)) (by decide), Nat.pow_succ']
    omega

/-- A code is the nearest one if the root is above the midpoint before it, and not above the next
midpoint. Codes above that of infinity stand for overflow. -/
theorem mag_of_cuts {S c : Nat} (c0 : 0 < c) (below : AboveSq D.n S (c-1))
    (above : ¬ AboveSq D.n S c) : min c D.inf = mag D S := by
  obtain ⟨le, cut⟩ := mag_correct D S
  rcases Nat.lt_or_ge c D.inf with lt | ge
  · have a := (cut (c-1) (by omega)).mpr below
    have b := (not_congr (cut c lt)).mpr above
    omega
  · have pos : 0 < D.inf := D.pos
    have b : AboveSq D.n S (D.inf - 1) := by
      rcases Nat.eq_or_lt_of_le (show D.inf - 1 ≤ c - 1 by omega) with e | l
      · rw [e]; exact below
      · have := midpoint4_lt D.nt l
        unfold AboveSq at below ⊢
        omega
    have := (cut (D.inf - 1) (by omega)).mpr b
    omega

/-- **The code of the root** from its significand `y` and its unit. -/
theorem mag_code {S K y : Nat} (up : 4*S < (2^54*2^K)^2) (lo : K = 0 ∨ (2^53*2^K)^2 ≤ 4*S)
    (h : Right S K y) : min (K*2^52 + y) D.inf = mag D S := by
  obtain ⟨y0, -, below, above⟩ := h
  have u := Nat.two_pow_pos K
  unfold Above at below above
  rw [show 2*(y+1)-1 = 2*y+1 by omega] at above
  -- The bounds of the significand.
  have y1 : y ≤ 2^53 := by
    have : ((2*y-1)*2^K)^2 < (2^54*2^K)^2 := by omega
    have := Nat.lt_of_mul_lt_mul_right (sq_lt.mp this)
    omega
  have y2 : K = 0 ∨ 2^52 ≤ y := by
    rcases lo with lo | lo
    · exact .inl lo
    · right
      have : (2^53*2^K)^2 ≤ ((2*y+1)*2^K)^2 := by omega
      have := Nat.le_of_mul_le_mul_right (sq_le.mp this) u
      omega
  have v : value (2^52) (K*2^52 + y) = y*2^K := value_code y2 y1
  have even : (K*2^52 + y) % 2 = y % 2 := by omega
  apply mag_of_cuts (by omega)
  · unfold AboveSq midpoint4
    rw [show D.n = 2^52 from rfl, show K*2^52 + y - 1 + 1 = K*2^52 + y by omega, v]
    by_cases first : y = 2^52 ∧ 0 < K
    · -- The code before a power of two has half the unit.
      obtain ⟨e, K0⟩ := first
      obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
      have lo := lo.resolve_left (by omega)
      have w : value (2^52) ((k+1)*2^52 + y - 1) = (2^53-1)*2^k := by
        rw [show (k+1)*2^52 + y - 1 = k*2^52 + (2^53-1) by omega]
        exact value_code (.inr (by decide)) (by decide)
      have small : ((2^53-1)*2^k + y*2^(k+1))^2 < (2^53*2^(k+1))^2 := by
        apply sq_lt.mpr
        rw [e, Nat.pow_succ']
        have := Nat.two_pow_pos k
        omega
      rw [w]
      omega
    · have w : value (2^52) (K*2^52 + y - 1) = (y-1)*2^K := by
        rw [show K*2^52 + y - 1 = K*2^52 + (y-1) by omega]
        exact value_code (by omega) (by omega)
      rw [w, ← Nat.add_mul, show y - 1 + y = 2*y-1 by omega]
      omega
  · unfold AboveSq midpoint4
    rw [show D.n = 2^52 from rfl, v, even]
    by_cases last : y = 2^53
    · have w : value (2^52) (K*2^52 + y + 1) = (2^52+1)*2^(K+1) := by
        rw [show K*2^52 + y + 1 = (K+1)*2^52 + (2^52+1) by omega]
        exact value_code (.inr (by decide)) (by decide)
      have big : ((2*y+1)*2^K)^2 < (y*2^K + (2^52+1)*2^(K+1))^2 := by
        apply sq_lt.mpr
        rw [last, Nat.pow_succ']
        omega
      rw [w]
      omega
    · have w : value (2^52) (K*2^52 + y + 1) = (y+1)*2^K := by
        rw [Nat.add_assoc]
        exact value_code (by omega) (by omega)
      rw [w, ← Nat.add_mul, show y + (y+1) = 2*y+1 by omega]
      omega

/-- The larger number is the result if the exponents differ by 27 or more. -/
theorem mag_far {a B : Nat} (ha : a < D.inf)
    (hB : B = 0 ∨ (0 < Dyadic.shift D.n a ∧ 2^26 * B ≤ 2^52 * 2^Dyadic.shift D.n a)) :
    mag D (value D.n a ^ 2 + B^2) = a := by
  obtain ⟨le, cut⟩ := mag_correct D (value D.n a ^ 2 + B^2)
  have ge := mag_ge_of_sq_le D (Nat.le_of_lt ha) (Nat.le_add_right (value D.n a ^ 2) (B^2))
  suffices h : ¬ AboveSq D.n (value D.n a ^ 2 + B^2) a by
    have := (not_congr (cut a ha)).mpr h
    omega
  have next : value D.n (a+1) = value D.n a + 2^Dyadic.shift D.n a := step D.nt a
  have u := Nat.two_pow_pos (Dyadic.shift D.n a)
  have big : 0 < Dyadic.shift D.n a → 2^52 * 2^Dyadic.shift D.n a ≤ value D.n a := by
    intro s
    rw [Dyadic.fields]
    apply Nat.mul_le_mul_right
    unfold Dyadic.shift at s
    unfold Dyadic.mant
    rw [show D.n = 2^52 from rfl] at s ⊢
    rw [ite_eq_right (by omega)]
    omega
  unfold AboveSq midpoint4
  rw [next]
  generalize value D.n a = A at big ⊢
  generalize Dyadic.shift D.n a = i at hB big u ⊢
  generalize 2^i = U at *
  suffices h : 4*(A^2 + B^2) < (A + (A+U))^2 by omega
  have e : (A + (A+U))^2 = 4*A^2 + 4*(A*U) + U^2 := by
    rw [show A + (A+U) = 2*A + U by omega, Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_comm U (2*A), Nat.mul_mul_mul_comm, Nat.mul_assoc 2 A U]
    omega
  have uu : 0 < U^2 := Nat.pow_pos u
  rw [e, Nat.mul_add]
  rcases hB with rfl | ⟨s, hB⟩
  · omega
  · have sq := sq_le.mpr hB
    rw [Nat.mul_pow, Nat.mul_pow] at sq
    have big := Nat.mul_le_mul_right U (big s)
    rw [Nat.mul_assoc, ← Nat.pow_two] at big
    rw [show (2^26)^2 = 2^52 from rfl, show (2^52)^2 = 2^52*2^52 from rfl, Nat.mul_assoc] at sq
    have sq := Nat.le_of_mul_le_mul_left sq (by decide)
    omega

/-- A comparison with a quotient by `Q` and its rest. -/
theorem compare {s p r Q X : Nat} (hr : r < Q) (hX : 0 < X) :
    (s*(Q*X) < (p*Q + r)*X ↔ s < p ∨ (s = p ∧ r ≠ 0)) ∧
      (s*(Q*X) = (p*Q + r)*X ↔ s = p ∧ r = 0) := by
  rw [← Nat.mul_assoc, Nat.mul_lt_mul_right hX, Nat.mul_right_cancel_iff hX]
  rcases Nat.lt_trichotomy s p with h | h | h
  · have := Nat.mul_le_mul_right Q (show s + 1 ≤ p from h)
    rw [Nat.add_mul] at this
    omega
  · rw [h]; omega
  · have := Nat.mul_le_mul_right Q (show p + 1 ≤ s from h)
    rw [Nat.add_mul] at this
    omega

end AsIf.Math64.Hypot
