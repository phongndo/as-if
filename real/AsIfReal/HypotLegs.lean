import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The divisor search in `tests/oracle/norm_cells.cpp`. Work in units of
the narrow midpoint scale. One input is an integer `X`, the other is
`n / 2^d` with odd numerator. The reduction starts from this representation
and the real preimage window. It does not assume an order on the two legs.
-/

namespace AsIfReal.HypotLegs

noncomputable def total (X n d : ℕ) : ℝ := (X:ℝ)^2 + ((n:ℝ) / 2^d)^2

/-- Integer nearest the square of the distinguished leg. The convention at
halves is immaterial inside the window. -/
def area (n d : ℕ) := (n^2 + 4^d / 2) / 4^d

def gap (n d : ℕ) :=
  let r := n^2 % 4^d
  min r (4^d - r)

variable {p X k n d : ℕ}

private theorem separated {a b : ℝ} (pos : 0 ≤ a) (h : a + 1 ≤ b) :
    a^2 + 1 ≤ b^2 := by
  nlinarith [mul_self_le_mul_self (show 0 ≤ a+1 by linarith) h]

/-- The representability condition matters. A tiny second leg would
otherwise allow `X = k`, for example `n = 1` and `d = 2`. -/
theorem leg_bounds (hk : 2^p < k) (hn : n < 2^p) (odd : k % 2 = 1)
    (fits : 2^p ≤ X → X % 2 = 0)
    (hit : |total X n d - (k:ℝ)^2| < 3/32) : 0 < X ∧ X < k := by
  unfold total at hit
  obtain ⟨l, h⟩ := abs_lt.mp hit
  constructor
  · by_contra bad
    have y : (n:ℝ) / 2^d ≤ n := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have big : (n:ℝ) + 1 ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
    have step : (n:ℝ) / 2^d + 1 ≤ k := by linarith
    have bound := separated (by positivity) step
    rw [show X = 0 by omega, Nat.cast_zero] at l
    linarith
  · by_contra bad
    have even := fits (by omega)
    have big : (k:ℝ) + 1 ≤ X := by exact_mod_cast (show k + 1 ≤ X by omega)
    linarith [separated (by positivity) big, sq_nonneg ((n:ℝ) / 2^d)]

/-- Clearing the denominator leaves one integer difference. -/
private theorem residual (hx : X ≤ k) (n d : ℕ) :
    |total X n d - (k:ℝ)^2| * ((4^d : ℕ) : ℝ) =
      |((n^2 : ℕ) : ℝ) - (((k-X)*(k+X)*4^d : ℕ) : ℝ)| := by
  have q : ((2:ℝ)^d)^2 = ((4^d : ℕ) : ℝ) := by
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  calc
    _ = |(total X n d - (k:ℝ)^2) * ((4^d : ℕ) : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < ((4^d : ℕ) : ℝ))]
    _ = _ := by
      congr 1
      rw [total, sub_mul, add_mul, div_pow, q, div_mul_cancel₀ _ (by positivity)]
      push_cast [Nat.cast_sub hx]
      ring

private theorem close (hx : X ≤ k) (hit : |total X n d - (k:ℝ)^2| < 3/32) :
    32*n^2 < 32*((k-X)*(k+X)*4^d) + 3*4^d ∧
    32*((k-X)*(k+X)*4^d) < 32*n^2 + 3*4^d := by
  have bounds (a b q : ℕ) (h : |(a:ℝ) - b| < (3:ℝ)/32 * q) :
      32*a < 32*b + 3*q ∧ 32*b < 32*a + 3*q := by
    obtain ⟨l, r⟩ := abs_lt.mp h
    rw [← Nat.cast_lt (α := ℝ), ← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> linarith only [l, r]
  have h := mul_lt_mul_of_pos_right hit (show (0:ℝ) < ((4^d : ℕ) : ℝ) by positivity)
  rw [residual hx] at h
  exact bounds _ _ _ h

theorem factors (hx : X ≤ k) (hit : |total X n d - (k:ℝ)^2| < 3/32) :
    (k-X)*(k+X) = area n d := by
  obtain ⟨l, r⟩ := close hx hit
  symm
  unfold area
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

/-- A quotient and remainder calculation for the scanner's distance test. -/
private theorem gap_eq (a q : ℕ) (pos : 0 < q) :
    |(a:ℝ) - ((((a + q/2) / q) * q : ℕ) : ℝ)| =
      ((min (a % q) (q - a % q) : ℕ) : ℝ) := by
  have r := Nat.mod_lt a pos
  have e := Nat.div_add_mod a q
  rw [Nat.mul_comm] at e
  by_cases low : a % q + q/2 < q
  · have down : (a + q/2) / q = a/q :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    have le : a/q*q ≤ a := by omega
    have h : ((a/q*q : ℕ) : ℝ) ≤ a := Nat.cast_le.mpr le
    rw [down, min_eq_left (by omega : a % q ≤ q - a % q),
      abs_of_nonneg (sub_nonneg.mpr h), ← Nat.cast_sub le, Nat.cast_inj]
    omega
  · have up : (a + q/2) / q = a/q + 1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.succ_mul]; omega)
        (by rw [Nat.succ_mul, Nat.succ_mul]; omega)
    have le : a ≤ (a/q+1)*q := by rw [Nat.succ_mul]; omega
    have h : (a:ℝ) ≤ (((a/q+1)*q : ℕ) : ℝ) := Nat.cast_le.mpr le
    rw [up, min_eq_right (by omega : q - a % q ≤ a % q),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← Nat.cast_sub le, Nat.cast_inj,
      Nat.succ_mul]
    omega

/-- Exact equivalence of the real window with both integer gap filters
and the divisor product. It includes the closed 1/16 endpoint. -/
theorem window_iff (hx : X ≤ k) (n d : ℕ) :
    (if k^2 < 2^49 then |total X n d - (k:ℝ)^2| < 3/32
     else |total X n d - (k:ℝ)^2| ≤ 1/16) ↔
    (k-X)*(k+X) = area n d ∧ 32 * gap n d < 3 * 4^d ∧
      (2^49 ≤ k^2 → 16 * gap n d ≤ 4^d) := by
  have tests (he : (k-X)*(k+X) = area n d) :
      (|total X n d - (k:ℝ)^2| < 3/32 ↔ 32 * gap n d < 3 * 4^d) ∧
      (|total X n d - (k:ℝ)^2| ≤ 1/16 ↔ 16 * gap n d ≤ 4^d) := by
    have eq := residual hx n d
    rw [he, area, gap_eq (n^2) (4^d) (by positivity)] at eq
    have pos : (0:ℝ) < ((4^d : ℕ) : ℝ) := by positivity
    change |total X n d - (k:ℝ)^2| * ((4^d : ℕ) : ℝ) = (gap n d : ℝ) at eq
    constructor
    · rw [← mul_lt_mul_iff_left₀ pos, eq, ← Nat.cast_lt (α := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith only [h]
    · rw [← mul_le_mul_iff_left₀ pos, eq, ← Nat.cast_le (α := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith only [h]
  split
  · rename_i low
    constructor
    · intro hit
      have he := factors hx hit
      exact ⟨he, (tests he).1.mp hit, fun ge => False.elim (low.not_ge ge)⟩
    · exact fun h => (tests h.1).1.mpr h.2.1
  · rename_i high
    constructor
    · intro hit
      have strict := hit.trans_lt (show (1:ℝ)/16 < 3/32 by norm_num)
      have he := factors hx strict
      exact ⟨he, (tests he).1.mp strict, fun _ => (tests he).2.mp hit⟩
    · exact fun h => (tests h.1).2.mpr (h.2.2 (not_lt.mp high))

private theorem lower {t : ℕ} (h : X+t ≤ k) :
    2*t*k ≤ (k-X)*(k+X) + t^2 := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show X+t+w-X = t+w by omega]
  refine (Nat.le_add_right _ (2*w*X+w^2)).trans_eq ?_
  ring

/-- The bound gives the `p/2` denominator classes used by the search.
It requires no upper bound on `k`. Oddness of `n` makes the denominator reduced. -/
theorem reduction (hk : 2^p < k) (hn : n < 2^p) (odd : n % 2 = 1)
    (hx : X < k) (hit : |total X n d - (k:ℝ)^2| < 3/32) :
    2*d+1 < p ∧ d ≠ 1 ∧ 2 * 2^p < area n d ∧
    (k-X)*(k+X) = area n d ∧ (total X n d = (k:ℝ)^2 ↔ d = 0) := by
  obtain ⟨l, r⟩ := close hx.le hit
  have m : 2 * 2^p < (k-X)*(k+X) := by
    have := lower (X := X) (k := k) (t := 1) hx
    omega
  have bound : 2*d+1 < p := by
    have le := Nat.mul_le_mul_right (4^d) (Nat.succ_le_of_lt m)
    rw [Nat.succ_mul] at le
    have small : 2 * 2^p * 4^d < n^2 := by omega
    have big : n^2 < 2^p * 2^p := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hn hn
    have step := small.trans big
    rw [Nat.mul_comm 2 (2^p), Nat.mul_assoc] at step
    have short := Nat.lt_of_mul_lt_mul_left step
    rw [show 4 = 2^2 from rfl, ← pow_mul, ← pow_succ'] at short
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp short
  have odd2 : n^2 % 2 = 1 := by rw [sq, Nat.mul_mod, odd]
  have no : d ≠ 1 := by
    rintro rfl
    simp only [pow_one] at l r
    omega
  have he := factors hx.le hit
  refine ⟨bound, no, he ▸ m, he, ?_⟩
  have tie : total X n d = (k:ℝ)^2 ↔ n^2 = (k-X)*(k+X)*4^d := by
    have t := residual hx.le n d
    rw [← sub_eq_zero, ← abs_eq_zero, ← mul_eq_zero_iff_right
      (show (((4^d : ℕ) : ℝ)) ≠ 0 by positivity), t, abs_eq_zero, sub_eq_zero, Nat.cast_inj]
  rw [tie]
  cases d with
  | zero => rw [he]; simp [area]
  | succ j => rw [pow_succ 4 j, ← Nat.mul_assoc ((k-X)*(k+X))]; omega

/-- A difference of squares cannot be 2 modulo 4. This rejection
can happen before enumerating any divisor pairs. -/
theorem area_mod (hx : X ≤ k) (hit : |total X n d - (k:ℝ)^2| < 3/32) :
    area n d % 4 ≠ 2 := by
  have parity : ∀ a b : Fin 4, a.val % 2 = b.val % 2 → (a.val * b.val) % 4 ≠ 2 := by decide
  rw [← factors hx hit, Nat.mul_mod]
  exact parity ⟨_, Nat.mod_lt (k-X) (by decide)⟩ ⟨_, Nat.mod_lt (k+X) (by decide)⟩
    (by dsimp only; omega)

/-- One ordered positive divisor pair gives at most one row. The congruence
checks both that the half-sums are integral and that the midpoint is odd. -/
theorem reconstruct {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (0 < X ∧ X < k ∧ k % 2 = 1 ∧ k-X = a ∧ k+X = b) ↔
      (a+b) % 4 = 2 ∧ k = (a+b) / 2 ∧ X = (b-a) / 2 := by omega

/-- In the last denominator class of an even precision, the only possible
smaller divisor is 1. This is the shortcut used for `p = 24, d = 11`. -/
theorem last_class (last : p = 2*d + 2) (hk : 2^p < k) (hn : n < 2^p)
    (hx : X < k) (hit : |total X n d - (k:ℝ)^2| < 3/32) :
    X+1 = k ∧ k = (area n d + 1) / 2 := by
  have width : 2^p = 4 * 4^d := by rw [last, pow_add, pow_mul, Nat.mul_comm]; rfl
  have small : area n d < 4 * 2^p := by
    unfold area
    apply (Nat.div_lt_iff_lt_mul (show 0 < 4^d by positivity)).mpr
    rw [show 4 * 2^p * 4^d = (2^p)^2 by rw [width]; ring, sq n, sq (2^p)]
    have l := Nat.mul_le_mul_left n hn.le
    have h := Nat.mul_le_mul_right (2^p) (show n+1 ≤ 2^p from hn)
    rw [Nat.succ_mul] at h
    omega
  have eq := factors hx.le hit
  have step : X+1 = k := by
    by_contra ne
    have := lower (show X+2 ≤ k by omega)
    omega
  rw [show k-X = 1 by omega, Nat.one_mul] at eq
  exact ⟨step, by omega⟩

/-- Binary32 specialization with the parity check on the integral leg.
No separate positivity or strict upper bound on that leg is needed. -/
theorem binary32 (hk : 2^24 < k) (ok : k % 2 = 1) (hn : n < 2^24) (odd : n % 2 = 1)
    (fits : 2^24 ≤ X → X % 2 = 0) (hit : |total X n d - (k:ℝ)^2| < 3/32) :
    0 < X ∧ X < k ∧ d ≤ 11 ∧ d ≠ 1 ∧ 2 * 2^24 < area n d ∧
    (k-X)*(k+X) = area n d ∧ (total X n d = (k:ℝ)^2 ↔ d = 0) := by
  obtain ⟨pos, hx⟩ := leg_bounds hk hn ok fits hit
  obtain ⟨bound, no, rest⟩ := reduction hk hn odd hx hit
  exact ⟨pos, hx, by omega, no, rest⟩

end AsIfReal.HypotLegs
