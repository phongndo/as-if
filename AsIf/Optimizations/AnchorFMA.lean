import AsIf.Optimizations.Anchor
import AsIf.Float.IEEE754

/-!
Nearest-even serial sums of squares. Each input is a finite interchange
word of either sign, including zeros and subnormals. Accumulators have
a clear sign bit and may reach +∞. A separate lemma treats initial −0.
We compare result words only. The product is exact. Flags and traps
are outside these claims.
-/

namespace AsIf.Optimizations.AnchorFMA

open Format
open Grid (value round_correct)
open Anchor (step delta summary)

variable {f : Format} {x i e j : Nat} {xs : List Nat}

/-- Exact numerator of the increment, in squared least-subnormal units. -/
def square (f : Format) (x : Nat) : Nat := value f.n (x % f.sign) ^ 2

private theorem read_square (hx : x % f.sign < f.inf) :
    (Fused.read f x).mul (Fused.read f x) = .finite (square f x) false := by
  cases s : decide (f.sign ≤ x) <;>
    simp [Fused.read, Nat.not_lt.mpr (Nat.le_of_lt hx), Nat.ne_of_lt hx, s,
      Fused.Exact.mul, square, Nat.pow_two, Int.neg_mul_neg]

private theorem scale_pos (f : Format) : 0 < 2 ^ f.q := Nat.pow_pos (by decide)

/-- An exact square is nonnegative even for −0. An overflowed accumulator
remains +∞, so the equality can be iterated past an overflow. -/
theorem fma_eq_step (nan : Nat) (hx : x % f.sign < f.inf) (hi : i ≤ f.inf) :
    IEEE754.fma f .rn nan x x i = step f (2 ^ f.q) i (square f x) := by
  have read := Fused.read_pack false (Nat.lt_of_le_of_lt hi f.room)
  change Fused.read f i = _ at read
  rw [ite_eq_right (Nat.not_lt.mpr hi)] at read
  simp only [IEEE754.fma, Bool.false_eq_true, ↓reduceIte, read_square hx, read]
  by_cases inf : i = f.inf
  · subst i
    have lo := Anchor.step_ge (f := f) (z := square f x) (scale_pos f) (Nat.le_refl f.inf)
    have hi' : step f (2 ^ f.q) f.inf (square f x) ≤ f.inf := (round_correct f (scale_pos f) _).1
    rw [Nat.le_antisymm hi' lo, ite_eq_left rfl]
    rfl
  · have nonneg (a : Nat) : Fused.negative (↑a) false = false := by simp [Fused.negative]
    simp only [inf, ↓reduceIte, Fused.Exact.scale, IEEE754.addExact, ← Int.natCast_mul,
      ← Int.natCast_add, nonneg, Bool.and_self, Bool.or_self, ite_self, IEEE754.writeMode,
      IEEE754.roundMag, Int.natAbs_natCast]
    rw [Nat.mul_comm (value f.n i), Nat.add_comm]
    rfl

/-- With an initial −0, the first square produces the same word as
with +0, even when that square is zero. An empty fold retains its seed. -/
theorem fma_neg_zero (nan : Nat) (hx : x % f.sign < f.inf) :
    IEEE754.fma f .rn nan x x f.sign = IEEE754.fma f .rn nan x x 0 := by
  have neg : Fused.read f f.sign = .finite 0 true := by
    simp [Fused.read, Nat.ne_of_lt f.pos, value]
  have pos : Fused.read f 0 = .finite 0 false := by
    simp [Fused.read, Nat.ne_of_lt f.pos, Nat.not_le.mpr (Nat.lt_trans f.pos f.room), value]
  simp only [IEEE754.fma, Bool.false_eq_true, ↓reduceIte, read_square hx, neg, pos,
    Fused.Exact.scale, IEEE754.addExact]
  simp [Fused.negative, Int.not_lt.mpr (Int.natCast_nonneg (square f x))]

/-- No bounds on intermediate rounded results are required. -/
theorem fold_eq_steps (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf) (hi : i ≤ f.inf) :
    xs.foldl (fun a x => IEEE754.fma f .rn nan x x a) i =
      (xs.map (square f)).foldl (step f (2 ^ f.q)) i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp hx
    rw [List.foldl_cons, fma_eq_step nan head hi, List.map_cons, List.foldl_cons]
    exact ih tail (round_correct f (scale_pos f) _).1

/-- An initial −0 may be replaced by +0 on any nonempty fold. -/
theorem fold_neg_zero (nan : Nat) (hx : x % f.sign < f.inf) (xs : List Nat) :
    (x :: xs).foldl (fun a x => IEEE754.fma f .rn nan x x a) f.sign =
      (x :: xs).foldl (fun a x => IEEE754.fma f .rn nan x x a) 0 := by
  rw [List.foldl_cons, fma_neg_zero nan hx, List.foldl_cons]

/-- Both probes can be evaluated directly as FMA words. Integer
subtraction uses the positive infinity code for any overflow. -/
theorem summary_eq_fma (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) :
    summary f (2 ^ f.q) (f.n * e) (xs.map (square f)) =
      (xs.map fun x => Anchor.Offsets.mk
        (IEEE754.fma f .rn nan x x (f.n * e) - f.n * e)
        (IEEE754.fma f .rn nan x x (f.n * e + 1) - (f.n * e + 1))).foldr
          Anchor.Offsets.append ⟨0, 0⟩ := by
  rw [summary, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x mem
  have := f.precision
  rw [fma_eq_step nan (hx x mem) (by omega), fma_eq_step nan (hx x mem) (by omega)]
  rfl

/-- A single check on the ordered two-probe summary certifies the FMA fold. -/
theorem fold_of_summary (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf)
    (fit : (summary f (2 ^ f.q) (f.n * e) (xs.map (square f))).advance j < f.n) :
    xs.foldl (fun a x => IEEE754.fma f .rn nan x x a) (f.n * e + j) =
      f.n * e + (summary f (2 ^ f.q) (f.n * e) (xs.map (square f))).advance j := by
  have hj := Nat.lt_of_le_of_lt (Anchor.Offsets.le_advance _ _) fit
  rw [fold_eq_steps nan hx (by omega), Anchor.fold_of_summary (scale_pos f) hf fit]

/-- The summary accepts exactly the FMA folds ending in the starting binade. -/
theorem summary_fits_iff (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) (hj : j < f.n) :
    (summary f (2 ^ f.q) (f.n * e) (xs.map (square f))).advance j < f.n ↔
      xs.foldl (fun a x => IEEE754.fma f .rn nan x x a) (f.n * e + j) < f.n * e + f.n := by
  rw [fold_eq_steps nan hx (by omega), Anchor.summary_fits_iff (scale_pos f) hf hj]

/-! ### One probe when the scaled spacing is a square -/

private theorem square_mod_two (m : Nat) : m ^ 2 % 2 = m % 2 := by
  rw [Nat.pow_two, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> decide

/-- Removing every factor of two from twice a square leaves an odd
square. The number of removed factors is odd. -/
theorem odd_factor {n m k : Nat} (odd : n % 2 = 1) (h : 2 * m ^ 2 = n * 2 ^ k) :
    k % 2 = 1 ∧ ∃ r : Nat, r % 2 = 1 ∧ n = r ^ 2 := by
  induction k using Nat.strongRecOn generalizing m with
  | ind k ih =>
    match k with
    | 0 =>
      rw [Nat.pow_zero, Nat.mul_one] at h
      omega
    | 1 =>
      rw [Nat.pow_one] at h
      have eq : n = m ^ 2 := by omega
      rw [eq, square_mod_two] at odd
      exact ⟨rfl, m, odd, eq⟩
    | k + 2 =>
      rw [Nat.pow_add, ← Nat.mul_assoc] at h
      have even : 2 ∣ m := by
        apply Nat.dvd_of_mod_eq_zero
        rw [← square_mod_two]
        omega
      obtain ⟨a, rfl⟩ := even
      rw [Nat.mul_pow] at h
      obtain ⟨hk, sq⟩ := @ih k (by omega) a (by omega)
      exact ⟨by omega, sq⟩

/-- A square never hits a translated cut in a binade with an even
spacing exponent on the product grid. -/
theorem no_halfway (even : (f.q + (e - 1)) % 2 = 0) (t x : Nat) :
    t * (2 ^ f.q * 2 ^ (e - 1)) + (t + 1) * (2 ^ f.q * 2 ^ (e - 1)) ≠
      2 * square f x := by
  intro eq
  rw [← Nat.add_mul, ← Nat.pow_add] at eq
  have := (odd_factor (by omega) eq.symm).1
  omega

private theorem advance_eq_first (hf : f.n * e + f.n ≤ f.inf)
    (even : (f.q + (e - 1)) % 2 = 0)
    (fit : j + delta f (2 ^ f.q) (f.n * e) (square f x) < f.n ∨
      (Anchor.probe f (2 ^ f.q) (f.n * e) (square f x)).advance j < f.n) :
    (Anchor.probe f (2 ^ f.q) (f.n * e) (square f x)).advance j =
      j + delta f (2 ^ f.q) (f.n * e) (square f x) := by
  rw [Anchor.Offsets.advance, Anchor.probe_select] at fit ⊢
  -- Only the cut at the smaller displacement is needed. It remains in
  -- the binade even if the other probe would reach the next one.
  let r := min (delta f (2 ^ f.q) (f.n * e) (square f x))
    (delta f (2 ^ f.q) (f.n * e + j % 2) (square f x))
  have hr : j % 2 + r < f.n := by unfold r; omega
  have same : f.n * e + j % 2 + r < step f (2 ^ f.q) (f.n * e + j % 2) (square f x) ↔
      f.n * e + 0 + r < step f (2 ^ f.q) (f.n * e + 0) (square f x) := by
    rw [Anchor.step_cut (scale_pos f) hf hr, Anchor.step_cut (scale_pos f) hf (by omega)]
    simp only [Grid.Above, no_halfway even r x, false_and, or_false]
  rw [Nat.add_zero, Anchor.step_eq_add_delta (scale_pos f) (by omega),
    Anchor.step_eq_add_delta (scale_pos f) (by omega)] at same
  unfold r at same
  omega

/-- A single independent FMA at the binade base, followed by exact
integer subtraction of the base code. -/
def firstDelta (f : Format) (nan e x : Nat) : Nat :=
  IEEE754.fma f .rn nan x x (f.n * e) - f.n * e

/-- On either guard's success the ordered summary is just an ordinary
sum of first-probe displacements. The sum uses unbounded integers. -/
theorem summary_eq_first (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) (even : (f.q + (e - 1)) % 2 = 0)
    (fit : j + (xs.map (firstDelta f nan e)).sum < f.n ∨
      (summary f (2 ^ f.q) (f.n * e) (xs.map (square f))).advance j < f.n) :
    (summary f (2 ^ f.q) (f.n * e) (xs.map (square f))).advance j =
      j + (xs.map (firstDelta f nan e)).sum := by
  induction xs generalizing j with
  | nil => simp [summary, Anchor.Offsets.advance, Anchor.Offsets.select]
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp hx
    simp only [List.map_cons, List.sum_cons, Anchor.summary_cons,
      Anchor.Offsets.advance_append, ← Nat.add_assoc] at fit ⊢
    have head_fit : j + firstDelta f nan e x < f.n ∨
        (Anchor.probe f (2 ^ f.q) (f.n * e) (square f x)).advance j < f.n := by
      rcases fit with h | h
      · exact .inl (by omega)
      · exact .inr (Nat.lt_of_le_of_lt (Anchor.Offsets.le_advance _ _) h)
    have head_eq : (Anchor.probe f (2 ^ f.q) (f.n * e) (square f x)).advance j =
        j + firstDelta f nan e x := by
      rw [firstDelta, fma_eq_step nan head (by omega)] at head_fit ⊢
      exact advance_eq_first hf even head_fit
    rw [head_eq] at fit ⊢
    exact ih tail fit

private theorem binary32_grid (hp : 0 < e) (he : e < 255) (even : e % 2 = 0) :
    binary32.n * e + binary32.n ≤ binary32.inf ∧ (binary32.q + (e - 1)) % 2 = 0 := by
  change 0x800000 * e + 0x800000 ≤ 0x7f800000 ∧ (149 + (e - 1)) % 2 = 0
  omega

/-- For positive even binary32 exponent fields, one FMA per input at
the base and one final range check recover the serial result word. -/
theorem fold_of_first (nan : Nat) (hx : ∀ x ∈ xs, x % binary32.sign < binary32.inf)
    (hp : 0 < e) (he : e < 255) (even : e % 2 = 0)
    (fit : j + (xs.map (firstDelta binary32 nan e)).sum < binary32.n) :
    xs.foldl (fun a x => IEEE754.fma binary32 .rn nan x x a) (binary32.n * e + j) =
      binary32.n * e + j + (xs.map (firstDelta binary32 nan e)).sum := by
  obtain ⟨hf, hs⟩ := binary32_grid hp he even
  have eq := summary_eq_first nan hx hf hs (.inl fit)
  rw [fold_of_summary nan hx hf (by rw [eq]; exact fit), eq, Nat.add_assoc]

/-- The one-probe guard is complete as well as sound. A rejected FMA
fold must leave the binade, possibly by overflowing to +∞. -/
theorem first_fits_iff (nan : Nat) (hx : ∀ x ∈ xs, x % binary32.sign < binary32.inf)
    (hp : 0 < e) (he : e < 255) (even : e % 2 = 0) (hj : j < binary32.n) :
    j + (xs.map (firstDelta binary32 nan e)).sum < binary32.n ↔
      xs.foldl (fun a x => IEEE754.fma binary32 .rn nan x x a) (binary32.n * e + j) <
        binary32.n * e + binary32.n := by
  obtain ⟨hf, hs⟩ := binary32_grid hp he even
  rw [← summary_fits_iff nan hx hf hj]
  constructor
  · intro fit
    rwa [summary_eq_first nan hx hf hs (.inl fit)]
  · intro fit
    rwa [← summary_eq_first nan hx hf hs (.inr fit)]

/-- The even field restriction matters. In the binade of 1, squaring
2⁻¹² gives half a step. The base rounds down but its neighbor rounds up. -/
theorem odd_field :
    firstDelta binary32 0 127 0x39800000 = 0 ∧
    IEEE754.fma binary32 .rn 0 0x39800000 0x39800000 0x3f800001 = 0x3f800002 := by
  decide +kernel

/-- The zero exponent field shares the spacing of field 1.
The same failure occurs here on squaring 2⁻⁷⁵. -/
theorem zero_field :
    firstDelta binary32 0 0 0x1a000000 = 0 ∧
    IEEE754.fma binary32 .rn 0 0x1a000000 0x1a000000 1 = 2 := by
  decide +kernel

end AsIf.Optimizations.AnchorFMA
