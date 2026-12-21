import AsIf.Optimizations.AnchorFMA
import AsIf.Optimizations.AnchorTie

/-!
Nearest-even probes for exact squares with a power-of-two denominator.
When a square falls halfway between consecutive codes, the displacement
from the even anchor is a multiple of four and the displacement from the
odd anchor is one larger. As in `AnchorTie`, the binade has an even number
of fraction patterns and only the first probe must stay inside it.
-/
namespace AsIf.Optimizations.AnchorSquare

open Anchor

variable {m n k : Nat}

private theorem square_mod_two (m : Nat) : m ^ 2 % 2 = m % 2 := by
  rw [Nat.pow_two, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> decide

theorem odd_square_mod_eight (odd : m % 2 = 1) : m ^ 2 % 8 = 1 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- Removing every factor of two from twice a square leaves an odd
square. The number of removed factors is odd. -/
theorem odd_factor (odd : n % 2 = 1) (h : 2 * m ^ 2 = n * 2 ^ k) :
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

/-- A square halfway between two multiples of a power of two has
a lower quotient divisible by four. -/
theorem halfway_mod_four (tie : 2 * (m ^ 2 % 2 ^ k) = 2 ^ k) :
    m ^ 2 / 2 ^ k % 4 = 0 := by
  have h : 2 * m ^ 2 = (2 * (m ^ 2 / 2 ^ k) + 1) * 2 ^ k := by
    have := Nat.div_add_mod' (m ^ 2) (2 ^ k)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  obtain ⟨_, r, odd, eq⟩ := odd_factor (by omega) h
  have := odd_square_mod_eight odd
  omega

variable {f : Format} {q D e z x : Nat}

/-- At a square tie on a power-of-two grid the even probe rounds down. -/
def Shape (p : Offsets) : Prop :=
  p.even ≠ p.odd → p.odd = p.even + 1 ∧ p.even % 4 = 0

theorem probe_shape (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f (2 ^ q) (f.n * e) (m ^ 2) < f.n * e + f.n) :
    Shape (probe f (2 ^ q) (f.n * e) (m ^ 2)) := by
  intro ne
  have tie := (AnchorTie.probe_ne_iff (Nat.two_pow_pos q) hf hn fit).mp ne
  rw [AnchorTie.probe_formula (Nat.two_pow_pos q) hf hn fit]
  rw [← Nat.pow_add] at tie ⊢
  have := halfway_mod_four tie
  simp only [AnchorTie.displacement]
  split <;> split <;> omega

/-- Specialize the integer result to the exact product numerator used by
`AnchorFMA.fma_eq_step` for finite inputs of either sign. -/
theorem square_shape (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f (2 ^ f.q) (f.n * e) (AnchorFMA.square f x) < f.n * e + f.n) :
    Shape (probe f (2 ^ f.q) (f.n * e) (AnchorFMA.square f x)) :=
  probe_shape hf hn fit

/-- A tie can be detected from the low bits of the displacements alone.
This test works for arbitrary nonnegative increments. -/
theorem probe_ne_iff_parity (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f D (f.n * e) z < f.n * e + f.n) :
    (probe f D (f.n * e) z).even ≠ (probe f D (f.n * e) z).odd ↔
      (probe f D (f.n * e) z).even % 2 ≠ (probe f D (f.n * e) z).odd % 2 := by
  constructor
  · intro ne
    obtain ⟨_, he, ho⟩ := AnchorTie.probe_shape hD hf hn fit ne
    rw [he, ho]
    decide
  · exact fun ne eq => ne (congrArg (· % 2) eq)

/-- Equivalently, test the low bits of the two rounded codes directly,
before subtracting either anchor. -/
theorem probe_ne_iff_both_even (hD : 0 < D) (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : step f D (f.n * e) z < f.n * e + f.n) :
    (probe f D (f.n * e) z).even ≠ (probe f D (f.n * e) z).odd ↔
      step f D (f.n * e) z % 2 = 0 ∧ step f D (f.n * e + 1) z % 2 = 0 := by
  have hB : (f.n * e) % 2 = 0 := by rw [Nat.mul_mod, hn, Nat.zero_mul, Nat.zero_mod]
  have hp := AnchorTie.probe_shape hD hf hn fit
  have := f.nt
  rw [step_eq_add_delta hD (by omega), step_eq_add_delta hD (by omega)]
  simp only [AnchorTie.Shape, probe] at hp ⊢
  omega

/-- For a finite input word of either sign, the first displacement and a
single bit from the pair of result words recover the second displacement.
Only the nearest-even FMA words are observed, excluding flags and traps. -/
theorem fma_odd_delta (nan : Nat) (hx : x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : IEEE754.fma f .rn nan x x (f.n * e) < f.n * e + f.n) :
    let lo := IEEE754.fma f .rn nan x x (f.n * e)
    let hi := IEEE754.fma f .rn nan x x (f.n * e + 1)
    hi - (f.n * e + 1) = lo - f.n * e + (if lo % 2 = 0 ∧ hi % 2 = 0 then 1 else 0) := by
  have := f.nt
  dsimp only
  rw [AnchorFMA.fma_eq_step nan hx (by omega)] at fit ⊢
  rw [AnchorFMA.fma_eq_step nan hx (by omega)]
  have test := probe_ne_iff_both_even (Nat.two_pow_pos f.q) hf hn fit
  split
  next both => exact (square_shape hf hn fit (test.mpr both)).1
  next other => exact (Decidable.byContradiction (mt test.mp other)).symm

/-- Halfway nonsquares can reverse the direction or lose divisibility by four. -/
theorem nonsquare :
    probe .binary16 2 0 3 = ⟨2, 1⟩ ∧ probe .binary16 2 0 5 = ⟨2, 3⟩ := by
  decide +kernel

/-- Four cannot be replaced by eight. With a denominator that is not
a power of two, even the direction can reverse for the same square. -/
theorem sharp :
    probe .binary16 2 0 (3 ^ 2) = ⟨4, 5⟩ ∧ probe .binary16 6 0 (3 ^ 2) = ⟨2, 1⟩ := by
  decide +kernel

/-- Squaring 3·2⁻¹² adds 4½ ulps at 1. The displacements 4 and 5
show that divisibility by eight fails even for binary32 FMA. -/
theorem binary32_tie :
    IEEE754.fma .binary32 .rn 0 0x3a400000 0x3a400000 0x3f800000 = 0x3f800004 ∧
    IEEE754.fma .binary32 .rn 0 0x3a400000 0x3a400000 0x3f800001 = 0x3f800006 := by
  decide +kernel

end AsIf.Optimizations.AnchorSquare
