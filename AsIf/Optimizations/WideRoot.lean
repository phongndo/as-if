import AsIf.Optimizations.DirectGrid
import AsIf.Optimizations.MidpointTables

/-!
The closest reciprocal-square-root midpoint for binary32, measured by
the absolute squared residual |x·m² − 1|. In the reduced binades write
x = A·2⁻²³ and m = (2j+1)·2⁻²⁵. The residual is an integer divided by
2⁷³. Tightening the checked cover leaves a single pair below 2⁻⁴⁸.
Transporting the two cuts adjacent to the direct answer suffices to
bound every cut on the original grid, including for subnormal inputs.
-/

namespace AsIf.WideRoot

open Format RootReduction MidpointReplay

local notation "V" => Grid.value (0x800000 : Nat)
local notation "M" => (2^73 : Nat)
local notation "D" => (5034742 : Nat)
local notation "K" => (2^376 : Nat)

set_option exponentiation.threshold 512

def gap (A j : Nat) : Nat :=
  let v := A*(2*j+1)*(2*j+1)
  if v < M then M - v else v - M

/-- At radius 2⁻⁴⁸ the strict filter has exactly one hit. -/
theorem closest_iff {A j : Nat} (valid : DirectGrid.Valid A)
    (lo : 2^23 ≤ j) (hi : j < 2^24) :
    gap A j < 2^25 ↔ A = 24392134 ∧ j = 9838750 := by
  have small : Covers (4*1*2^24) (2^23) (2^24) [(9838750,48784268)] := by
    have h := cover600.shrink (show 4*1*2^24 ≤ 600*2^24 by decide)
    rw [show select (4*1*2^24) hits600 = [(9838750,48784268)] by decide +kernel] at h
    exact h
  have cut := Covers.binary32 1 small A j
  change _ ↔ _ ∧ _ ∧ _ ∧ A < 2^25 ∧ _ ∧ gap A j < 2^25 at cut
  simp only [List.mem_singleton, Prod.mk.injEq] at cut
  unfold DirectGrid.Valid at valid
  omega

/-- Sharp bound in units of 2⁻⁷³ with the unique reduced minimizer. -/
theorem minimum {A j : Nat} (valid : DirectGrid.Valid A)
    (lo : 2^23 ≤ j) (hi : j < 2^24) :
    D ≤ gap A j ∧ (gap A j = D ↔ A = 24392134 ∧ j = 9838750) := by
  have h := closest_iff valid lo hi
  by_cases close : gap A j < 2^25
  · obtain ⟨rfl,rfl⟩ := h.mp close
    decide +kernel
  omega

private theorem side_mono {a b i j : Nat} (h : a ≤ b) (k : i ≤ j) :
    side a i ≤ side b j :=
  Nat.mul_le_mul (Grid.monotone (by decide) h) (Nat.pow_le_pow_left
    (Nat.add_le_add (Grid.monotone (by decide) k)
      (Grid.monotone (by decide) (Nat.succ_le_succ k))) _)

private theorem interior {a j m : Nat} (lo : 0x3f800000 ≤ a) (hi : a < 0x40800000)
    (small : m ≤ 2^25) (close : a = 0x403a18e3 → m ≤ D)
    (jl : 2^23 ≤ j) (jh : j < 2^24) :
    side a (0x3e800000+j) ≤ (M-m)*K ∨ (M+m)*K ≤ side a (0x3e800000+j) := by
  have mid : V (0x3e800000+j) + V (0x3e800000+j+1) = (2*j+1) * 2^125 := by
    rw [Nat.add_assoc, DirectGrid.word_value jl (Nat.le_of_lt jh),
      DirectGrid.word_value (by omega) jh]
    omega
  have valid := DirectGrid.coefficient_valid lo hi
  have h : m ≤ gap (DirectGrid.coefficient a) j := by
    by_cases hit : gap (DirectGrid.coefficient a) j < 2^25
    · have eq := ((closest_iff valid jl jh).mp hit).1
      unfold DirectGrid.coefficient at eq
      exact Nat.le_trans (close (by split at eq <;> omega)) (minimum valid jl jh).1
    omega
  unfold side Grid.midpoint4
  rw [DirectGrid.coefficient_value lo hi, mid, Nat.mul_pow, Nat.mul_mul_mul_comm,
    ← Nat.pow_mul, ← Nat.pow_add, Nat.pow_two, ← Nat.mul_assoc]
  dsimp only [gap] at h
  split at h
  · exact .inl (Nat.mul_le_mul_right K (by omega))
  · exact .inr (Nat.mul_le_mul_right K (by omega))

private theorem reduced {a m : Nat} (lo : 0x3f800000 ≤ a) (hi : a < 0x40800000)
    (small : m ≤ 2^25) (close : a = 0x403a18e3 → m ≤ D) (i : Nat) :
    side a i ≤ (M-m)*K ∨ (M+m)*K ≤ side a i := by
  by_cases low : i < 0x3f000000
  · have := Nat.le_trans (side_mono (Nat.le_of_lt hi) (show i ≤ 0x3effffff by omega))
      (by decide +kernel : side 0x40800000 0x3effffff ≤ (M-2^25)*K)
    exact .inl (Nat.le_trans this (Nat.mul_le_mul_right K (Nat.sub_le_sub_left small M)))
  by_cases large : 0x3f800000 ≤ i
  · have := Nat.le_trans (by decide +kernel : (M+2^25)*K ≤ side 0x3f800000 0x3f800000)
      (side_mono lo large)
    exact .inr (Nat.le_trans (Nat.mul_le_mul_right K (Nat.add_le_add_left small M)) this)
  obtain ⟨j, rfl⟩ : ∃ j, i = 0x3e800000 + j := ⟨i-0x3e800000, by omega⟩
  exact interior lo hi small close (by omega) (by omega)

/-- The margin may grow to 2⁻⁴⁸ except at the one reduced minimizer. -/
theorem bracket_at {x m : Nat} (pos : 0 < x) (fin : x < binary32.inf)
    (small : m ≤ 2^25) (close : reduce x = 0x403a18e3 → m ≤ D) :
    side x (direct x-1) ≤ (M-m)*K ∧ (M+m)*K ≤ side x (direct x) := by
  obtain ⟨lo,hi⟩ := reduce_bounds x
  have ref := direct_correct (Nat.lt_of_lt_of_le (by decide) lo)
    (Nat.lt_trans hi (by decide))
  obtain ⟨low,high⟩ := reduced_range lo hi ref.2.2.1 ref.2.2.2
  obtain ⟨emin,_,shift⟩ := restore_spec pos fin low high
  rw [← direct_reduce pos fin, side_transport (j := direct (reduce x)-1)
    pos fin (by omega) (by omega) (by omega),
    side_transport pos fin (by omega) (by omega) shift]
  have left := reduced lo hi small close (direct (reduce x)-1)
  have right := reduced lo hi small close (direct (reduce x))
  have lt : side (reduce x) (direct (reduce x)-1) < M*K := ref.2.2.1
  have gt : M*K < side (reduce x) (direct (reduce x)) := ref.2.2.2
  omega

/-- The two strict midpoint inequalities with a quantitative margin.
The full grid uses units 2⁻⁴⁴⁹ for the squared residual. -/
theorem bracket {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) :
    side x (direct x-1) ≤ (M-D)*K ∧ (M+D)*K ≤ side x (direct x) :=
  bracket_at pos fin (by decide) (fun _ => Nat.le_refl _)

/-- Uniform bound over every positive finite input and every adjacent
binary32 pair, also valid on the virtual continuation of the grid. -/
theorem separation {x : Nat} (pos : 0 < x) (fin : x < binary32.inf) (i : Nat) :
    side x i ≤ (M-D)*K ∨ (M+D)*K ≤ side x i := by
  obtain ⟨left,right⟩ := bracket pos fin
  rcases Nat.lt_or_ge i (direct x) with lt | ge
  · exact .inl (Nat.le_trans (side_mono (Nat.le_refl x) (by omega)) left)
  · exact .inr (Nat.le_trans right (side_mono (Nat.le_refl x) ge))

/-- The upper-side bound is attained by actual binary32 words. -/
theorem witness :
    side 0x403a18e3 0x3f16209e = (M+D)*K := by decide +kernel

end AsIf.WideRoot
