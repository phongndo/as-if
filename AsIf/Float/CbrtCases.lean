import AsIf.Float.CbrtCases0A
import AsIf.Float.CbrtCases0B
import AsIf.Float.CbrtCases0C
import AsIf.Float.CbrtCases0D
import AsIf.Float.CbrtCases1A
import AsIf.Float.CbrtCases1B
import AsIf.Float.CbrtCases1C
import AsIf.Float.CbrtCases1D
import AsIf.Float.CbrtCases2A
import AsIf.Float.CbrtCases2B
import AsIf.Float.CbrtCases2C
import AsIf.Float.CbrtCases2D

/-!
Every significand, for each of the three exponent residues. The kernel evaluates
three kinds of facts: the separation from the midpoints in blocks of 8,192 inputs,
the error analysis in blocks of 524,288, and the core itself on the inputs that the
separation skips. They are spread over modules, which keeps each below 4 GiB.
-/

namespace AsIf.CbrtUnit

theorem all0 : ∀ j < 8, Part 0 near0 j
  | 0, _ => ⟨⟨_, gaps0_0⟩, errors0_0, points0_0⟩
  | 1, _ => ⟨⟨_, gaps0_1⟩, errors0_1, points0_1⟩
  | 2, _ => ⟨⟨_, gaps0_2⟩, errors0_2, points0_2⟩
  | 3, _ => ⟨⟨_, gaps0_3⟩, errors0_3, points0_3⟩
  | 4, _ => ⟨⟨_, gaps0_4⟩, errors0_4, points0_4⟩
  | 5, _ => ⟨⟨_, gaps0_5⟩, errors0_5, points0_5⟩
  | 6, _ => ⟨⟨_, gaps0_6⟩, errors0_6, points0_6⟩
  | 7, _ => ⟨⟨_, gaps0_7⟩, errors0_7, points0_7⟩
  | j+8, h => absurd h (by omega)

theorem all1 : ∀ j < 8, Part 1 near1 j
  | 0, _ => ⟨⟨_, gaps1_0⟩, errors1_0, points1_0⟩
  | 1, _ => ⟨⟨_, gaps1_1⟩, errors1_1, points1_1⟩
  | 2, _ => ⟨⟨_, gaps1_2⟩, errors1_2, points1_2⟩
  | 3, _ => ⟨⟨_, gaps1_3⟩, errors1_3, points1_3⟩
  | 4, _ => ⟨⟨_, gaps1_4⟩, errors1_4, points1_4⟩
  | 5, _ => ⟨⟨_, gaps1_5⟩, errors1_5, points1_5⟩
  | 6, _ => ⟨⟨_, gaps1_6⟩, errors1_6, points1_6⟩
  | 7, _ => ⟨⟨_, gaps1_7⟩, errors1_7, points1_7⟩
  | j+8, h => absurd h (by omega)

theorem all2 : ∀ j < 8, Part 2 near2 j
  | 0, _ => ⟨⟨_, gaps2_0⟩, errors2_0, points2_0⟩
  | 1, _ => ⟨⟨_, gaps2_1⟩, errors2_1, points2_1⟩
  | 2, _ => ⟨⟨_, gaps2_2⟩, errors2_2, points2_2⟩
  | 3, _ => ⟨⟨_, gaps2_3⟩, errors2_3, points2_3⟩
  | 4, _ => ⟨⟨_, gaps2_4⟩, errors2_4, points2_4⟩
  | 5, _ => ⟨⟨_, gaps2_5⟩, errors2_5, points2_5⟩
  | 6, _ => ⟨⟨_, gaps2_6⟩, errors2_6, points2_6⟩
  | 7, _ => ⟨⟨_, gaps2_7⟩, errors2_7, points2_7⟩
  | j+8, h => absurd h (by omega)

/-- The core returns the nearest value for every significand. -/
theorem right {r m : Nat} (hr : r < 3) (lo : 2^23 ≤ m) (hi : m < 2^24) : ∃ n, Right r m n := by
  match r, hr with
  | 0, _ => exact right_of (by decide) all0 lo hi
  | 1, _ => exact right_of (by decide) all1 lo hi
  | 2, _ => exact right_of (by decide) all2 lo hi

end AsIf.CbrtUnit
