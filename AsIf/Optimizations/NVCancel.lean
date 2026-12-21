import AsIf.Optimizations.NVMinimal

/-!
When one grouped product needs rounding, defusing or permuting the
two updates to one x86 lane can erase the smallest possible result.
Corresponds to the unshifted positive case of test_fusion.py. Other
lanes contribute zero. Units are binary32 minimum subnormals.
-/

namespace AsIf.Optimizations.NVCancel
open Format Grid IEEE754 NVMinimal NVScale

set_option exponentiation.threshold 512

private abbrev F := binary32
private abbrev D := (2^binary32.q : Nat)

/-- Multiply the integer dot by its scale with a separate rounding. -/
def multiply (g : Group) (nan : Nat) :=
  fmul F .rn nan (word (g.raw * ↑D)) (product .rn .rn nan g.s g.d)

/-- A nonzero exact product cannot carry the sign of a negative zero. -/
theorem multiply_word (g : Group) (nan : Nat) (ne : total g.terms ≠ 0) :
    multiply g nan = word (total g.terms) := by
  rw [multiply, fmul, g.read_integer, (exact_product .rn .rn nan g.s g.d).read,
    Fused.Exact.mul, Int.mul_right_comm g.raw, ← g.sum]
  exact write_word nan _ _ fun h => (ne h).elim

private theorem fits (g : Group) :
    (total g.terms).natAbs ≤ value F.n F.last :=
  Nat.le_trans (Nat.le_of_lt g.grid.2) (by decide)

private theorem read_zero (nan : Nat) (s : Bool) :
    Fused.read F (writeMode F .rn nan (.finite 0 s)) = .finite 0 s := by
  have zr : round F D 0 = 0 := by
    simpa [value] using round_exact F (Nat.two_pow_pos F.q) (Nat.zero_le F.inf)
  simp only [writeMode, roundMag_rn, show (0 : Int).natAbs = 0 by rfl, zr]
  cases s <;> rfl

/-- Include a possibly negative product zero. -/
theorem read_mul (g : Group) (nan : Nat) :
    ∃ sign, Fused.read F (multiply g nan) = .finite (rn (total g.terms)) sign := by
  by_cases z : total g.terms = 0
  · rw [multiply, fmul, g.read_integer, (exact_product .rn .rn nan g.s g.d).read,
      Fused.Exact.mul, Int.mul_right_comm g.raw, ← g.sum, z, Int.zero_mul, read_zero]
    rw [rn, word_zero]
    exact ⟨_, rfl⟩
  · rw [multiply_word g nan z, read_word (fits g)]
    exact ⟨_, rfl⟩

def split (g : Group) (nan acc : Nat) :=
  fadd F .rn nan (multiply g nan) acc

theorem split_word (g : Group) (nan : Nat) {v : Int} (fit : v.natAbs ≤ value F.n F.last) :
    split g nan (word v) = word (rn (total g.terms) + rn v) := by
  obtain ⟨_, h⟩ := read_mul g nan
  rw [split, fadd, h, read_word fit, addExact, Fused.Exact.scale]
  apply write_word
  simp [Fused.negative]
  omega

/-- Flip the signs of just the Q8 codes. Their domain excludes −128. -/
def opposite (g : Group) : Group where
  s := g.s
  d := g.d
  lanes := g.lanes.map fun l => ⟨l.nibble, -l.q, by rw [Int.natAbs_neg]; exact l.valid⟩
  width := by simpa using g.width

theorem cancel (g : Group) : total (opposite g).terms = -total g.terms := by
  have raw : (opposite g).raw = -g.raw := by
    simp only [Group.raw, opposite, List.map_map, Function.comp_def, Lane.raw, Int.mul_neg]
    induction g.lanes with
    | nil => decide
    | cons l ls ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Lane.raw]; omega
  rw [(opposite g).sum, raw, g.sum, Int.neg_mul]
  rfl

private theorem rn_neg (v : Int) : rn (-v) = -rn v := by
  by_cases z : v = 0
  · subst v
    rw [Int.neg_zero, rn, word_zero]
    rfl
  rw [rn_eq, rn_eq, Int.natAbs_neg]
  split <;> split <;> omega

private theorem no_zero {v : Int} (h : word v = 0) : v = 0 := by
  by_cases z : v = 0
  · exact z
  have pos := Int.natAbs_pos.mpr z
  have le := round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
    (Nat.mul_le_mul_left 1 (show value F.n 1 ≤ v.natAbs from pos))
  have pt := round_exact F (by decide : 0 < 1) (by decide : 1 ≤ F.inf)
  rw [Nat.one_mul] at pt
  rw [pt] at le
  change (if decide (v < 0) then F.sign + round F 1 v.natAbs else round F 1 v.natAbs) = 0 at h
  split at h <;> omega

/-- One legal predecessor is a complete test for an update to an
arbitrary finite accumulator with canonical +0. Inexactness always
leaves a nonzero residual, regardless of how the product rounded. -/
theorem opposite_iff (g : Group) (nan : Nat) :
    (let prev := (opposite g).step nan 0
     g.step nan prev = split g nan prev) ↔ rn (total g.terms) = total g.terms := by
  dsimp only
  rw [(opposite g).from_zero, g.step_word nan (fits _), split_word g nan (fits _),
    cancel, rn_neg, show ∀ x : Int, x + -x = 0 by intro x; omega, word_zero]
  constructor
  · intro eq; have := no_zero eq; omega
  · intro eq; rw [eq, show ∀ x : Int, x + -x = 0 by intro x; omega, word_zero]

theorem universal (g : Group) (nan : Nat) :
    (∀ v : Int, v.natAbs ≤ value F.n F.last →
      g.step nan (word v) = split g nan (word v)) ↔ rn (total g.terms) = total g.terms := by
  constructor
  · intro all
    apply (opposite_iff g nan).mp
    dsimp only
    rw [(opposite g).from_zero]
    exact all _ (fits _)
  · intro eq v fit
    rw [g.step_word nan fit, split_word g nan fit, eq]

def firstGroup : Group := ⟨11, ⟨1461, by decide⟩,
  [⟨15, 87, by decide⟩, Witness.zero, Witness.zero, Witness.zero], by decide⟩

def tieGroup : Group := ⟨7, ⟨1475, by decide⟩,
  [⟨1, 101, by decide⟩, ⟨7, 127, by decide⟩, Witness.zero, Witness.zero], by decide⟩

theorem terms :
    total firstGroup.terms = -(16778124 * 2^115) ∧
    total tieGroup.terms = 16778125 * 2^115 ∧
    rn (total firstGroup.terms) = -(16778124 * 2^115) ∧
    rn (total tieGroup.terms) = 16778124 * 2^115 ∧
    support (firstGroup.terms ++ tieGroup.terms) = 3 := by decide +kernel

theorem fusion (nan : Nat) :
    tieGroup.step nan (firstGroup.step nan 0) = 0x2e800000 ∧
    firstGroup.step nan (tieGroup.step nan 0) = 0 ∧
    fadd F .rn nan (multiply firstGroup nan) (multiply tieGroup nan) = 0 := by
  rw [firstGroup.from_zero nan, tieGroup.from_zero nan, tieGroup.step_word nan (by decide +kernel),
    firstGroup.step_word nan (by decide +kernel),
    multiply_word _ nan (by decide +kernel), multiply_word _ nan (by decide +kernel),
    add_word nan (by decide +kernel) (by decide +kernel)]
  decide +kernel

end AsIf.Optimizations.NVCancel
