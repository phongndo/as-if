import AsIf.Optimizations.LaneSearch

/-!
The check for large values in `make_qkx_quants_lanes` of `benchmarks/gguf_quant/lanes.patch`, for llama.cpp's K-quants.

The scalar search takes the level `clamp (nearest_int (iscale*(x - min)))`, and `nearest_int` wraps for values above
`4194303`. The lanes clamp first and then round without a wrap. Before each candidate the C tests only two values of a group,
those for the smallest number `lo = min(0, x_0, ...)` and for the largest one. `level_eq`: if both are in range, then every
level of the group is that of the scalar search.

Subtraction is any function that keeps the order of its first argument, as the rounded operation does. Multiplication by
`iscale` may keep the order or turn it round, so the theorem holds for either sign of `iscale`. That is needed: `iscale` has
the sign of `max - min`, `min` is the best fit so far, and nothing in the code keeps it below `max`. It is enough because the
C tests both ends for both limits, with `fabsf`.

Only the three calls with `guarded = false` make this test. The three guarded calls make none and are not covered here.

The numbers are finite. The C sends a group with an infinity or a NaN in one of the two values through the scalar function,
because its comparison fails. That `nearest_int` rounds to the nearest integer in its range is a hypothesis, and a test of all
binary32 numbers up to the limit supports it.
-/

namespace AsIf.Optimizations.LaneRange
open AsIf.Optimizations.LaneSearch

/-- Both ends in range put every number between them in range. -/
theorem between {f : Rat → Rat} (mono : ∀ a b, a ≤ b → f a ≤ f b) {lo x hi limit : Rat} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (low : -limit ≤ f lo) (high : f hi ≤ limit) : -limit ≤ f x ∧ f x ≤ limit :=
  ⟨Rat.le_trans low (mono _ _ h1), Rat.le_trans (mono _ _ h2) high⟩

/-- **The two tests of the C are enough for the whole group**: the lanes and the scalar search give `x` the same level.
`sub` and `mul` are the rounded operations, `nearest` is `nearest_int`, and `nmax` is the largest level. -/
theorem level_eq (sub mul : Rat → Rat → Rat) (iscale min limit : Rat) (nearest round : Rat → Int) {nmax : Int}
    (pos : 0 ≤ nmax) (sub_mono : ∀ a b, a ≤ b → sub a min ≤ sub b min) (mul_mono : (∀ a b, a ≤ b → mul iscale a ≤ mul iscale b) ∨
      ∀ a b, a ≤ b → mul iscale b ≤ mul iscale a)
    (mono : ∀ a b, a ≤ b → round a ≤ round b) (zero : round 0 = 0) (top : round nmax = nmax)
    (exact_in_range : ∀ v, -limit ≤ v → v ≤ limit → nearest v = round v) {lo x hi : Rat} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (low : -limit ≤ mul iscale (sub lo min) ∧ mul iscale (sub lo min) ≤ limit)
    (high : -limit ≤ mul iscale (sub hi min) ∧ mul iscale (sub hi min) ≤ limit) :
    let v := mul iscale (sub x min)
    round (if v ≤ (0 : Int) then (0 : Int) else if (nmax : Rat) ≤ v then nmax else v) = max 0 (Min.min nmax (nearest v)) := by
  intro v
  have ⟨a, b⟩ : -limit ≤ v ∧ v ≤ limit := by
    rcases mul_mono with up | down
    · exact ⟨Rat.le_trans low.1 (up _ _ (sub_mono _ _ h1)), Rat.le_trans (up _ _ (sub_mono _ _ h2)) high.2⟩
    · exact ⟨Rat.le_trans high.1 (down _ _ (sub_mono _ _ h2)), Rat.le_trans (down _ _ (sub_mono _ _ h1)) low.2⟩
  rw [exact_in_range v a b]
  exact clamp_round round mono pos (by simpa using zero) top v

/-- Without the test the levels can differ: where `nearest_int` wraps to a negative number, here -3, the scalar search gives 0, and
the lanes give the largest level. -/
theorem wrap_matters : max 0 (Min.min (15 : Int) (-3)) = 0 ∧ Min.min (15 : Int) 5000000 = 15 := by decide

end AsIf.Optimizations.LaneRange
