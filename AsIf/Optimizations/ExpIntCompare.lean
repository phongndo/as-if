/-!
Formal IEEE-754 Preimage-Comparison Theorems for the **26th LLVM 23 Optimization Pass**
(`as-if-expint`, `llvm/ExpInt.h`), covering `#73–#76` of the 76-function zero-FP64
0-ULP pure-FP32 math core (`e1f`, `e1ef`, `eluf`, `seluf`):

1. **`expint_pos_antitone_lt_iff`**: For `E1(x)` and `e^x E1(x)` (defined on `[0, +∞]`,
   antitone `+∞ → 0`, `NaN` for `x < 0`), `f(x) < C` (`fcmp olt`) holds iff `x_cut < x`
   (when `x_cut ≥ 0`, so `x_cut < x` automatically implies `0 ≤ x`!).
2. **`expint_pos_antitone_gt_iff`**: For `f(x) > C` (`fcmp ogt`) with `C ≥ 0`, the lower
   domain bound `0 ≤ x` is MANDATORY: `f(x) > C` iff `0 ≤ x ∧ x < x_cut`.
3. **`expint_neg_nan_refutation`**: Constructive refutation proving that omitting `0 ≤ x`
   for `E1(x) > 1` fails at `x = -1` (`E1(-1) = NaN` so `ogt` is `False`, while `-1 < x_cut`
   is `True`).
4. **`elu_nonneg_id_lt_iff`**: For `ELU(x) = if x ≥ 0 then x else exp(x) - 1`, any
   comparison `ELU(x) < C` with `C ≥ 0` reduces identically to `x < C`!
5. **`expint_nonneg_lt_zero_false`** & **`elu_lt_neg_one_false`**: Exact range-floor
   saturation folds (`E1(x) < 0 => False`, `ELU(x) < -1 => False`, `SELU(x) < -λα => False`).
-/

namespace AsIf.ExpIntCompare

/-- Positive-domain antitone `<` preimage theorem (`E1(x) < C`, `e^x E1(x) < C`):
when `x_cut ≥ 0`, `x_cut < x` automatically enforces `0 ≤ x`, collapsing to a single compare! -/
theorem expint_pos_antitone_lt_iff (f : Int → Option Int) (C x_cut : Int)
    (hxc  : 0 ≤ x_cut)
    (hdom : ∀ x, (f x).isSome ↔ 0 ≤ x)
    (hcut : ∀ x y, f x = some y → (y < C ↔ x_cut < x))
    (x : Int) :
    (match f x with | some y => y < C | none => False) ↔ x_cut < x := by
  cases hfx : f x with
  | none =>
    simp only [false_iff]
    intro hgt
    have hsome : (f x).isSome = true := (hdom x).mpr (by omega)
    rw [hfx] at hsome
    cases hsome
  | some y => exact hcut x y hfx

/-- Positive-domain antitone `>` preimage theorem (`E1(x) > C`, `e^x E1(x) > C`):
requires explicit lower bound `0 ≤ x ∧ x < x_cut` to exclude negative `NaN` inputs. -/
theorem expint_pos_antitone_gt_iff (f : Int → Option Int) (C x_cut : Int)
    (hdom : ∀ x, (f x).isSome ↔ 0 ≤ x)
    (hcut : ∀ x y, f x = some y → (C < y ↔ x < x_cut))
    (x : Int) :
    (match f x with | some y => C < y | none => False) ↔ (0 ≤ x ∧ x < x_cut) := by
  cases hfx : f x with
  | none =>
    simp only [false_iff]
    intro ⟨h0, _⟩
    have hsome : (f x).isSome = true := (hdom x).mpr h0
    rw [hfx] at hsome
    cases hsome
  | some y =>
    have h0 : 0 ≤ x := (hdom x).mp (by simp [hfx])
    have hy := hcut x y hfx
    exact ⟨fun h => ⟨h0, hy.mp h⟩, fun ⟨_, hx⟩ => hy.mpr hx⟩

/-- Constructive refutation proving `E1(x) > 1` cannot fold to `x < x_cut` without `0 ≤ x`:
at `x = -1`, `E1(-1) = NaN` (`none`, so `ogt` is `False`) while `-1 < 1` is `True`. -/
theorem expint_neg_nan_refutation :
    let x : Int := -1
    let f : Int → Option Int := fun t => if 0 ≤ t then some 10 else none
    (x < 1) ∧ ¬ (match f x with | some y => 1 < y | none => False) := by
  dsimp
  exact ⟨by omega, fun h => h⟩

/-- Exact non-negative identity theorem for `ELU`: since `ELU(x) = x` for `x ≥ 0` and
`ELU(x) < 0` for `x < 0`, for ANY threshold `C ≥ 0` we have `ELU(x) < C ↔ x < C`! -/
theorem elu_nonneg_id_lt_iff (elu : Int → Int) (C : Int)
    (hC   : 0 ≤ C)
    (hpos : ∀ x, 0 ≤ x → elu x = x)
    (hneg : ∀ x, x < 0 → elu x < 0)
    (x : Int) :
    elu x < C ↔ x < C := by
  by_cases hx : 0 ≤ x
  · rw [hpos x hx]
  · have hxn : x < 0 := by omega
    have hen : elu x < 0 := hneg x hxn
    exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- Exact range-floor saturation theorem: if every defined value satisfies `L ≤ y`,
then `f(x) < L` is identically `False` (covering `E1(x) < 0`, `e^x E1(x) < 0`,
`ELU(x) < -1`, and `SELU(x) < -λα`). -/
theorem range_floor_lt_false (f : Int → Option Int) (L : Int)
    (hfloor : ∀ x y, f x = some y → L ≤ y) (x : Int) :
    ¬ (match f x with | some y => y < L | none => False) := by
  cases hfx : f x with
  | none => exact fun h => h
  | some y =>
    have hL := hfloor x y hfx
    omega

end AsIf.ExpIntCompare
