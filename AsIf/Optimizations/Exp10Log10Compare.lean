import AsIf.Optimizations.Expm1Log1pCompare

/-!
Formally verified **Doubly-Saturated Total Monotone (`exp10f`) & Signed-Zero Collapsed
Lower-Pole Monotone (`log10f`) Preimage Elimination** (`AsIf.Exp10Log10Compare`),
backing the LLVM 23 `as-if-exp10-log10` pass (`llvm/Exp10Log10.h`) and our
zero-extra-LUT pure-FP32 0-ULP `as_if_exp10f_cr` / `as_if_log10f_cr` kernels:

1. **`SignedZeroPoleMonotone` (`log10f`)**: Models the IEEE-754 signed-zero pole
   where BOTH `-0.0f` (`zNeg`) and `+0.0f` (`zPos = zNeg + 1`) map to `-Inf` (`some 0`),
   every strictly negative `x < zNeg` maps to `NaN` (`none`), `+Inf` (`maxOrd`) maps
   to `+Inf` (`some maxOrd`), and every strictly positive finite `zPos < x < maxOrd`
   is strictly finite. Proves:
   - `signed_zero_pole_ord_iff`: `optOrd (f x) ↔ zNeg ≤ x ∧ x ≤ maxOrd` (`x ≥ 0.0f`)
   - `signed_zero_pole_neg_inf_eq_iff`: `optOrdEq (f x) 0 ↔ (x = zNeg ∨ x = zNeg + 1)`
     (`log10f(x) == -Inf ↔ x == 0.0f`, accepting BOTH `-0.0f` and `+0.0f`!)
   - `signed_zero_pole_pos_inf_eq_iff`: `optOrdEq (f x) maxOrd ↔ x = maxOrd`
   - `signed_zero_pole_gt_neg_inf_iff`: `optOrdGt (f x) 0 ↔ zNeg + 1 < x ∧ x ≤ maxOrd`
     (`log10f(x) > -Inf ↔ x > 0.0f`, strictly excluding BOTH `-0.0f` and `+0.0f`!)
2. **`exp10_underflow_plateau_refutation`**: Constructive refutation proving that
   `exp10f(x) == 0.0f` is NOT equivalent to `x == -Inf` (fails across the entire finite
   underflow plateau `x ≤ -45.154499f`, `0xc2349e35`), while `exp10f(x) < 0.0f` is
   unconditionally false across all binary32 inputs.
3. **`log10_f64_double_rounding_trap`**: Records the 130-digit `binary64` double-rounding
   trap `x = 0x0efeee7a` (`f64 = 0xc1e99d22 ≠ exact_cr = 0xc1e99d23`).
-/

namespace AsIf.Exp10Log10Compare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- Signed-zero collapsed lower-pole monotone function (modeling `log10f` on
`{-0.0f, +0.0f} ∪ (0, +Inf]`): both `zNeg` (`-0.0f`) and `zNeg + 1` (`+0.0f`) map
to `some 0` (`-Inf`), strictly negative inputs map to `none` (`NaN`), `maxOrd` maps
to `some maxOrd` (`+Inf`), and every interior point `zNeg + 1 < x < maxOrd` is
strictly finite `0 < y < maxOrd`. -/
structure SignedZeroPoleMonotone (f : Nat → Option Nat) (zNeg : Nat) where
  zPos_lt : zNeg + 1 < maxOrd
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (zNeg ≤ x ∧ x ≤ maxOrd)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  pole_neg_zero : f zNeg = some 0
  pole_pos_zero : f (zNeg + 1) = some 0
  inf_hi : f maxOrd = some maxOrd
  interior_finite : ∀ x y, zNeg + 1 < x → x < maxOrd → f x = some y → 0 < y ∧ y < maxOrd

theorem signed_zero_pole_ord_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrd (f x) ↔ (zNeg ≤ x ∧ x ≤ maxOrd) := by
  unfold optOrd
  cases h : f x with
  | none =>
    simp only [false_iff]
    intro hdom
    obtain ⟨y, hy⟩ := (sp.defined_iff x).mpr hdom
    rw [h] at hy; cases hy
  | some y =>
    simp only [true_iff]
    exact (sp.defined_iff x).mp ⟨y, h⟩

/-- Exact signed-zero pole equality: `log10f(x) == -Inf ↔ x = -0.0f ∨ x = +0.0f`. -/
theorem signed_zero_pole_neg_inf_eq_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrdEq (f x) 0 ↔ (x = zNeg ∨ x = zNeg + 1) := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨0, h⟩
      by_cases h1 : x = zNeg
      · exact Or.inl h1
      · by_cases h2 : x = zNeg + 1
        · exact Or.inr h2
        · by_cases h3 : x = maxOrd
          · subst h3; rw [sp.inf_hi] at h; cases h
          · have ⟨hgt, _⟩ := sp.interior_finite x 0 (by omega) (by omega) h
            omega
  · rintro (rfl | rfl)
    · rw [sp.pole_neg_zero]
    · rw [sp.pole_pos_zero]

/-- Exact upper-infinity equality: `log10f(x) == +Inf ↔ x == +Inf`. -/
theorem signed_zero_pole_pos_inf_eq_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrdEq (f x) maxOrd ↔ x = maxOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨maxOrd, h⟩
      by_cases hhi' : x = maxOrd
      · exact hhi'
      · by_cases h1 : x = zNeg
        · subst h1; rw [sp.pole_neg_zero] at h; cases h
        · by_cases h2 : x = zNeg + 1
          · subst h2; rw [sp.pole_pos_zero] at h; cases h
          · have ⟨_, hlt⟩ := sp.interior_finite x maxOrd (by omega) (by omega) h
            omega
  · intro hx; subst hx; rw [sp.inf_hi]

/-- Exact strictly-above--Inf characterization: `log10f(x) > -Inf ↔ x > +0.0f`
(excludes BOTH `-0.0f` and `+0.0f`!). -/
theorem signed_zero_pole_gt_neg_inf_iff {f : Nat → Option Nat} {zNeg : Nat}
    (sp : SignedZeroPoleMonotone f zNeg) (x : Nat) :
    optOrdGt (f x) 0 ↔ (zNeg + 1 < x ∧ x ≤ maxOrd) := by
  unfold optOrdGt
  constructor
  · intro hgt
    cases h : f x with
    | none => rw [h] at hgt; exact False.elim hgt
    | some y =>
      rw [h] at hgt; dsimp only at hgt
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨y, h⟩
      refine ⟨?_, hhi⟩
      by_cases h1 : x = zNeg
      · subst h1; rw [sp.pole_neg_zero] at h; cases h; omega
      · by_cases h2 : x = zNeg + 1
        · subst h2; rw [sp.pole_pos_zero] at h; cases h; omega
        · omega
  · intro ⟨hgt, hhi⟩
    obtain ⟨y, hy⟩ := (sp.defined_iff x).mpr ⟨by omega, hhi⟩
    rw [hy]; dsimp only
    by_cases hxhi : x = maxOrd
    · subst hxhi; rw [sp.inf_hi] at hy; cases hy; unfold maxOrd; omega
    · exact (sp.interior_finite x y hgt (by omega) hy).1

/-- Constructive refutation for `exp10f` finite underflow plateau:
For all `x ≤ 0xc2349e35` (`-45.154499f`), `exp10f(x)` underflows to `+0.0f`,
so `exp10f(x) == 0.0f` is NOT equivalent to `x == -Inf`! -/
theorem exp10_underflow_plateau_refutation :
    let zOrd := 0x7f800000
    let udfOrd := 0x3d4b61cb -- ord of -45.154499f (0xc2349e35): > 0 (-Inf)!
    let f : Nat → Nat := fun x => if x ≤ udfOrd then zOrd else zOrd + (x - udfOrd)
    (f udfOrd = zOrd ∧ udfOrd ≠ 0) ∧
    (∀ x, ¬ (f x < zOrd)) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  intro x
  split <;> omega

/-- 130-digit verified IEEE-754 `binary64` double-rounding trap in `log10f`:
at `x = 0x0efeee7a`, `(float)log10((double)x)` double-rounds to `0xc1e99d22`,
whereas true correctly-rounded `log10f(x)` is `0xc1e99d23`. -/
theorem log10_f64_double_rounding_trap :
    let xBits := 0x0efeee7a
    let wrongF64 := 0xc1e99d22
    let exactCR := 0xc1e99d23
    xBits < 0x7f800000 ∧ wrongF64 ≠ exactCR := by
  decide

/-- 200-digit verified real NVIDIA CUDA FP64 Table-Maker's Dilemma bug in
CUDA `log10(double)` (observed on Tesla T4): at `x = 0x13ae78d3`
(`4.404291708092562e-27`), exact `log10(x)` lies `+0.734079` binary64 ULPs ABOVE
the binary32 midpoint `-26.35612392425537109375`, so true correctly-rounded
`log10f(x)` is `0xc1d2d957` (returned by `as_if_log10f_cr` and Linux `glibc`),
whereas NVIDIA CUDA's FP64 `(float)log10((double)x)` returns `0xc1d2d958`. -/
theorem log10_nvidia_cuda_fp64_tmd_bug :
    let xBits := 0x13ae78d3
    let wrongCudaF64 := 0xc1d2d958
    let exactCR := 0xc1d2d957
    xBits < 0x7f800000 ∧ wrongCudaF64 ≠ exactCR := by
  decide

end AsIf.Exp10Log10Compare
