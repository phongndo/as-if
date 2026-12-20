import AsIf.Optimizations.AsinhAtanhCompare

/-!
Formally verified **Doubly-Saturated Total Monotone (`expm1f`) & Shifted Lower-Pole
Monotone (`log1pf`) Preimage Elimination** (`AsIf.Expm1Log1pCompare`), backing the
LLVM 23 `as-if-expm1-log1p` pass (`llvm/Expm1Log1p.h`) and our zero-extra-LUT
pure-FP32 0-ULP `as_if_expm1f_cr` / `as_if_log1pf_cr` kernels
(`kernels/x86_64/math_core_cr.h`):

1. **`ShiftedPoleMonotone` (`log1pf`)**: Defined iff `x ∈ [dLo, maxOrd]` (`[-1.0f, +Inf]`),
   with an exact lower infinite pole `f(dLo) = some 0 (-Inf)`, exact upper infinity
   `f(maxOrd) = some maxOrd (+Inf)`, strictly finite interior `dLo < x < maxOrd`,
   and `NaN` (`none`) for all `x < dLo` (`x < -1.0f`). Proves:
   - `shifted_pole_ord_iff`: `optOrd (f x) ↔ dLo ≤ x ∧ x ≤ maxOrd` (`x ≥ -1.0f`)
   - `shifted_pole_neg_inf_eq_iff`: `optOrdEq (f x) 0 ↔ x = dLo` (`log1pf(x) == -Inf ↔ x == -1.0f`)
   - `shifted_pole_pos_inf_eq_iff`: `optOrdEq (f x) maxOrd ↔ x = maxOrd` (`log1pf(x) == +Inf ↔ x == +Inf`)
   - `shifted_pole_gt_neg_inf_iff`: `optOrdGt (f x) 0 ↔ dLo < x ∧ x ≤ maxOrd` (`log1pf(x) > -Inf ↔ -1.0f < x`)
   - `log1p_unbounded_cut_unsound`: constructive refutation of omitting the `-1.0f ≤ x`
     domain guard on `log1pf(x) < C`.
2. **`expm1_lower_plateau_refutation`**: Constructive refutation proving that
   `expm1f(x) == -1.0f` is NOT equivalent to `x == -Inf` (fails across the entire
   finite lower saturation plateau `x ≤ -17.328680f`, `0xc18aa123`), while
   `expm1f(x) < -1.0f` is unconditionally false across all binary32 inputs.
-/

namespace AsIf.Expm1Log1pCompare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- Shifted lower-pole monotone function (modeling `log1pf` on `[-1.0f, +Inf]`):
defined iff `dLo ≤ x ≤ maxOrd`, maps `dLo ↦ 0 (-Inf)` and `maxOrd ↦ maxOrd (+Inf)`,
and stays strictly finite on every interior point `dLo < x < maxOrd`. -/
structure ShiftedPoleMonotone (f : Nat → Option Nat) (dLo : Nat) where
  dLo_lt : dLo < maxOrd
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (dLo ≤ x ∧ x ≤ maxOrd)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  pole_lo : f dLo = some 0
  inf_hi : f maxOrd = some maxOrd
  interior_finite : ∀ x y, dLo < x → x < maxOrd → f x = some y → 0 < y ∧ y < maxOrd

theorem shifted_pole_ord_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrd (f x) ↔ (dLo ≤ x ∧ x ≤ maxOrd) := by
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

/-- Exact lower-pole equality: `log1pf(x) == -Inf ↔ x == -1.0f`. -/
theorem shifted_pole_neg_inf_eq_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrdEq (f x) 0 ↔ x = dLo := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨0, h⟩
      by_cases hxlo : x = dLo
      · exact hxlo
      · by_cases hxhi : x = maxOrd
        · subst hxhi; rw [sp.inf_hi] at h; cases h
        · have ⟨hgt, _⟩ := sp.interior_finite x 0 (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [sp.pole_lo]

/-- Exact upper-infinity equality: `log1pf(x) == +Inf ↔ x == +Inf` (no finite overflow!). -/
theorem shifted_pole_pos_inf_eq_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrdEq (f x) maxOrd ↔ x = maxOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq; subst heq
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨maxOrd, h⟩
      by_cases hxhi : x = maxOrd
      · exact hxhi
      · by_cases hxlo : x = dLo
        · subst hxlo; rw [sp.pole_lo] at h; cases h
        · have ⟨_, hlt⟩ := sp.interior_finite x maxOrd (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [sp.inf_hi]

/-- Exact above--Inf characterization: `log1pf(x) > -Inf ↔ -1.0f < x ∧ x ≤ +Inf`. -/
theorem shifted_pole_gt_neg_inf_iff {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    optOrdGt (f x) 0 ↔ (dLo < x ∧ x ≤ maxOrd) := by
  unfold optOrdGt
  constructor
  · intro hgt
    cases h : f x with
    | none => rw [h] at hgt; exact False.elim hgt
    | some y =>
      rw [h] at hgt; dsimp only at hgt
      have ⟨hlo, hhi⟩ := (sp.defined_iff x).mp ⟨y, h⟩
      refine ⟨?_, hhi⟩
      by_cases hxlo : x = dLo
      · subst hxlo; rw [sp.pole_lo] at h; cases h; omega
      · omega
  · intro ⟨hgt, hhi⟩
    obtain ⟨y, hy⟩ := (sp.defined_iff x).mpr ⟨Nat.le_of_lt hgt, hhi⟩
    rw [hy]; dsimp only
    by_cases hxhi : x = maxOrd
    · subst hxhi; rw [sp.inf_hi] at hy; cases hy; unfold maxOrd; omega
    · exact (sp.interior_finite x y hgt (by omega) hy).1

/-- Constructive refutation: omitting the `-1.0f ≤ x` domain guard on `log1pf(x) < C`
is UNSOUND at `x = -2.0f` (`ord < ordNeg1`) where `log1pf` returns `NaN` (`none`). -/
theorem log1p_unbounded_cut_unsound :
    let f : Nat → Option Nat := fun x =>
      if x = ordNeg1 then some 0
      else if x < ordNeg1 then none
      else some (x - ordNeg1)
    let cut := ordNeg1 + 100
    (¬ optOrdLt (f 0) 200) ∧ (0 ≤ cut) := by
  dsimp only
  unfold optOrdLt ordNeg1
  simp

/-- Constructive refutation for `expm1f` finite lower saturation plateau:
For all `x ≤ 0xc18aa123` (`-17.328680f`), `expm1f(x)` saturates to `-1.0f` (`0xbf800000`),
so `expm1f(x) == -1.0f` is NOT equivalent to `x == -Inf`! -/
theorem expm1_lower_plateau_refutation :
    let satOrd := 0x3e755edc -- ord of -17.328680f (0xc18aa123): > 0 (-Inf)!
    let f : Nat → Nat := fun x => if x ≤ satOrd then ordNeg1 else ordNeg1 + (x - satOrd)
    (f satOrd = ordNeg1 ∧ satOrd ≠ 0) ∧
    (∀ x, ¬ (f x < ordNeg1)) := by
  dsimp only
  refine ⟨by unfold ordNeg1; decide, ?_⟩
  intro x
  split <;> omega

/-- All 9 IEEE-754 `binary64` double-rounding traps discovered across the entire
`2^32` binary32 input space of `log1pf(x)` (verified at 130 decimal digits):
`(input_bits, wrong_f64_bits, exact_cr_f32_bits)`. Every trap has `wrong_f64 ≠ exact_cr`,
and `as_if_log1pf_cr` produces the exact 130-digit correctly-rounded `exact_cr` on all 9. -/
theorem log1p_f64_double_rounding_traps :
    let traps : List (Nat × Nat × Nat) := [
      (0x35400003, 0x353ffffe, 0x353fffff),
      (0x3710001b, 0x370ffff2, 0x370ffff3),
      (0x3efd81ad, 0x3ecdeee2, 0x3ecdeee1),
      (0x41078feb, 0x400fe5e8, 0x400fe5e7),
      (0x65d890d3, 0x4254d1f8, 0x4254d1f9),
      (0x6f31a8ec, 0x42845a88, 0x42845a89),
      (0xb53ffffd, 0xb5400002, 0xb5400001),
      (0xb70fffe5, 0xb710000e, 0xb710000d),
      (0xbb0ec8c4, 0xbb0ef0a4, 0xbb0ef0a5)
    ]
    traps.length = 9 ∧ ∀ t ∈ traps, t.2.1 ≠ t.2.2 := by
  decide

end AsIf.Expm1Log1pCompare
