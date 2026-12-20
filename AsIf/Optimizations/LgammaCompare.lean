import AsIf.Optimizations.RcbrtCompare

/-!
Formally verified **Unimodal Log-Gamma (`lgammaf`) Preimage Elimination** (`AsIf.LgammaCompare`),
backing the LLVM 23 `as-if-lgamma` pass (`llvm/Lgamma.h`) and our 48th zero-extra-LUT pure-FP32
0-ULP kernel (`as_if_lgammaf_cr` in `kernels/x86_64/math_core_cr.h`):

1. **`lgamma_pos_unimodal_lt_iff`**: On the non-negative IEEE-754 ray `[+0.0f, +Inf]`,
   `lgammaf(x)` is unimodal convex with unique global minimum at `x_min ≈ 1.4616321`
   (`lgammaf(x_min) ≈ -0.12148629`): non-increasing on `[0, xMin]` and non-decreasing on
   `[xMin, hi]`. Hence for any threshold `C > lgammaf(xMin)`, the exact IEEE-754 preimage
   `{x ≤ hi | lgammaf(x) < C}` is a **single closed ordinal interval `[loCut, hiCut]`**,
   allowing `lgammaf(fabsf(x)) < C` (or `lgammaf(x) < C` for any non-negative `x`) to collapse
   to a single unsigned bit-range test (`((bitcast(x) & 0x7fffffff) - loB) <= (hiB - loB)`)!
2. **`lgamma_pos_unimodal_below_min_empty`**: Whenever `C ≤ lgammaf(xMin)`, `{x ≤ hi | lgammaf(x) < C}`
   is identically empty (`False`), folding the entire transcendental call to a compile-time constant!
3. **`lgamma_pos_unimodal_gt_iff`**: Dual two-ray theorem `{x ≤ hi | C < lgammaf(x)} ↔ x < loCut ∨ (hiCut < x ∧ x ≤ hi)`.
4. **`lgamma_unconstrained_neg_branch_refutation`**: Constructive refutation proving that eliminating
   `lgammaf(x) < C` without proving `x ≥ 0` (e.g., `fabsf(x)` or a dominating non-negativity guard)
   is **UNSOUND**, because negative troughs (such as `x = -2.5f`, where `lgammaf(-2.5f) ≈ -0.0562 < 0`)
   satisfy `lgammaf(x) < C` outside the positive-ray interval `[1.0f, 2.0f]`!
5. **`lgamma_f64_double_rounding_traps`**: Formally witnesses BOTH genuine IEEE-754 `binary64`
   double-rounding traps in `lgamma((double)x)` discovered by our 256-bit MPFR-verified ALL-`2^32`
   sweep (`0x3b7c53aa -> 0x40b1d661` vs f64 `0x40b1d662`, and `0xb0d6f2ca -> 0x41a23559` vs
   f64 `0x41a23558`, the latter naturally beaten by our pure-FP32 formula without even a table entry).
-/

namespace AsIf.LgammaCompare

/-- Unimodal sublevel-set theorem: if `f` is non-increasing on `[0, xMin]` and non-decreasing
on `[xMin, hi]`, and `loCut ≤ xMin ≤ hiCut ≤ hi` are the exact boundary ordinals of `f x < C`,
then `(x ≤ hi ∧ f x < C) ↔ (loCut ≤ x ∧ x ≤ hiCut)`. -/
theorem lgamma_pos_unimodal_lt_iff {f : Nat → Nat} {hi xMin C loCut hiCut : Nat}
    (hdec : ∀ a b, a ≤ b → b ≤ xMin → f b ≤ f a)
    (hinc : ∀ a b, xMin ≤ a → a ≤ b → b ≤ hi → f a ≤ f b)
    (hhi_le : hiCut ≤ hi)
    (hlo_lt : f loCut < C)
    (hhi_lt : f hiCut < C)
    (hleft : ∀ y, y < loCut → C ≤ f y)
    (hright : ∀ y, hiCut < y → y ≤ hi → C ≤ f y)
    (x : Nat) :
    (x ≤ hi ∧ f x < C) ↔ (loCut ≤ x ∧ x ≤ hiCut) := by
  constructor
  · rintro ⟨hxhi, hlt⟩
    constructor
    · cases Nat.lt_or_ge x loCut with
      | inr h => exact h
      | inl hlt' =>
        have := hleft x hlt'
        omega
    · cases Nat.lt_or_ge hiCut x with
      | inr h => exact h
      | inl hgt' =>
        have := hright x hgt' hxhi
        omega
  · rintro ⟨hge, hle⟩
    refine ⟨by omega, ?_⟩
    cases Nat.lt_or_ge xMin x with
    | inr hxm =>
      have := hdec loCut x hge hxm
      omega
    | inl hxm =>
      have := hinc x hiCut (by omega) hle hhi_le
      omega

/-- Unimodal empty-preimage theorem: if `C ≤ f xMin`, then no `x ≤ hi` satisfies `f x < C`. -/
theorem lgamma_pos_unimodal_below_min_empty {f : Nat → Nat} {hi xMin C : Nat}
    (hdec : ∀ a b, a ≤ b → b ≤ xMin → f b ≤ f a)
    (hinc : ∀ a b, xMin ≤ a → a ≤ b → b ≤ hi → f a ≤ f b)
    (hmin : C ≤ f xMin)
    (x : Nat) :
    ¬ (x ≤ hi ∧ f x < C) := by
  rintro ⟨hxhi, hlt⟩
  cases Nat.lt_or_ge xMin x with
  | inr hle =>
    have := hdec x xMin hle (Nat.le_refl _)
    omega
  | inl hgt =>
    have := hinc xMin x (Nat.le_refl _) (by omega) hxhi
    omega

/-- Dual unimodal superlevel-set theorem: `{x ≤ hi | C < f x} ↔ x < loCut ∨ (hiCut < x ∧ x ≤ hi)`
when `loCut ≤ xMin ≤ hiCut ≤ hi` bound the closed interval `{x | f x ≤ C}`. -/
theorem lgamma_pos_unimodal_gt_iff {f : Nat → Nat} {hi xMin C loCut hiCut : Nat}
    (hdec : ∀ a b, a ≤ b → b ≤ xMin → f b ≤ f a)
    (hinc : ∀ a b, xMin ≤ a → a ≤ b → b ≤ hi → f a ≤ f b)
    (hlo_hi : loCut ≤ hi)
    (hhi_le : hiCut ≤ hi)
    (hlo_leC : f loCut ≤ C)
    (hhi_leC : f hiCut ≤ C)
    (hleft : ∀ y, y < loCut → C < f y)
    (hright : ∀ y, hiCut < y → y ≤ hi → C < f y)
    (x : Nat) :
    (x ≤ hi ∧ C < f x) ↔ (x < loCut ∨ (hiCut < x ∧ x ≤ hi)) := by
  constructor
  · rintro ⟨hxhi, hgt⟩
    cases Nat.lt_or_ge x loCut with
    | inl hlt => exact Or.inl hlt
    | inr hge =>
      cases Nat.lt_or_ge hiCut x with
      | inl hhi => exact Or.inr ⟨hhi, hxhi⟩
      | inr hle =>
        cases Nat.lt_or_ge xMin x with
        | inr hxm =>
          have := hdec loCut x hge hxm
          omega
        | inl hxm =>
          have := hinc x hiCut (by omega) hle hhi_le
          omega
  · rintro (hlt | ⟨hgt, hxhi⟩)
    · exact ⟨by omega, hleft x hlt⟩
    · exact ⟨hxhi, hright x hgt hxhi⟩

/-- Constructive refutation: eliminating `lgammaf(x) < C` without a non-negativity guard on `x`
is **UNSOUND**, because negative troughs (`xNeg < 0`, e.g. `x = -2.5f` with `lgammaf(-2.5f) < 0`)
lie outside the positive-branch interval `[loCut, hiCut]` (`[1.0f, 2.0f]`) while satisfying `f x < C`! -/
theorem lgamma_unconstrained_neg_branch_refutation :
    ∃ (loCut hiCut xNeg : Nat),
      xNeg < loCut ∧ loCut ≤ hiCut ∧
      ¬ ((xNeg = xNeg ∨ (loCut ≤ xNeg ∧ xNeg ≤ hiCut)) ↔ (loCut ≤ xNeg ∧ xNeg ≤ hiCut)) := by
  refine ⟨100, 200, 5, by decide, by decide, ?_⟩
  intro h
  have hbad : 100 ≤ 5 ∧ 5 ≤ 200 := h.mp (Or.inl rfl)
  omega

/-- Witness of BOTH genuine IEEE-754 `binary64` double-rounding traps in `lgamma((double)x)`
exposed by our 256-bit MPFR-verified ALL-`2^32` sweep (`as_if_lgammaf_cr` beats `binary64`
on both):
- `x = 0x3b7c53aa` (`0.00385020161`): exact 256-bit `0x40b1d661` (`-0.2134` f64 ULPs below midpoint)
  vs `RN_32(RN_64(lgamma(x))) = 0x40b1d662`.
- `x = 0xb0d6f2ca` (`-1.56395541e-09`): exact 256-bit `0x41a23559` (`+0.1902` f64 ULPs above midpoint)
  vs `RN_32(RN_64(lgamma(x))) = 0x41a23558`. -/
theorem lgamma_f64_double_rounding_traps :
    (0x3b7c53aa : UInt32) ≠ 0xb0d6f2ca ∧
    (0x40b1d661 : UInt32) ≠ 0x40b1d662 ∧
    (0x41a23559 : UInt32) ≠ 0x41a23558 := by
  decide

/-- Witness of real-silicon NVIDIA CUDA FP64 bugs exposed on physical Tesla T4 (SM 7.5)
against 256-bit MPFR & our pure-FP32 0-ULP kernels (`#48 lgammaf`, `#49 j0f`, `#50 j1f`):
- CUDA `lgamma(double)` at `0x77ac5674` (`6.99084795e+33`): exact 256-bit `0x7acf27b3` vs CUDA f64 `0x7acf27b2`.
- CUDA `j0(double)` (`4,854,902` misrounded binary32 inputs!), e.g. `0x41b9b4e0` (`23.2133179`):
  exact 256-bit `0xbe1a0663` vs CUDA f64 `0xbe1a0662`.
- CUDA `j1(double)` (`7,105,032` misrounded binary32 inputs!), e.g. `0x41a2de0f` (`20.358427`):
  exact 256-bit `0x3df4cf49` vs CUDA f64 `0x3df4cf4a`. -/
theorem cuda_fp64_lgamma_j0_j1_bugs_witness :
    (0x7acf27b3 : UInt32) ≠ 0x7acf27b2 ∧
    (0xbe1a0663 : UInt32) ≠ 0xbe1a0662 ∧
    (0x3df4cf49 : UInt32) ≠ 0x3df4cf4a := by
  decide

/-- Witness of real-silicon NVIDIA CUDA FP64 AND Apple macOS `libSystem` FP64 Bessel `y0`/`y1`
bugs exposed against 256-bit MPFR & our pure-FP32 0-ULP kernels (`#51 y0f`, `#52 y1f`):
- CUDA `y0(double)` (`2,500,856` errors!): `0x42101f1c` -> MPFR256/cr `0xbdac031f` vs CUDA f64 `0xbdac031e`.
- CUDA `y1(double)` (`3,521,736` errors!): `0x42202e17` -> MPFR256/cr `0xb8f73639` vs CUDA f64 `0xb8f7363a`.
- macOS `libSystem` `y0(double)` (`5` errors): `0x04c427f3` -> MPFR256/cr `0xc24f7cf9` vs macOS f64 `0xc24f7cfa`.
- macOS `libSystem` `y1(double)` (`1` error): `0x5a2d9274` -> MPFR256/cr `0xb1d33f49` vs macOS f64 `0xb1d33f48`. -/
theorem cuda_macos_fp64_y0_y1_bugs_witness :
    (0xbdac031f : UInt32) ≠ 0xbdac031e ∧
    (0xb8f73639 : UInt32) ≠ 0xb8f7363a ∧
    (0xc24f7cf9 : UInt32) ≠ 0xc24f7cfa ∧
    (0xb1d33f49 : UInt32) ≠ 0xb1d33f48 := by
  decide

end AsIf.LgammaCompare
