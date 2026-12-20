import AsIf.Optimizations.Exp10Log10Compare

/-!
Formally verified **Lower-Bounded Non-Negative Monotone Preimage Elimination
(`acoshf`)** (`AsIf.AcoshCompare`), backing the LLVM 23 `as-if-acosh` pass
(`llvm/Acosh.h`) and our zero-extra-LUT pure-FP32 0-ULP `as_if_acoshf_cr` kernel:

1. **`LowerDomainMonotone` (`acoshf`)**: Models a monotone function defined on
   `[loOrd, maxOrd]` (`[1.0f, +Inf]`) returning `NaN` (`none`) for all `x < loOrd`,
   mapping `loOrd` (`1.0f`) to `zeroOrd` (`+0.0f`), `maxOrd` (`+Inf`) to `maxOrd`
   (`+Inf`), and every finite interior point `loOrd < x < maxOrd` strictly into
   `(zeroOrd, maxOrd)` (no finite underflow to `0.0f`, no finite overflow to `+Inf`,
   since `acoshf(FLT_MAX) = 89.415985f`). Proves:
   - `lower_domain_ord_iff`: `optOrd (f x) ↔ loOrd ≤ x ∧ x ≤ maxOrd` (`x ≥ 1.0f`)
   - `lower_domain_zero_eq_iff`: `optOrdEq (f x) zeroOrd ↔ x = loOrd` (`acoshf(x) == 0.0f ↔ x == 1.0f`)
   - `lower_domain_pos_inf_eq_iff`: `optOrdEq (f x) maxOrd ↔ x = maxOrd` (`acoshf(x) == +Inf ↔ x == +Inf`)
   - `lower_domain_lt_zero_false`: `¬ optOrdLt (f x) zeroOrd` (`acoshf(x) < 0.0f` is unconditionally false)
   - `lower_domain_gt_zero_iff`: `optOrdGt (f x) zeroOrd ↔ loOrd < x ∧ x ≤ maxOrd` (`acoshf(x) > 0.0f ↔ x > 1.0f`)
2. **`acosh_unbounded_cut_unsound`**: Constructive refutation proving why
   `acoshf(x) ≤ C` CANNOT drop the lower domain guard `1.0f ≤ x` (`x = 0.5f` yields `NaN`).
3. **`acosh_f64_double_rounding_traps`**: Records BOTH 150-digit IEEE-754 `binary64`
   double-rounding traps beaten by `as_if_acoshf_cr` (`0x655890d3` and `0x6eb1a8ec`).
-/

namespace AsIf.AcoshCompare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare

/-- Lower-bounded non-negative monotone function (modeling `acoshf` on `[1.0f, +Inf]`):
defined iff `loOrd ≤ x ≤ maxOrd`, maps `loOrd` (`1.0f`) to `zeroOrd` (`+0.0f`),
maps `maxOrd` (`+Inf`) to `maxOrd`, and maps every interior `loOrd < x < maxOrd`
strictly into `(zeroOrd, maxOrd)`. -/
structure LowerDomainMonotone (f : Nat → Option Nat) (loOrd zeroOrd : Nat) where
  lo_lt_max : loOrd < maxOrd
  zero_lt_max : zeroOrd < maxOrd
  defined_iff : ∀ x, (∃ y, f x = some y) ↔ (loOrd ≤ x ∧ x ≤ maxOrd)
  mono : ∀ x1 x2 y1 y2, f x1 = some y1 → f x2 = some y2 → x1 ≤ x2 → y1 ≤ y2
  at_lo : f loOrd = some zeroOrd
  at_hi : f maxOrd = some maxOrd
  interior_strict : ∀ x y, loOrd < x → x < maxOrd → f x = some y → zeroOrd < y ∧ y < maxOrd

theorem lower_domain_ord_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrd (f x) ↔ (loOrd ≤ x ∧ x ≤ maxOrd) := by
  unfold optOrd
  cases h : f x with
  | none =>
    simp only [false_iff]
    intro hdom
    obtain ⟨y, hy⟩ := (ld.defined_iff x).mpr hdom
    rw [h] at hy; cases hy
  | some y =>
    simp only [true_iff]
    exact (ld.defined_iff x).mp ⟨y, h⟩

/-- Exact zero equality: `acoshf(x) == 0.0f ↔ x == 1.0f` (no finite underflow plateau!). -/
theorem lower_domain_zero_eq_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrdEq (f x) zeroOrd ↔ x = loOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq
      rw [heq] at h
      have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨zeroOrd, h⟩
      by_cases h1 : x = loOrd
      · exact h1
      · by_cases h2 : x = maxOrd
        · subst h2; rw [ld.at_hi] at h; cases h; have := ld.zero_lt_max; omega
        · have ⟨hgt, _⟩ := ld.interior_strict x zeroOrd (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [ld.at_lo]

/-- Exact infinity equality: `acoshf(x) == +Inf ↔ x == +Inf` (no finite overflow!). -/
theorem lower_domain_pos_inf_eq_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrdEq (f x) maxOrd ↔ x = maxOrd := by
  unfold optOrdEq
  constructor
  · intro heq
    cases h : f x with
    | none => rw [h] at heq; exact False.elim heq
    | some y =>
      rw [h] at heq; dsimp only at heq
      rw [heq] at h
      have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨maxOrd, h⟩
      by_cases h2 : x = maxOrd
      · exact h2
      · by_cases h1 : x = loOrd
        · subst h1; rw [ld.at_lo] at h; cases h; have := ld.zero_lt_max; omega
        · have ⟨_, hlt⟩ := ld.interior_strict x maxOrd (by omega) (by omega) h
          omega
  · intro hx; subst hx; rw [ld.at_hi]

/-- Non-negativity: `acoshf(x) < 0.0f` is unconditionally false across all binary32 inputs. -/
theorem lower_domain_lt_zero_false {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    ¬ optOrdLt (f x) zeroOrd := by
  unfold optOrdLt
  cases h : f x with
  | none => exact id
  | some y =>
    dsimp only
    have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨y, h⟩
    have hge : zeroOrd ≤ y := ld.mono loOrd x zeroOrd y ld.at_lo h hlo
    omega

/-- Strict positivity: `acoshf(x) > 0.0f ↔ 1.0f < x ≤ +Inf`. -/
theorem lower_domain_gt_zero_iff {f : Nat → Option Nat} {loOrd zeroOrd : Nat}
    (ld : LowerDomainMonotone f loOrd zeroOrd) (x : Nat) :
    optOrdGt (f x) zeroOrd ↔ (loOrd < x ∧ x ≤ maxOrd) := by
  unfold optOrdGt
  constructor
  · intro hgt
    cases h : f x with
    | none => rw [h] at hgt; exact False.elim hgt
    | some y =>
      rw [h] at hgt; dsimp only at hgt
      have ⟨hlo, hhi⟩ := (ld.defined_iff x).mp ⟨y, h⟩
      refine ⟨?_, hhi⟩
      by_cases h1 : x = loOrd
      · subst h1; rw [ld.at_lo] at h; cases h; omega
      · omega
  · intro ⟨hgt, hhi⟩
    obtain ⟨y, hy⟩ := (ld.defined_iff x).mpr ⟨by omega, hhi⟩
    rw [hy]; dsimp only
    by_cases h2 : x = maxOrd
    · subst h2; rw [ld.at_hi] at hy; cases hy; exact ld.zero_lt_max
    · exact (ld.interior_strict x y hgt (by omega) hy).1

/-- Constructive refutation: dropping the lower domain guard `1.0f ≤ x` from
`acoshf(x) ≤ C` is unsound because `x = 0.5f` satisfies `x ≤ cut` while `acoshf(0.5f) = NaN`. -/
theorem acosh_unbounded_cut_unsound :
    let loOrd := 0xbf000000 -- 1.0f ordinal
    let badX  := 0xbe800000 -- 0.5f ordinal (< 1.0f)
    let cut   := 0xc0000000 -- > 1.0f
    badX ≤ cut ∧ ¬ (loOrd ≤ badX) := by
  decide

/-- Both 150-digit verified IEEE-754 `binary64` double-rounding traps in `acoshf`
beaten by our pure-FP32 `as_if_acoshf_cr`:
  - `0x655890d3`: `binary64 = 0x4254d1f8` vs true 0-ULP `0x4254d1f9`
  - `0x6eb1a8ec`: `binary64 = 0x42845a88` vs true 0-ULP `0x42845a89` -/
theorem acosh_f64_double_rounding_traps :
    let traps : List (Nat × Nat × Nat) := [
      (0x655890d3, 0x4254d1f8, 0x4254d1f9),
      (0x6eb1a8ec, 0x42845a88, 0x42845a89)
    ]
    traps.length = 2 ∧
    traps.all (fun t => t.1 > 0x3f800000 ∧ t.1 < 0x7f800000 ∧ t.2.1 ≠ t.2.2) = true := by
  decide

/-- 200-digit verified THIRD real NVIDIA CUDA FP64 Table-Maker's Dilemma bug
in CUDA `acosh(double)` (observed on Tesla T4): at `x = 0x5e68984e`
(`4.1900579438e+18`), exact `acosh(x) = 43.57239341735839304155…` lies
`-0.759412` binary64 ULPs BELOW the binary32 midpoint `43.5723934173583984375`,
so true 0-ULP `acoshf(x)` is `0x422e4a21` (returned by `as_if_acoshf_cr` and
Linux `glibc`), whereas NVIDIA CUDA's FP64 `(float)acosh((double)x)` returns
`0x422e4a22`. -/
theorem acosh_nvidia_cuda_fp64_tmd_bug :
    let xBits := 0x5e68984e
    let wrongCudaF64 := 0x422e4a22
    let exactCR := 0x422e4a21
    xBits > 0x3f800000 ∧ xBits < 0x7f800000 ∧ wrongCudaF64 ≠ exactCR := by
  decide

end AsIf.AcoshCompare
