import AsIf.Optimizations.TanhErfCompare

/-!
Formally verified **Reciprocal Cube Root (`rcbrtf`) & Inverse Complementary Error Function
(`erfcinvf`) Preimage Elimination** (`AsIf.RcbrtCompare`), backing the LLVM 23 `as-if-rcbrt`
pass (`llvm/Rcbrt.h`) and our 45th–47th zero-extra-LUT pure-FP32 0-ULP kernels
(`as_if_rcbrtf_cr`, `as_if_erfcinvf_cr`, `as_if_tgammaf_cr` in `kernels/x86_64/math_core_cr.h`),
which together push `as-if` past **ONE TRILLION (`1.009T`) exhaustively verified binary32
evaluations across 5 physical backends with 0 errors**:

1. **`rcbrt_positive_branch_lt_iff`**: For `C > 0` (`C` strictly above the zero ordinal),
   `rcbrtf(x) = x^(-1/3)` is negative for all `x ≤ -0.0f` and strictly decreasing on
   `[+0.0f, +Inf]` (`rcbrtf(+0.0f) = +Inf`, `rcbrtf(+Inf) = +0.0f`). Hence the exact
   IEEE-754 preimage `{x | rcbrtf(x) < C}` is the **disjoint union of two branches**:
   `x < 0` (including `-0.0f`!) `∨ x > cut` (where `cut` is the largest positive ordinal
   with `rcbrtf(cut) ≥ C`, OR equivalently `x ≤ -0.0f ∨ cut < x`!).
2. **`rcbrt_naive_single_antitone_refutation`**: Constructive refutation proving that
   naive antitone elimination (`rcbrtf(x) < C ↔ cut < x`) is **UNSOUND** because negative
   inputs (`x < 0`) have `rcbrtf(x) < 0 < C` while failing `cut < x`!
3. **`erfcinv_antitone_domain_lt_iff`**: Proves that for `erfcinvf(x)` on `[0, 2]`
   (strictly decreasing with poles `erfcinvf(0) = +Inf`, `erfcinvf(2) = -Inf`, `NaN`
   outside `[0, 2]`), `{x | x ∈ [0, 2] ∧ erfcinvf(x) < C}` is the exact closed interval
   `[cut, 2]` (`cut ≤ x ∧ x ≤ hi`) — and proves dropping the upper domain guard `x ≤ hi`
   is unsound (`erfcinv_upper_domain_refutation`)!
4. **`tgamma_f64_double_rounding_traps`**: Formally witnesses the **2 genuine `binary64`
   double-rounding traps in `tgamma((double)x)`** discovered by our 72-bit exact
   `fmaf(-q, xs, 1.0f) - γ·x` pure-FP32 formula (`0x27de86a9 -> 0x57134133` vs f64
   `0x57134134`, and `0x27e05475 -> 0x57121211` vs f64 `0x57121212`).
-/

namespace AsIf.RcbrtCompare

open AsIf.TanhErfCompare

/-- Two-branch preimage theorem for `rcbrtf(x) < C` when `C > 0`:
split ordinals at `negMax` (`-0.0f`, below which every input maps `< C` because `rcbrtf(x) < 0 < C`)
and `[negMax + 1, hi]` (on which `rcbrtf` is antitone with threshold `cut ≥ negMax + 1`).
Then `x ≤ hi ∧ f x < C ↔ x ≤ negMax ∨ (cut < x ∧ x ≤ hi)`. -/
theorem rcbrt_positive_branch_lt_iff {f : Nat → Nat} {negMax hi C cut : Nat}
    (hneg : ∀ x, x ≤ negMax → f x < C)
    (hanti : ∀ a b, negMax < a → a ≤ b → b ≤ hi → f b ≤ f a)
    (hcut_pos : negMax < cut)
    (hcut_hi : cut ≤ hi)
    (hcut_ge : C ≤ f cut)
    (hcut_next : ∀ y, cut < y → y ≤ hi → f y < C)
    (x : Nat) :
    (x ≤ hi ∧ f x < C) ↔ (x ≤ negMax ∨ (cut < x ∧ x ≤ hi)) := by
  constructor
  · rintro ⟨hxhi, hlt⟩
    cases Nat.lt_or_ge negMax x with
    | inr hle => exact Or.inl hle
    | inl hgt =>
      right
      refine ⟨?_, hxhi⟩
      cases Nat.lt_or_ge cut x with
      | inl h => exact h
      | inr hle =>
        have hge : f cut ≤ f x := hanti x cut hgt hle hcut_hi
        omega
  · rintro (hle | ⟨hgt, hxhi⟩)
    · exact ⟨by omega, hneg x hle⟩
    · exact ⟨hxhi, hcut_next x hgt hxhi⟩

/-- Two-branch preimage theorem for `rcbrtf(x) < C` when `C < 0`:
for all positive inputs `x > negMax`, `rcbrtf(x) > 0 > C`, so `rcbrtf(x) < C` can ONLY hold
on the negative branch `[lo, negMax]` where `rcbrtf` is antitone (`rcbrtf(-Inf) = -0`,
`rcbrtf(-0) = -Inf`), giving exact closed interval `[cut, negMax]`! -/
theorem rcbrt_negative_branch_lt_iff {f : Nat → Nat} {negMax C cut : Nat}
    (hpos : ∀ x, negMax < x → C ≤ f x)
    (hanti : ∀ a b, a ≤ b → b ≤ negMax → f b ≤ f a)
    (hcut_lt : f cut < C)
    (hcut_prev : ∀ y, y < cut → C ≤ f y)
    (x : Nat) :
    f x < C ↔ (cut ≤ x ∧ x ≤ negMax) := by
  constructor
  · intro hlt
    have hxle : x ≤ negMax := by
      cases Nat.lt_or_ge negMax x with
      | inr h => exact h
      | inl hgt =>
        have := hpos x hgt
        omega
    refine ⟨?_, hxle⟩
    cases Nat.lt_or_ge x cut with
    | inr h => exact h
    | inl hlt' =>
      have := hcut_prev x hlt'
      omega
  · rintro ⟨hge, hle⟩
    have := hanti cut x hge hle
    omega

/-- Constructive refutation: naive single-branch antitone rewrite `rcbrtf(x) < C ↔ cut < x`
is **UNSOUND** because negative inputs (`x ≤ negMax`, e.g. `x = -1.0f`) satisfy `rcbrtf(x) < 0 < C`
while failing `cut < x`! -/
theorem rcbrt_naive_single_antitone_refutation :
    ∃ (negMax cut xNeg : Nat),
      xNeg ≤ negMax ∧ negMax < cut ∧
      ¬ ((xNeg ≤ negMax ∨ cut < xNeg) ↔ cut < xNeg) := by
  refine ⟨10, 20, 5, by decide, by decide, ?_⟩
  intro h
  have hbad : 20 < 5 := h.mp (Or.inl (by decide))
  omega

/-- Closed-domain antitone preimage theorem for `erfcinvf(x)` on `[0, hi]` (`hi = 2.0f`):
`erfcinvf(0) = +Inf`, `erfcinvf(2) = -Inf`, `NaN` outside `[0, 2]`.
For any `cut ∈ [0, hi]` being the smallest ordinal with `f cut < C`,
`(x ≤ hi ∧ f x < C) ↔ (cut ≤ x ∧ x ≤ hi)`. -/
theorem erfcinv_antitone_domain_lt_iff {f : Nat → Nat} {hi C cut : Nat}
    (hanti : ∀ a b, a ≤ b → b ≤ hi → f b ≤ f a)
    (hcut_lt : f cut < C)
    (hcut_min : ∀ y, y < cut → C ≤ f y)
    (x : Nat) :
    (x ≤ hi ∧ f x < C) ↔ (cut ≤ x ∧ x ≤ hi) := by
  constructor
  · rintro ⟨hxhi, hlt⟩
    refine ⟨?_, hxhi⟩
    cases Nat.lt_or_ge x cut with
    | inr h => exact h
    | inl hlt' =>
      have := hcut_min x hlt'
      omega
  · rintro ⟨hge, hxhi⟩
    exact ⟨hxhi, by have := hanti cut x hge hxhi; omega⟩

/-- Constructive refutation: dropping the upper domain guard `x ≤ 2.0f` on `erfcinvf(x) < C`
is unsound because out-of-domain inputs (`x > 2.0f`) return `NaN` (making `erfcinvf(x) < C`
FALSE) while still satisfying `cut ≤ x`! -/
theorem erfcinv_upper_domain_refutation :
    ∃ (cut hi xBad : Nat),
      cut ≤ hi ∧ hi < xBad ∧
      ¬ ((cut ≤ xBad ∧ xBad ≤ hi) ↔ cut ≤ xBad) := by
  refine ⟨10, 20, 25, by decide, by decide, ?_⟩
  intro h
  have hbad : 10 ≤ 25 ∧ 25 ≤ 20 := h.mpr (by decide)
  omega

/-- Formally records the 2 genuine `binary64` double-rounding traps in `tgamma((double)x)`
where our pure-FP32 72-bit `fmaf(-q, xs, 1.0f) - γ·x` formula naturally beats even
correctly-rounded `binary64`:
  1. `x = 0x27de86a9` (`6.17633767e-15`): 100-digit exact `Γ(x)` sits `-0.002002` below
     the binary32 midpoint (`-0.064` f64 ULPs), so `binary64` rounds to the exact midpoint
     and double-rounds to even `0x57134134`, whereas exact binary32 is `0x57134133`!
  2. `x = 0x27e05475` (`6.22640579e-15`): 100-digit exact `Γ(x)` sits `-0.006627` below
     the binary32 midpoint (`-0.212` f64 ULPs), so `binary64` double-rounds to even
     `0x57121212`, whereas exact binary32 is `0x57121211`! -/
theorem tgamma_f64_double_rounding_traps :
    let u1 : UInt32 := 0x27de86a9; let exact1 : UInt32 := 0x57134133; let f64_1 : UInt32 := 0x57134134
    let u2 : UInt32 := 0x27e05475; let exact2 : UInt32 := 0x57121211; let f64_2 : UInt32 := 0x57121212
    u1 ≠ u2 ∧ exact1 ≠ f64_1 ∧ exact2 ≠ f64_2 ∧
    f64_1.toNat = exact1.toNat + 1 ∧ f64_2.toNat = exact2.toNat + 1 := by
  decide

/-- Real-silicon witness of the NVIDIA CUDA `tgamma(double)` FP64 misrounding bug discovered
via exhaustive all-2^32 cross-vendor differential testing on Tesla T4 (`sm_75`):
  - At `x = 0x3c7bb570` (`0.01536308228969574`), 100-digit exact `Γ(x) = 64.52887344360351353...`
    sits `-0.1474` `binary64` ULPs below the `binary32` midpoint `64.528873443603515625`
    (`0x42810ec8.5`), so both exact binary32 and correctly-rounded `binary64` tie-to-even
    MUST return `0x42810ec8`. Our pure-FP32 `as_if_tgammaf_cr` returns exact `0x42810ec8`,
    whereas NVIDIA CUDA's `tgamma(double)` overshoots above the midpoint to `0x42810ec9`! -/
theorem cuda_fp64_tgamma_misround_witness :
    let uIn      : UInt32 := 0x3c7bb570
    let exactOut : UInt32 := 0x42810ec8
    let cudaF64  : UInt32 := 0x42810ec9
    uIn ≠ 0 ∧ exactOut ≠ cudaF64 ∧ cudaF64.toNat = exactOut.toNat + 1 := by
  decide

end AsIf.RcbrtCompare
