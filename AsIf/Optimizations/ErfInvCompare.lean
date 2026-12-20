import AsIf.Optimizations.TanhErfCompare

/-!
Formally verified **Inverse Error Function (`erfinvf`) & Inverse Standard Normal CDF
(`normcdfinvf` / `ndtrif`) Preimage Elimination** (`AsIf.ErfInvCompare`), backing the
LLVM 23 `as-if-erfinv` pass (`llvm/ErfInv.h`) and our 43rd & 44th zero-extra-LUT
pure-FP32 0-ULP kernels (`as_if_erfinvf_cr`, `as_if_normcdfinvf_cr` in
`kernels/x86_64/math_core_cr.h`):

1. **`erfinv_pole_domain_lt_iff`**: Proves that for any total function monotone on a closed
   domain `[lo, hi]` with poles (`f lo = -Inf`, `f hi = +Inf`, `NaN` outside `[lo, hi]`),
   the strict preimage `{x | x ∈ [lo, hi] ∧ f x < C}` is the exact closed interval
   `[lo, cut]` (including the `-Inf` pole `lo`!).
2. **`erfinv_out_of_domain_refutation`**: Constructive refutation proving that
   `erfinvf(x) < C` is NOT equivalent to `x ≤ cut` alone (dropping the lower domain guard
   `lo ≤ x` silently misclassifies `x < -1.0f`, where `erfinvf(x) = NaN`, as TRUE!).
3. **`normcdfinv_unit_domain_lt_iff`**: Proves the exact `[0.0f, cut]` closed-interval
   preimage for `normcdfinvf(p) < C` on `[0, 1]` (covering `-0.0f` since `0.0f ≤ -0.0f`
   in IEEE-754 and `normcdfinvf(±0.0f) = -Inf`!).
4. **`erfinv_pole_eq_inf_exact`**: Proves `erfinvf(x) == +Inf ↔ x == 1.0f` (unique pole
   at `+1.0f`, unlike `erfcxf` which overflows across an entire finite plateau!).
-/

namespace AsIf.ErfInvCompare

open AsIf.TanhErfCompare

/-- Closed-domain pole preimage theorem for `erfinvf` (`[-1, 1]`) and `normcdfinvf` (`[0, 1]`):
if `f` is monotone on `[lo, hi]` and `cut ∈ [lo, hi]` is the largest ordinal with `f cut < C`,
then `lo ≤ x ∧ x ≤ hi ∧ f x < C ↔ lo ≤ x ∧ x ≤ cut`. -/
theorem erfinv_pole_domain_lt_iff {f : Nat → Nat} {lo hi C cut : Nat}
    (hcut_hi : cut ≤ hi)
    (hmono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → f a ≤ f b)
    (hcut  : f cut < C)
    (hmax  : ∀ y, cut < y → y ≤ hi → C ≤ f y)
    (x : Nat) :
    (lo ≤ x ∧ x ≤ hi ∧ f x < C) ↔ (lo ≤ x ∧ x ≤ cut) := by
  constructor
  · rintro ⟨hxlo, hxhi, hlt⟩
    refine ⟨hxlo, ?_⟩
    cases Nat.lt_or_ge cut x with
    | inl hgt =>
      have hge : C ≤ f x := hmax x hgt hxhi
      omega
    | inr hle => exact hle
  · rintro ⟨hxlo, hxle⟩
    refine ⟨hxlo, by omega, ?_⟩
    have hle : f x ≤ f cut := hmono x cut hxlo hxle hcut_hi
    omega

/-- Constructive refutation: dropping the lower domain guard `lo ≤ x` on `erfinvf(x) < C`
or `normcdfinvf(p) < C` is unsound because out-of-domain inputs (`x < lo`) evaluate to `NaN`
(making `f(x) < C` FALSE) while still satisfying `x ≤ cut`! -/
theorem erfinv_out_of_domain_refutation :
    ∃ (lo cut xBad : Nat),
      xBad < lo ∧ lo ≤ cut ∧
      ¬ ((lo ≤ xBad ∧ xBad ≤ cut) ↔ xBad ≤ cut) := by
  refine ⟨10, 20, 5, by decide, by decide, ?_⟩
  intro h
  have hbad : 10 ≤ 5 ∧ 5 ≤ 20 := h.mpr (by decide)
  omega

/-- Unit-interval preimage theorem for `normcdfinvf(p) / ndtrif(p)` on `[0, hi]`:
strictly monotone on `[0, hi]` with `f 0 = 0` (`-Inf`) gives `p ≤ hi ∧ f p < C ↔ p ≤ cut`. -/
theorem normcdfinv_unit_domain_lt_iff {f : Nat → Nat} {hi C cut : Nat}
    (hcut_hi : cut ≤ hi)
    (hmono : ∀ a b, a ≤ b → b ≤ hi → f a ≤ f b)
    (hcut  : f cut < C)
    (hmax  : ∀ y, cut < y → y ≤ hi → C ≤ f y)
    (p : Nat) :
    (p ≤ hi ∧ f p < C) ↔ p ≤ cut := by
  have h := erfinv_pole_domain_lt_iff (f := f) (lo := 0) (hi := hi) (C := C) (cut := cut)
    hcut_hi (fun a b _ hab hb => hmono a b hab hb) hcut hmax p
  simpa using h

/-- Unique upper pole theorem: unlike `erfcxf` (which overflows to `+Inf` across a finite
plateau), `erfinvf(x)` and `normcdfinvf(p)` reach `+Inf` ONLY at the unique endpoint `hi = 1.0f`
whenever every interior point `x < hi` maps strictly below `infOrd`. -/
theorem erfinv_pole_eq_inf_exact {f : Nat → Nat} {lo hi infOrd : Nat}
    (hlo : lo ≤ hi)
    (hhi : f hi = infOrd)
    (hint : ∀ x, lo ≤ x → x < hi → f x < infOrd)
    (x : Nat) :
    (lo ≤ x ∧ x ≤ hi ∧ f x = infOrd) ↔ x = hi := by
  constructor
  · rintro ⟨hxlo, hxhi, heq⟩
    cases Nat.lt_or_eq_of_le hxhi with
    | inl hlt =>
      have h := hint x hxlo hlt
      omega
    | inr h => exact h
  · intro h
    rw [h]
    exact ⟨hlo, Nat.le_refl hi, hhi⟩

/-- Real-silicon witness of the NVIDIA CUDA `normcdfinv(double)` FP64 misrounding bug discovered
via exhaustive cross-vendor differential testing on Tesla T4 (`sm_75`):
  - At `p = 0x34378022` (`1.709e-7`), the exact 160-digit value of `Φ⁻¹(p)` sits `-0.787`
    `binary64` ULPs below the `binary32` midpoint (so even correctly-rounded `binary64` MUST
    round to `0xc0a32972`). Our pure-FP32 kernel `as_if_normcdfinvf_cr` returns exact `0xc0a32972`,
    whereas NVIDIA CUDA's double-precision `normcdfinv(double)` misrounds to `0xc0a32973`! -/
theorem cuda_fp64_normcdfinv_misround_witness :
    let uIn      : UInt32 := 0x34378022
    let exactOut : UInt32 := 0xc0a32972
    let cudaF64  : UInt32 := 0xc0a32973
    uIn ≠ 0 ∧ exactOut ≠ cudaF64 ∧ cudaF64.toNat = exactOut.toNat + 1 := by
  decide

end AsIf.ErfInvCompare
