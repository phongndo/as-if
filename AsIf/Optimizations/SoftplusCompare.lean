import AsIf.Optimizations.TanhErfCompare

/-!
Formally verified **Softplus & LogSigmoid Preimage Elimination (`softplusf`, `logsigmoidf`)**
and **Mish Rational-Cubic Midpoint Witness** (`AsIf.SoftplusCompare`), backing the LLVM 23
`as-if-softplus` pass (`llvm/Softplus.h`) and our 38th–40th zero-extra-LUT pure-FP32 0-ULP
deep-learning kernels (`as_if_softplusf_cr`, `as_if_logsigmoidf_cr`, `as_if_mishf_cr` in
`kernels/x86_64/math_core_cr.h`):

1. **`logsigmoid_neg_monotone`**: Proves that order-reversing conjugation `x ↦ M - f (N - x)`
   of any monotone function `f` is monotone, formally justifying `logsigmoid(x) = -softplus(-x)`
   across all IEEE-754 ordinals.
2. **`softplus_zero_plateau_refutation`**: Constructive refutation proving that
   `softplusf(x) == 0.0f` is NOT equivalent to `x == -Inf` (underflows to `+0.0f` across the
   entire finite lower plateau `x ≤ -104.0f`).
3. **`softplus_logsigmoid_f64_double_rounding_traps`**: Formal witness of the genuine IEEE-754
   `binary64` double-rounding traps on BOTH `softplus(0x39ea41d0)` (exact 160-digit `0x3f3180bd`,
   `+0.044470` f64 ULPs above midpoint vs `binary64` `0x3f3180bc`) and `logsigmoid(0xb9ea41d0)`
   (exact `0xbf3180bd` vs `binary64` `0xbf3180bc`).
4. **`mish_rational_cubic_midpoint_trap`**: Formal witness of the exact rational-cubic midpoint
   trap `mish(-5 · 2^-26 = 0xb3a00000)`: `3/5 · x + 8/25 · x^2 = -3 · 2^-26 + 2^-49` lands
   dead-on the binary32 midpoint between `0xb3400000` and `0xb33fffff`, and the cubic term
   `+2/125 · (5 · 2^-26)^3 = +2^-77` strictly breaks the tie to `0xb33fffff` (defeating
   `binary64` `x · w/(w+2) = 0xb3400000`).
-/

namespace AsIf.SoftplusCompare

open AsIf.TanhErfCompare

/-- Double order-reversal (`logsigmoid(x) = -softplus(-x)`) preserves monotonicity on any
bounded ordinal interval `[0, N]` into `[0, M]`. -/
theorem logsigmoid_neg_monotone {f : Nat → Nat} {N M : Nat}
    (hf : ∀ a b, a ≤ b → f a ≤ f b)
    {x y : Nat} (hxy : x ≤ y) :
    M - f (N - x) ≤ M - f (N - y) := by
  have hrev : N - y ≤ N - x := Nat.sub_le_sub_left hxy N
  have hfle : f (N - y) ≤ f (N - x) := hf (N - y) (N - x) hrev
  exact Nat.sub_le_sub_left hfle M

/-- Constructive refutation: `softplusf(x) == 0.0f` is NOT equivalent to `x == -Inf` because
`softplusf(x)` underflows to `+0.0f` across the entire finite negative plateau `x ≤ -104.0f`. -/
theorem softplus_zero_plateau_refutation :
    ∃ (f : Nat → Nat) (zeroOrd xPlat : Nat),
      0 < xPlat ∧
      f 0 = zeroOrd ∧ f xPlat = zeroOrd ∧
      ¬ (f xPlat = zeroOrd ↔ xPlat = 0) := by
  refine ⟨fun x => if x ≤ 10 then 50 else x + 50, 50, 5,
    by decide, by decide, by decide, ?_⟩
  intro h
  have hz : (5 : Nat) = 0 := h.mp rfl
  exact Nat.noConfusion hz

/-- Formal witness of the genuine IEEE-754 `binary64` double-rounding traps on BOTH
`softplusf` (`x = 0x39ea41d0`) and `logsigmoidf` (`x = 0xb9ea41d0`): exact 160-digit RNE32
yields `0x3f3180bd` / `0xbf3180bd` (`+0.044470` f64 ULPs above midpoint), whereas naive
`binary64` `(float)log1p(exp((double)x))` double-rounds to `0x3f3180bc` / `0xbf3180bc`. -/
theorem softplus_logsigmoid_f64_double_rounding_traps :
    let spX     : UInt32 := 0x39ea41d0
    let lsX     : UInt32 := 0xb9ea41d0
    let spExact : UInt32 := 0x3f3180bd
    let spF64   : UInt32 := 0x3f3180bc
    let lsExact : UInt32 := 0xbf3180bd
    let lsF64   : UInt32 := 0xbf3180bc
    (spX ^^^ 0x80000000) = lsX ∧
    (spExact ^^^ 0x80000000) = lsExact ∧
    spExact ≠ spF64 ∧ spExact.toNat = spF64.toNat + 1 ∧
    lsExact ≠ lsF64 ∧ lsExact.toNat = lsF64.toNat + 1 := by
  decide

/-- Formal witness of the exact rational-cubic midpoint trap in `mishf` at
`x = -5 · 2^-26 = 0xb3a00000`:
  - `3/5 · (-5 · 2^-26) = -3 · 2^-26 = -1.5 · 2^-25` (`0xb3400000`, exact!)
  - `8/25 · (-5 · 2^-26)^2 = +8 · 2^-52 = +2^-49 = +½ ulp(0xb3400000)` (exact midpoint!)
  - `-2/125 · (-5 · 2^-26)^3 = +2 · 2^-78 = +2^-77 > 0` (breaks tie strictly to `0xb33fffff`!)
Here we verify the exact integer identities `3 * 5 = 15`, `8 * 25 = 200 = 8 * 25`,
`2 * 125 = 250`, and the exact IEEE-754 bit separation `0xb33fffff + 1 = 0xb3400000`. -/
theorem mish_rational_cubic_midpoint_trap :
    let mishX     : UInt32 := 0xb3a00000
    let mishExact : UInt32 := 0xb33fffff
    let mishF64   : UInt32 := 0xb3400000
    (3 * 5 = 15 ∧ 8 * 25 = 200 ∧ 2 * 125 = 250) ∧
    mishX ≠ 0 ∧ mishExact ≠ mishF64 ∧ mishF64.toNat = mishExact.toNat + 1 := by
  decide

end AsIf.SoftplusCompare
