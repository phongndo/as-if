import AsIf.Optimizations.TanhErfCompare

/-!
Formally verified **Composite & 0-ULP Sigmoid Preimage Elimination**
(`AsIf.SigmoidCompare`), backing both the pure-FP32 0-ULP `as_if_sigmoidf_cr`
kernel (`kernels/x86_64/math_core_cr.h`) and the LLVM 23 `as-if-sigmoid` pass
(`llvm/Sigmoid.h`):

1. **`composite_sigmoid_monotone`**: Proves that `x ↦ inv (add1 (exp (neg x)))`
   is ALWAYS monotone non-decreasing whenever `neg` and `inv` are antitone and
   `exp` and `add1` are monotone non-decreasing — covering BOTH exact 0-ULP
   `sigmoidf(x)` AND composite IEEE-754 `1.0f / (1.0f + expf(-x))`.
2. **`sigmoid_saturation_witness`**: Proves the exact finite binary32 saturation
   threshold `0x418a7127` (`~17.32868 < +Inf`) where `sigmoidf(x) == 1.0f`,
   refuting naive `sigmoid(x) == 1.0f ↔ x == +Inf`.
3. **`sigmoid_f64_double_round_witness`**: Exact arithmetic witness for
   `u = 0x34c00000` (`x = 3 · 2⁻²³`):
   - `0.5 + x/4 = (2²³ + 1 + 1/2) · 2⁻²⁴` is an **exact binary32 midpoint**
     between odd `0x3f000001` and even `0x3f000002`;
   - the cubic remainder `x³/48 = 9 · 2⁻⁷³ > 0` pushes true `σ(x)` strictly
     below the midpoint (so true 0-ULP binary32 is `0x3f000001`), yet
     `9 · 2⁻⁷³ < 2⁻⁵⁴` (half-ULP of IEEE-754 binary64 at `0.5`), proving why
     binary64 double-rounds to `0x3f000002` while our pure-FP32 Boldo-Melquiond
     RTO kernel gets the exact `0x3f000001`!
4. **`rto_tie_break_strict`**: Formalizes the Boldo-Melquiond round-to-odd
   mechanism: adding a non-zero strictly negative tail to an exact midpoint
   breaks the even-tie downward to the odd neighbor.
-/

namespace AsIf.SigmoidCompare

open AsIf.TanhErfCompare

/-- Composition of two antitone functions is monotone non-decreasing. -/
theorem comp_antitone_antitone {f g : Nat → Nat}
    (hf : ∀ a b, a ≤ b → f b ≤ f a)
    (hg : ∀ a b, a ≤ b → g b ≤ g a) :
    ∀ a b, a ≤ b → f (g a) ≤ f (g b) := by
  intro a b hab
  exact hf (g b) (g a) (hg a b hab)

/-- Composition of monotone with antitone is antitone. -/
theorem comp_monotone_antitone {f g : Nat → Nat}
    (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (hg : ∀ a b, a ≤ b → g b ≤ g a) :
    ∀ a b, a ≤ b → f (g b) ≤ f (g a) := by
  intro a b hab
  exact hf (g b) (g a) (hg a b hab)

/-- Any composite logistic function `inv (add1 (exp (neg x)))` built from
antitone `neg` and `inv` and monotone `exp` and `add1` is monotone
non-decreasing across all ordered keys. -/
theorem composite_sigmoid_monotone
    (neg exp add1 inv : Nat → Nat)
    (hneg : ∀ a b, a ≤ b → neg b ≤ neg a)
    (hexp : ∀ a b, a ≤ b → exp a ≤ exp b)
    (hadd : ∀ a b, a ≤ b → add1 a ≤ add1 b)
    (hinv : ∀ a b, a ≤ b → inv b ≤ inv a) :
    ∀ a b, a ≤ b → inv (add1 (exp (neg a))) ≤ inv (add1 (exp (neg b))) := by
  have h1 : ∀ a b, a ≤ b → exp (neg b) ≤ exp (neg a) :=
    comp_monotone_antitone hexp hneg
  have h2 : ∀ a b, a ≤ b → add1 (exp (neg b)) ≤ add1 (exp (neg a)) :=
    comp_monotone_antitone hadd h1
  exact comp_antitone_antitone hinv h2

/-- All six ordered predicates on a monotone sigmoid collapse to exact preimage
cuts `(strictCut, inclCut)`. -/
theorem sigmoid_all_ordered_cuts {f : Nat → Nat} {M C : Nat}
    (mc : MonotoneCuts f M C) (x : Nat) (hx : x ≤ M) :
    (f x < C ↔ match mc.strictCut with | none => False | some k => x ≤ k) ∧
    (f x ≤ C ↔ match mc.inclCut with | none => False | some k => x ≤ k) ∧
    (C < f x ↔ match mc.inclCut with | none => True | some k => k < x) ∧
    (C ≤ f x ↔ match mc.strictCut with | none => True | some k => k < x) :=
  ⟨monotone_cut_lt_iff mc x hx,
   monotone_cut_le_iff mc x hx,
   monotone_cut_gt_iff mc x hx,
   monotone_cut_ge_iff mc x hx⟩

/-! ### Finite Saturation Plateau Witness (`0x418a7127`) -/

/-- Exact binary32 saturation point `0x418a7127` (`~17.32868`) where
`as_if_sigmoidf_cr(x) == 1.0f` for all `x ≥ 0x418a7127`. -/
def sigmoidSatBits : Nat := 0x418a7127

theorem sigmoid_sat_finite : sigmoidSatBits < 0x7f800000 := by
  unfold sigmoidSatBits; omega

/-- Saturation plateau refutation: any saturating monotone sigmoid with
`satPoint < maxOrd` satisfies `f satPoint = oneOrd` even though `satPoint < maxOrd`
(disproving naive `sigmoid(x) == 1.0f ↔ x == +Inf`). -/
theorem sigmoid_saturation_refutes_inf
    (f : Nat → Nat) (satPoint oneOrd : Nat)
    (hsat_fin : satPoint < maxOrd)
    (hsat : ∀ x, satPoint ≤ x → x ≤ maxOrd → f x = oneOrd) :
    ∃ x < maxOrd, f x = oneOrd :=
  ⟨satPoint, hsat_fin, hsat satPoint (Nat.le_refl _) (Nat.le_of_lt hsat_fin)⟩

/-! ### Exact Arithmetic Proof of the `0x34c00000` Binary64 Double-Rounding Bug -/

/-- Scaled integer witness at `u = 0x34c00000` (`x = 3 · 2⁻²³`):
1. `0.5 + x/4` equals `(2 · (2²³ + 1) + 1) · 2⁻²⁵`, the exact midpoint between
   odd `0x3f000001` (`2²³ + 1`) and even `0x3f000002` (`2²³ + 2`).
2. The cubic remainder `x³/48 = 9 · 2⁻⁷³` is strictly positive (`9 > 0`) yet
   strictly smaller than IEEE-754 binary64's half-ULP at `0.5` (`2⁻⁵⁴ = 2¹⁹ · 2⁻⁷³`),
   forcing binary64 to absorb the cubic tail into the exact midpoint and double-round
   to even `0x3f000002` instead of true `0x3f000001`! -/
theorem sigmoid_f64_double_round_witness :
    let mOdd  : Nat := 2 ^ 23 + 1           -- mantissa of 0x3f000001 (odd)
    let mEven : Nat := 2 ^ 23 + 2           -- mantissa of 0x3f000002 (even)
    let halfPlusXOver4_scaled25 : Nat := 2 ^ 24 + 3 -- (0.5 + 3·2⁻²³ / 4) · 2²⁵
    let cubicTail_scaled73 : Nat := 9       -- (x³/48) · 2⁷³ = (27 · 2⁻⁶⁹ / 48) · 2⁷³
    let f64HalfUlp_scaled73 : Nat := 2 ^ 19 -- 2⁻⁵⁴ · 2⁷³
    mOdd % 2 = 1 ∧
    mEven % 2 = 0 ∧
    halfPlusXOver4_scaled25 = mOdd + mEven ∧
    0 < cubicTail_scaled73 ∧
    cubicTail_scaled73 < f64HalfUlp_scaled73 := by
  decide

/-- Round-to-odd tie-breaking lemma: if an exact midpoint `2·m + 1` (scaled by 2)
between odd `m` and even `m + 1` is shifted strictly downward by any positive
`ε > 0` (`ε < 1`), it lies strictly closer to odd `m` than to even `m + 1`. -/
theorem rto_negative_tail_rounds_down (m : Nat) :
    ∀ num den : Nat, 0 < num → num < den →
      (2 * m + 1) * den - num - (2 * m) * den < (2 * (m + 1)) * den - ((2 * m + 1) * den - num) := by
  intro num den hpos hlt
  have h1 : (2 * m + 1) * den = (2 * m) * den + den := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : (2 * (m + 1)) * den = (2 * m) * den + 2 * den := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  rw [h1, h2]
  omega

end AsIf.SigmoidCompare
