import AsIf.Optimizations.TanhErfCompare
import AsIf.Optimizations.ActivationPlateau

/-!
Conditional composition and preimage theorems for a monotone function,
followed by concrete rounding results for the direct sigmoid. The
separately rounded graph uses the IEEE model with a correctly rounded
binary32 exponential. No library implementation is assumed to meet
that contract.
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

/-- Four ordered inequalities on a monotone sigmoid collapse to exact preimage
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

open Format ActivationBoundary

def sigmoidSatBits : Nat := 0x418aa123

theorem sigmoid_sat_finite : sigmoidSatBits < 0x7f800000 := by decide

/-- The adjacent word still rounds below one. Every finite nonnegative
input from the stated boundary onward rounds to one. -/
theorem sigmoid_saturation_refutes_inf :
    rounded binary32 .sigmoid 0x418a7127 0x3f7fffff ∧
    rounded binary32 .sigmoid (sigmoidSatBits - 1) 0x3f7fffff ∧
    ∀ x, sigmoidSatBits ≤ x → x < binary32.inf → rounded binary32 .sigmoid x 0x3f800000 :=
  ⟨certified (by decide +kernel), certified (by decide +kernel),
   fun _ hx hf => ActivationPlateau.sigmoid_one hx hf⟩

def composite (e : Nat) :=
  IEEE754.fdiv binary32 .rn 0x7fc00000 0x3f800000
    (IEEE754.fadd binary32 .rn 0x7fc00000 0x3f800000 e)

/-- Compare the two adjacent inputs after negation, exp, addition and
division, each rounded independently. -/
theorem composite_boundary :
    rounded binary32 .exp 0xc1851591 0x33800010 ∧
    composite 0x33800010 = 0x3f7ffffe ∧
    rounded binary32 .exp 0xc1851592 0x337fffff ∧
    composite 0x337fffff = 0x3f800000 ∧
    rounded binary32 .sigmoid 0x41851592 0x3f7fffff :=
  ⟨certified (by decide +kernel), by decide +kernel, certified (by decide +kernel),
    by decide +kernel, certified (by decide +kernel)⟩

theorem sigmoid_f64_double_round_witness :
    rounded binary32 .sigmoid 0x34c00000 0x3f000001 ∧
    rounded binary64 .sigmoid 0x34c00000 0x3fe0000030000000 ∧
    IEEE754.f64ToF32Mode .rn 0x3fe0000030000000 = 0x3f000002 :=
  ⟨certified (by decide +kernel), certified (by decide +kernel), by decide +kernel⟩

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
