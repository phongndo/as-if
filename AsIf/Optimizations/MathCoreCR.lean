import AsIf.Float.IEEE754
import AsIf.Float.EFT

/-!
Small lemmas about bit patterns and integers used by the scalar math core in
`kernels/x86_64/math_core_cr.h`. None of them defines exp2, sin or any other
function, evaluates a polynomial or covers the C code. Correct rounding of the
100 functions rests on interval ledgers over all inputs, not on this module.

- `even_fn_sign_invariant` and `odd_fn_sign_flip` justify evaluating even and
  odd functions on `|x|`.
- `exp2_split64_ident`, `payne_hanek_bit_alignment` and
  `payne_hanek_quadrant_involutive` are integer identities.
- `subnormal_double_round_counterexample` shows why a scaled sum has to be
  rounded once.
- `applyHardTable_exact` assumes that the fast path is correct outside the
  table.
-/

namespace AsIf.MathCoreCR

open AsIf.Grid AsIf.Format AsIf.Fused AsIf.IEEE754

abbrev qnan32 : Nat := 0x7fc00000
abbrev signBit32 : Nat := 0x80000000
abbrev absMask32 : Nat := 0x7fffffff

/-! ### Sign folding -/

def negBits32 (u : Nat) : Nat := u ^^^ signBit32
def absBits32 (u : Nat) : Nat := u &&& absMask32
def signOf32 (u : Nat) : Nat := u &&& signBit32

theorem negBits32_involutive (u : Nat) : negBits32 (negBits32 u) = u := by
  unfold negBits32
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem absBits32_negBits32 (u : Nat) : absBits32 (negBits32 u) = absBits32 u := by
  unfold absBits32 negBits32
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  by_cases hi : i = 31
  · subst hi
    have h31 : absMask32.testBit 31 = false := by decide
    simp [h31]
  · have h31 : signBit32.testBit i = false := by
      unfold signBit32
      have hne : i ≠ 31 := hi
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      simp [hne.symm]
    simp [h31]

/-- Any function of `|x|` gives the same value at `x` and `-x`. -/
theorem even_fn_sign_invariant (f : Nat → Nat) (u : Nat) :
    f (absBits32 (negBits32 u)) = f (absBits32 u) := by
  rw [absBits32_negBits32]

/-- Copying the sign of `x` onto `f |x|` negates the result when `x` is negated. -/
theorem odd_fn_sign_flip (f : Nat → Nat) (u : Nat) :
    ((negBits32 u &&& signBit32) ^^^ f (absBits32 (negBits32 u))) =
    negBits32 ((u &&& signBit32) ^^^ f (absBits32 u)) := by
  rw [absBits32_negBits32]
  unfold negBits32
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_and]
  by_cases hi : i = 31
  · subst hi
    have hsb : signBit32.testBit 31 = true := by decide
    simp [hsb]
  · have hsb : signBit32.testBit i = false := by
      unfold signBit32
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      simp [Ne.symm hi]
    simp [hsb]

/-! ### Range reduction -/

/-- Split `ki` as `64 * k + j` with `0 ≤ j < 64`. -/
theorem exp2_split64_ident (ki : Int) :
    let j := ki % 64
    let k := (ki - j) / 64
    64 * k + j = ki ∧ 0 ≤ j ∧ j < 64 := by
  dsimp only
  omega

/-- Bit positions in the Payne-Hanek product. The table of `2/π` starts with a
zero word, so 128 bits read at index `e + 30` begin at fraction bit `e - 2`.
After multiplication by `m * 2^e`, bits 31, 30 and 29 of the second word then
weigh `2^1`, `2^0` and `2^-1`. The statement is linear arithmetic on `e`. It
mentions neither the table, the product nor `x`. -/
theorem payne_hanek_bit_alignment (e : Int) (he : -30 ≤ e) :
    let b_idx := e + 30
    let b0 := b_idx - 32
    0 ≤ b_idx ∧
    e - b0 = 2 ∧
    (e - b0 - 128) + 127 = 1 ∧
    (e - b0 - 128) + 126 = 0 ∧
    (e - b0 - 128) + 125 = -1 := by
  dsimp only
  omega

/-- Negating a quadrant modulo four twice returns it. -/
theorem payne_hanek_quadrant_involutive (q : Nat) (hq : q < 4) :
    (4 - (4 - q) % 4) % 4 = q := by
  omega

/-! ### Rounding a scaled sum once -/

/-- `(hi + lo) * scale` rounded once, for nonnegative finite words. The two
values are integers in units of `2^-149`. -/
def scaledSum32 (hi lo scale : Nat) : Nat :=
  let v := Grid.value Format.binary32.n
  Grid.round .binary32 (2 ^ Format.binary32.q) ((v hi + v lo) * v scale)

/-- Take `hi = (2^24 - 6) * 2^-24`, `lo = 0.75 * 2^-24` and scale by `2^-126`.
Rounding the sum first gives `(2^24 - 5) * 2^-24`. Scaled, that is a tie
between two subnormals and goes to the even one, `0x007ffffe`. The exact scaled
sum is 0.375 units above `0x007ffffd` and rounds to it. -/
theorem subnormal_double_round_counterexample :
    let hi := 0x3f7ffffa
    let lo := 0x33400000
    let scale := 0x00800000
    let twice := IEEE754.fmul .binary32 .rn qnan32 (IEEE754.fadd .binary32 .rn qnan32 hi lo) scale
    twice = 0x007ffffe ∧ scaledSum32 hi lo scale = 0x007ffffd := by
  decide +kernel

/-! ### Exception table and RoPE -/

/-- Use the stored result when `u` is in the table and `fastEval u` otherwise. -/
def applyHardTable (tbl : List (Nat × Nat)) (fastEval : Nat → Nat) (u : Nat) : Nat :=
  match tbl.find? (fun p => p.1 == u) with
  | some (_, exactOut) => exactOut
  | none => fastEval u

/-- If every stored result is right and `fastEval` is right on every other input,
the lookup is right everywhere. The second hypothesis carries the numerical
content and is not proved here. -/
theorem applyHardTable_exact (tbl : List (Nat × Nat)) (fastEval oracle : Nat → Nat)
    (htbl : ∀ p ∈ tbl, p.2 = oracle p.1)
    (hfast : ∀ u, (∀ p ∈ tbl, p.1 ≠ u) → fastEval u = oracle u) :
    ∀ u, applyHardTable tbl fastEval u = oracle u := by
  intro u
  unfold applyHardTable
  cases hf : tbl.find? (fun p => p.1 == u) with
  | none =>
    apply hfast u
    intro p hp heq
    have := List.find?_eq_none.mp hf p hp
    simp [heq] at this
  | some p =>
    have hmem : p ∈ tbl := List.mem_of_find?_eq_some hf
    have hpred : (p.1 == u) = true := List.find?_some (p := fun (q : Nat × Nat) => q.1 == u) hf
    have heq : p.1 = u := beq_iff_eq.mp hpred
    rw [← heq]
    exact htbl p hmem

/-- Equal sine and cosine functions give equal RoPE rotations. This is
substitution of equals. -/
theorem rope_sincos_congr (s₁ c₁ s₂ c₂ : Nat → Nat) (hs : ∀ θ, s₁ θ = s₂ θ) (hc : ∀ θ, c₁ θ = c₂ θ)
    (nan : Nat) (x0 x1 θ : Nat) :
    (IEEE754.fsub .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (c₁ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (s₁ θ)),
     IEEE754.fadd .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (s₁ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (c₁ θ))) =
    (IEEE754.fsub .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (c₂ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (s₂ θ)),
     IEEE754.fadd .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (s₂ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (c₂ θ))) := by
  rw [hs θ, hc θ]

end AsIf.MathCoreCR
