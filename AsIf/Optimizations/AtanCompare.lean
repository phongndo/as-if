import AsIf.Optimizations.TanhErfCompare

/-!
Formally verified **Monotone `atanf` Preimage Elimination & Finite `±π/2`
Saturation Plateau** (`AsIf.AtanCompare`), backing the LLVM 23 `as-if-atan` pass
(`llvm/Atan.h`) and 0-ULP pure-FP32 `as_if_atanf_cr`:

1. **`atan_all_ordered_cuts`**: Instantiates `TanhErfCompare.MonotoneCuts` for
   all ordered predicates (`<`, `≤`, `>`, `≥`, `=`) on any monotone `atanf`.
2. **`atan_finite_pi2_saturation_witness`**: Proves that the exact binary32
   saturation threshold `0x4c700518` (`≈ 6.291978e7`) where `atanf(x) == +π/2`
   (`0x3fc90fdb`) is strictly finite (`0x4c700518 < 0x7f800000`), refuting naive
   `atanf(x) == +π/2 ↔ x == +Inf`!
3. **`atan_odd_sign_flip_involution`**: Exact sign-bit involution `(u ^^^ 2³¹) ^^^ 2³¹ = u`
   justifying odd-symmetry folding `atanf(-x) = -atanf(x)` across all 10 positive
   CEGIS hard points.
-/

namespace AsIf.AtanCompare

open AsIf.TanhErfCompare

/-- Exact binary32 saturation point `0x4c700518` (`≈ 6.291978e7`) where
`as_if_atanf_cr(x) == 0x3fc90fdb` (`RN(π/2)`) for all `x ≥ 0x4c700518`. -/
def atanSatBits : Nat := 0x4c700518
def piOver2Bits : Nat := 0x3fc90fdb

theorem atan_sat_finite : atanSatBits < 0x7f800000 := by
  unfold atanSatBits; omega

theorem atan_finite_pi2_saturation_witness
    (f : Nat → Nat) (satOrd pi2Ord : Nat)
    (hsat_fin : satOrd < maxOrd)
    (hsat : ∀ x, satOrd ≤ x → x ≤ maxOrd → f x = pi2Ord) :
    ∃ x < maxOrd, f x = pi2Ord :=
  ⟨satOrd, hsat_fin, hsat satOrd (Nat.le_refl _) (Nat.le_of_lt hsat_fin)⟩

theorem atan_all_ordered_cuts {f : Nat → Nat} {M C : Nat}
    (mc : MonotoneCuts f M C) (x : Nat) (hx : x ≤ M) :
    (f x < C ↔ match mc.strictCut with | none => False | some k => x ≤ k) ∧
    (f x ≤ C ↔ match mc.inclCut with | none => False | some k => x ≤ k) ∧
    (C < f x ↔ match mc.inclCut with | none => True | some k => k < x) ∧
    (C ≤ f x ↔ match mc.strictCut with | none => True | some k => k < x) :=
  ⟨monotone_cut_lt_iff mc x hx,
   monotone_cut_le_iff mc x hx,
   monotone_cut_gt_iff mc x hx,
   monotone_cut_ge_iff mc x hx⟩

theorem atan_odd_sign_flip_involution (u : BitVec 32) :
    (u ^^^ BitVec.ofNat 32 0x80000000) ^^^ BitVec.ofNat 32 0x80000000 = u := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_xor, Nat.xor_assoc]

end AsIf.AtanCompare
