import AsIf.Machine.Math32.Cases
import AsIf.MathCore.Source

/-!
The reciprocal in `as_if_atanf_cr`: for `y` from 1 to below `2^27` the quotient `1/y` of
`asif_df_div` is at most `2^23`. The true value is at most 1; the bound is only for the conversion
of `8/y` to an integer, which x86-64 and AArch64 do in different ways if the number is too large.
-/

namespace AsIf.Machine

namespace Cases
open Lean Meta Simproc

/-- `Span.Is e T`, with the set of one word in `e` cut into parts. -/
simproc_decl askParts (Span.Is _ _) := fun e => do
  let #[x, T] := e.getAppArgs | return .continue
  if x.hasLooseBVars then return .continue
  let some h ← spanIn x (← setOf T) | return .continue
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue (← mkExpectedTypeHint h e) }

end Cases

namespace AtanRecip

open AsIf.MathCore

/-- The magnitudes up to `2^23`. -/
local notation "small" => ([(0, 0x4b000000), (0x80000000, 0xcb000000)] : List (Nat × Nat))

theorem recip_hi {y : W} (h : Span.Is y [(0x3f800000, 0x4cffffff)]) :
    Span.Is (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨y, 0#32⟩).hi small := by
  simp only [Cases.askParts]

theorem recip_X {y : W} (h : Span.Is y [(0x3f800000, 0x4cffffff)]) :
    toIntX (rintf (fmul (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨y, 0#32⟩).hi 0x41000000#32)) =
      toInt (rintf (fmul (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨y, 0#32⟩).hi 0x41000000#32)) := by
  have r := recip_hi h
  generalize (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨y, 0#32⟩).hi = t at r ⊢
  simp only [Cases.cutX]

theorem recip_A {y : W} (h : Span.Is y [(0x3f800000, 0x4cffffff)]) :
    toIntA (rintf (fmul (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨y, 0#32⟩).hi 0x41000000#32)) =
      toInt (rintf (fmul (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨y, 0#32⟩).hi 0x41000000#32)) := by
  have r := recip_hi h
  generalize (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨y, 0#32⟩).hi = t at r ⊢
  simp only [Cases.cutA]

/-- AArch64 converts the index `k` of the table as a number without a sign. -/
theorem unsigned_span {a : W} (h : Span.Is a [(0, 0x7fffffff)]) : ofUInt a = ofInt a := by
  unfold Span.Is Span.mem at h
  simp only [Span.mem, Bool.or_false, Span.within_iff] at h
  unfold ofUInt ofInt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]

/-- `k` is not below 0, but it is one of the negative numbers. -/
theorem sign_absurd {k : W} {P : Prop} (h : BitVec.slt k 0#32 = false)
    (g : Span.Is k [(0x80000000, 0xffffffff)]) : P := by
  exfalso
  unfold Span.Is at g
  simp only [Span.mem, Bool.or_false, Span.within_iff] at g
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, decide_eq_false_iff_not] at h
  exact h (Nat.le_trans (show 2 ^ (32 - 1) ≤ 0x80000000 by decide) g.1)

end AtanRecip

end AsIf.Machine
