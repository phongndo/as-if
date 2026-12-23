import AsIf.MathCore.SeluBranch
import AsIf.MathCore.SeluLines

/-!
Wrong versions of `seluf` and wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one. At a finite input that is not a zero, only one word satisfies `seluf_correct`
(`AsIfReal.seluf_unique`), so the statement rejects a version that differs there.
-/

namespace AsIf.Selu
open MathCore Real32 EFT EFT.Lane Hyp
open AsIf.Exp (wordOf)

set_option maxRecDepth 100000
set_option Elab.async false

/-! The constants. -/

/-- One unit more in the first word of `lam`, or no second word, gives another word. -/
theorem words_are_needed : asif_selu_mul3_rto 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 0x3f800003#32 = as_if_seluf_cr 0x3f800003#32 ∧
    asif_selu_mul3_rto 0x3f867d60#32 0xb3156eed#32 0x260b7e3f#32 0x3f800003#32 ≠ as_if_seluf_cr 0x3f800003#32 ∧
    ((List.range 64).any fun i => asif_selu_mul3_rto 0x3f867d5f#32 0#32 0x260b7e3f#32 (0x3f800003#32 + BitVec.ofNat 32 i) !=
      as_if_seluf_cr (0x3f800003#32 + BitVec.ofNat 32 i)) = true := by decide +kernel

/-- Below zero the constant is `lam*alpha`, not `lam`: at `-2^-60`. -/
theorem alpha_is_needed : as_if_seluf_cr 0xa1800000#32 = 0xa1e10966#32 ∧
    asif_selu_mul3_rto 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 0xa1800000#32 = 0xa1867d5f#32 := by decide +kernel

/-- The two subnormal inputs next to a midpoint are exceptions of the sweeps of the lines. -/
theorem lines_need_exceptions : (Power.Line.swept { lamLow with lo := 3510600, hi := 3510800, skip := [91] } &&
    !Power.Line.swept { lamLow with lo := 3510600, hi := 3510800, skip := [] } &&
    Power.Line.swept { laLow with lo := 3758900, hi := 3759000, skip := [17] } &&
    !Power.Line.swept { laLow with lo := 3758900, hi := 3759000, skip := [] }) = true := by decide +kernel

/-! The sweeps need each exception, and the right one. -/

/-- Three inputs around the first exception of a patch. -/
noncomputable def pointWith (skip : List Nat) : Bool :=
  Patch.swept { patch4 with lo := patch4.lo+997185, hi := patch4.lo+997188, skip := skip }

theorem patch_accepts : pointWith [1] = true := by decide +kernel
theorem patch_needs_exception : pointWith [] = false := by decide +kernel
theorem patch_needs_right_exception : pointWith [2] = false := by decide +kernel

/-- The function is `lam*alpha*(1 - e^x)`. With `1 - e^x`, or with the constant one unit off in 2^-64, the ranges do not fit. -/
theorem constant_is_checked : (patchFits patch4 && !patchFits { patch4 with mix := ⟨-1, 0, 1⟩ } &&
    !patchFits { patch4 with mix := ⟨-coarse, 0, coarse+1⟩ }) = true := by decide +kernel

/-- A smaller separation than the error bound needs does not fit. -/
theorem separation_is_checked : (!patchFits { patch4 with rel := patch4.rel-1 }) = true ∧
    (spans.all fun r => !spanFits { r with r1 := r.r1-1 } && !spanFits { r with r2 := r.r2-1 }) = true := by decide +kernel

/-- The binade of the values must be the right one. -/
theorem binade_is_checked : (patches.all fun r => !patchFits { r with K := r.K+1 } && !patchFits { r with K := r.K-1 }) = true ∧
    (spans.all fun r => !spanFits { r with K := r.K+1 } && !spanFits { r with K := r.K-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range 46).all fun i =>
    !Hyp.covers (((patchEnds (29+i)).drop 1).map fun r => (r.lo, r.hi)) (-2^24+1) (-2^23+1)) = true := by decide +kernel

/-! The point checks notice one unit in the last place. -/

noncomputable def point (f : W → W) : Bool :=
  Power.pointOk ok hardWords (fun x ok => ok (f x)) 31 (patch4.lo+997186)

theorem point_accepts : point outcome = true := by decide +kernel
theorem point_rejects : (point (fun x => outcome x + 1#32) || point (fun x => outcome x - 1#32)) = false := by decide +kernel

/-! The table of hard cases. -/

/-- The arithmetic alone is wrong on every entry of the table but the first, the subnormal `0x80395b45`. That entry
repeats what the arithmetic gives. -/
theorem hard_inputs_are_wrong : (hardWords.filter fun x => negative x == as_if_seluf_cr x) = [0x80395b45#32] := by decide +kernel

/-- An entry may not be one unit off, or have the other sign. -/
theorem hard_rejects : (ASIF_HARD_SELU.all fun l => decide (at1 l 0#32 = 0x80395b45#32) || (hardOk (at1 l 0#32) (at1 l 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) && !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 ^^^ 0x80000000#32))) = true := by decide +kernel

/-! The ends of the branches. -/

/-- The constant result starts at `-20`. At `-16` it would be wrong. -/
theorem bottom_is_checked : as_if_seluf_cr 0xc1a00000#32 = 0xbfe10966#32 ∧ as_if_seluf_cr 0xc1800000#32 ≠ 0xbfe10966#32 := by
  decide +kernel

/-- The first input whose result is infinite is `0x7f73a599`. The top branch divides by 16 first. Without that the largest
inputs would give a NaN, from the errors of overflowed products. -/
theorem top_is_sharp : as_if_seluf_cr 0x7f73a598#32 = 0x7f7fffff#32 ∧ as_if_seluf_cr 0x7f73a599#32 = 0x7f800000#32 ∧
    as_if_seluf_cr 0x7f7fffff#32 = 0x7f800000#32 ∧
    asif_selu_mul3_rto 0x3f867d5f#32 0xb3156eed#32 0x260b7e3f#32 0x7f7fffff#32 = 0x7fc00000#32 := by decide +kernel

end AsIf.Selu
